use crate::{
    Decimal,
    ops::array::{div_by_u32, is_all_zero, mul_by_u32},
};
use core::cmp::Ordering;

pub(in crate::postgres) struct PostgresDecimal<D> {
    pub neg: bool,
    pub weight: i16,
    pub scale: u16,
    pub digits: D,
}

/// Number of significant digits of the input value that are known exactly. The remaining digits
/// are only known to be zero or non-zero through the sticky flag.
const PREFIX_DIGITS: usize = 38;

fn u128_digits(mut value: u128) -> Vec<u8> {
    if value == 0 {
        return vec![0];
    }
    let mut digits = Vec::with_capacity(39);
    while value > 0 {
        digits.push((value % 10) as u8);
        value /= 10;
    }
    digits.reverse();
    digits
}

/// Compare two exact decimal values given as digit arrays and scales, i.e. `digits * 10^-scale`.
fn compare_decimals(a: &[u8], a_scale: i32, b: &[u8], b_scale: i32) -> Ordering {
    let a_exponent = a.len() as i32 - 1 - a_scale;
    let b_exponent = b.len() as i32 - 1 - b_scale;
    match a_exponent.cmp(&b_exponent) {
        Ordering::Equal => {}
        ordering => return ordering,
    }
    for i in 0..a.len().max(b.len()) {
        let a_digit = a.get(i).copied().unwrap_or(0);
        let b_digit = b.get(i).copied().unwrap_or(0);
        match a_digit.cmp(&b_digit) {
            Ordering::Equal => {}
            ordering => return ordering,
        }
    }
    Ordering::Equal
}

/// Add two exact decimal values given as digit arrays and scales.
fn add_decimals(a: &[u8], a_scale: i32, b: &[u8], b_scale: i32) -> (Vec<u8>, i32) {
    let scale = a_scale.max(b_scale);
    let a: Vec<u8> = a
        .iter()
        .copied()
        .chain(core::iter::repeat_n(0, (scale - a_scale) as usize))
        .collect();
    let b: Vec<u8> = b
        .iter()
        .copied()
        .chain(core::iter::repeat_n(0, (scale - b_scale) as usize))
        .collect();
    let len = a.len().max(b.len());
    let mut sum = vec![0u8; len + 1];
    let mut carry = 0u8;
    for i in 0..len {
        let a_digit = a.len().checked_sub(1 + i).map(|j| a[j]).unwrap_or(0);
        let b_digit = b.len().checked_sub(1 + i).map(|j| b[j]).unwrap_or(0);
        let total = a_digit + b_digit + carry;
        sum[len - i] = total % 10;
        carry = total / 10;
    }
    sum[0] = carry;
    if sum[0] == 0 {
        sum.remove(0);
    }
    (sum, scale)
}

/// Halve an exact decimal value given as a digit array and scale.
fn halve_decimal(digits: &[u8], scale: i32) -> (Vec<u8>, i32) {
    let mut half = Vec::with_capacity(digits.len() + 1);
    let mut remainder = 0u8;
    for &digit in digits {
        let current = remainder * 10 + digit;
        half.push(current / 2);
        remainder = current % 2;
    }
    let scale = if remainder != 0 {
        half.push(5);
        scale + 1
    } else {
        scale
    };
    let leading_zeroes = half.iter().take_while(|&&digit| digit == 0).count().min(half.len() - 1);
    half.drain(..leading_zeroes);
    (half, scale)
}

/// Compare an input value `prefix * 10^k + tail` (with `0 <= tail < 10^k` and `tail > 0` iff
/// `sticky`) against the exact decimal `other * 10^-other_scale`.
fn compare_prefix(
    prefix: u128,
    prefix_digits: usize,
    exponent: i32,
    sticky: bool,
    other: &[u8],
    other_scale: i32,
) -> Ordering {
    let other_exponent = other.len() as i32 - 1 - other_scale;
    match exponent.cmp(&other_exponent) {
        Ordering::Equal => {}
        ordering => return ordering,
    }
    let mut divisor = 10u128.pow((prefix_digits - 1) as u32);
    for i in 0..prefix_digits {
        let prefix_digit = ((prefix / divisor) % 10) as u8;
        let position = exponent - i as i32;
        let index = other.len() as i32 - 1 - (position + other_scale);
        let other_digit = if index >= 0 && (index as usize) < other.len() {
            other[index as usize]
        } else {
            0
        };
        match prefix_digit.cmp(&other_digit) {
            Ordering::Equal => {}
            ordering => return ordering,
        }
        divisor /= 10;
    }
    // The known digits are equal. The first unknown position is `lowest`, where the input still
    // has `tail < 10^lowest`.
    let lowest = exponent - prefix_digits as i32 + 1;
    let first_remaining = (other.len() as i32 - lowest - other_scale).max(0) as usize;
    let remaining_nonzero = other[first_remaining.min(other.len())..]
        .iter()
        .any(|&digit| digit != 0);
    if !sticky {
        if remaining_nonzero {
            Ordering::Less
        } else {
            Ordering::Equal
        }
    } else if !remaining_nonzero {
        Ordering::Greater
    } else {
        // The tail could be on either side of the remaining digits; treat it as smaller.
        Ordering::Less
    }
}

/// Pick the candidate closest to the input value.
fn closest_candidate(
    prefix: u128,
    prefix_digits: usize,
    exponent: i32,
    sticky: bool,
    a: (u128, u32),
    b: (u128, u32),
) -> (u128, u32) {
    let a_digits = u128_digits(a.0);
    let b_digits = u128_digits(b.0);
    let a_ordering = compare_prefix(prefix, prefix_digits, exponent, sticky, &a_digits, a.1 as i32);
    let b_ordering = compare_prefix(prefix, prefix_digits, exponent, sticky, &b_digits, b.1 as i32);
    match (a_ordering, b_ordering) {
        (Ordering::Equal, _) => a,
        (_, Ordering::Equal) => b,
        // The input is below both candidates: the smaller one is closer.
        (Ordering::Less, Ordering::Less) => {
            if compare_decimals(&a_digits, a.1 as i32, &b_digits, b.1 as i32) == Ordering::Greater {
                b
            } else {
                a
            }
        }
        // The input is above both candidates: the larger one is closer.
        (Ordering::Greater, Ordering::Greater) => {
            if compare_decimals(&a_digits, a.1 as i32, &b_digits, b.1 as i32) == Ordering::Less {
                b
            } else {
                a
            }
        }
        // `a` is above the input and `b` is below it: compare the input with their midpoint.
        (Ordering::Less, Ordering::Greater) => {
            let sum = add_decimals(&a_digits, a.1 as i32, &b_digits, b.1 as i32);
            let (midpoint, midpoint_scale) = halve_decimal(&sum.0, sum.1);
            match compare_prefix(prefix, prefix_digits, exponent, sticky, &midpoint, midpoint_scale) {
                Ordering::Greater => a,
                _ => b,
            }
        }
        // `a` is below the input and `b` is above it.
        (Ordering::Greater, Ordering::Less) => {
            let sum = add_decimals(&a_digits, a.1 as i32, &b_digits, b.1 as i32);
            let (midpoint, midpoint_scale) = halve_decimal(&sum.0, sum.1);
            match compare_prefix(prefix, prefix_digits, exponent, sticky, &midpoint, midpoint_scale) {
                Ordering::Greater => b,
                _ => a,
            }
        }
    }
}

impl Decimal {
    pub(in crate::postgres) fn checked_from_postgres<D: ExactSizeIterator<Item = u16>>(
        PostgresDecimal {
            neg,
            scale,
            digits,
            weight,
        }: PostgresDecimal<D>,
    ) -> Option<Self> {
        let digits = digits.into_iter().collect::<Vec<_>>();

        let weight = weight as i32;
        let fractionals_part_count = digits.len() as i32 + (-weight) - 1;
        let integers_part_count = weight + 1;

        let mut integer_part = Self::ZERO;
        if integers_part_count > 0 {
            let (start_integers, integer_digits_count) = if integers_part_count > digits.len() as i32 {
                (integers_part_count - digits.len() as i32, digits.len() as i32)
            } else {
                (0, integers_part_count)
            };
            for &digit in digits.iter().take(integer_digits_count as usize) {
                integer_part = integer_part.checked_mul(Self::from_i128_with_scale(10i128.pow(4), 0))?;
                integer_part = integer_part.checked_add(Self::new(digit as i64, 0))?;
            }
            let scale_pow = 10i128.checked_pow(4 * start_integers as u32)?;
            integer_part = integer_part.checked_mul(Self::try_from_i128_with_scale(scale_pow, 0).ok()?)?;
        }
        if fractionals_part_count <= 0 {
            integer_part.set_sign_negative(neg);
            integer_part.rescale((scale as u32).min(Self::MAX_SCALE));
            return Some(integer_part);
        }

        let Some((first_group_index, first_group)) = digits.iter().enumerate().find(|(_, digit)| **digit != 0) else {
            integer_part.set_sign_negative(neg);
            integer_part.rescale((scale as u32).min(Self::MAX_SCALE));
            return Some(integer_part);
        };

        let mut first_group_digits = 1i128;
        let mut first_group_divisor = 10u16;
        while *first_group >= first_group_divisor {
            first_group_digits += 1;
            first_group_divisor *= 10;
        }
        let exponent = 4 * (weight as i128 - first_group_index as i128) + first_group_digits - 1;
        let mut prefix = 0u128;
        let mut prefix_digits = 0usize;
        let mut sticky = false;
        for (group_index, &group) in digits.iter().enumerate().skip(first_group_index) {
            let group_digits = if group_index == first_group_index {
                first_group_digits
            } else {
                4
            };
            let mut divisor = 10u16.pow((group_digits - 1) as u32);
            for _ in 0..group_digits {
                let digit = (group / divisor) % 10;
                if prefix_digits < PREFIX_DIGITS {
                    prefix = prefix * 10 + digit as u128;
                    prefix_digits += 1;
                } else {
                    sticky |= digit != 0;
                }
                divisor /= 10;
            }
        }

        let max_mantissa = (1u128 << 96) - 1;
        let mut rounded: Option<(u128, u32)> = None;
        for candidate_scale in (0..=Self::MAX_SCALE).rev() {
            let coefficient_digits = exponent + candidate_scale as i128 + 1;
            if coefficient_digits > 29 {
                continue;
            }

            let (coefficient, guard, remaining_nonzero) = if coefficient_digits < 0 {
                (0, 0, false)
            } else if coefficient_digits == 0 {
                let divisor = 10u128.pow((prefix_digits - 1) as u32);
                (0, (prefix / divisor) as u8, prefix % divisor != 0 || sticky)
            } else {
                let coefficient_digits = coefficient_digits as usize;
                if coefficient_digits >= prefix_digits {
                    (
                        prefix * 10u128.pow((coefficient_digits - prefix_digits) as u32),
                        0,
                        sticky,
                    )
                } else {
                    let divisor = 10u128.pow((prefix_digits - coefficient_digits) as u32);
                    let guard_divisor = divisor / 10;
                    (
                        prefix / divisor,
                        ((prefix / guard_divisor) % 10) as u8,
                        prefix % guard_divisor != 0 || sticky,
                    )
                }
            };

            let increment = guard > 5
                || (guard == 5 && (remaining_nonzero || candidate_scale == Self::MAX_SCALE || coefficient % 2 == 1));
            let candidate = (coefficient + u128::from(increment)).min(max_mantissa);
            rounded = Some(match rounded {
                None => (candidate, candidate_scale),
                Some(previous) => closest_candidate(
                    prefix,
                    prefix_digits,
                    exponent as i32,
                    sticky,
                    (candidate, candidate_scale),
                    previous,
                ),
            });
        }

        let (coefficient, candidate_scale) = rounded?;
        let mut result = Self::try_from_i128_with_scale(coefficient as i128, candidate_scale).ok()?;
        result.set_sign_negative(neg);
        result.rescale((scale as u32).min(Self::MAX_SCALE));
        Some(result)
    }

    pub(in crate::postgres) fn to_postgres(self) -> PostgresDecimal<Vec<i16>> {
        if self.is_zero() {
            return PostgresDecimal {
                neg: false,
                weight: 0,
                scale: self.scale() as u16,
                digits: vec![],
            };
        }
        let scale = self.scale() as u16;

        let groups_diff = scale & 0x3; // groups_diff = scale % 4

        let mut mantissa = self.mantissa_array4();

        if groups_diff > 0 {
            let remainder = 4 - groups_diff;
            let power = 10u32.pow(u32::from(remainder));
            mul_by_u32(&mut mantissa, power);
        }

        // array to store max mantissa of Decimal in Postgres decimal format
        const MAX_GROUP_COUNT: usize = 8;
        let mut digits = Vec::with_capacity(MAX_GROUP_COUNT);

        while !is_all_zero(&mantissa) {
            let digit = div_by_u32(&mut mantissa, 10000) as u16;
            digits.push(digit.try_into().unwrap());
        }
        digits.reverse();
        let digits_after_decimal = scale.div_ceil(4);
        let weight = digits.len() as i16 - digits_after_decimal as i16 - 1;

        let unnecessary_zeroes = if weight >= 0 {
            let index_of_decimal = (weight + 1) as usize;
            digits
                .get(index_of_decimal..)
                .expect("enough digits exist")
                .iter()
                .rev()
                .take_while(|i| **i == 0)
                .count()
        } else {
            0
        };
        let relevant_digits = digits.len() - unnecessary_zeroes;
        digits.truncate(relevant_digits);

        PostgresDecimal {
            neg: self.is_sign_negative(),
            digits,
            scale,
            weight,
        }
    }
}

#[cfg(test)]
mod test {
    use super::*;

    #[test]
    fn weight_i16_min_does_not_panic() {
        // -weight on i16::MIN overflows in debug builds; value is too small for Decimal
        let result = Decimal::checked_from_postgres(PostgresDecimal {
            neg: false,
            weight: i16::MIN,
            scale: 0,
            digits: std::iter::once(1u16),
        });
        assert!(result.is_none() || result == Some(Decimal::ZERO));
    }

    #[test]
    fn large_weight_returns_none_not_panic() {
        // weight=11 → start_integers=11 → 10i128.pow(44) overflows; must return None, not panic.
        // Represents e.g. 1e44 stored as ndigits=1, weight=11, digits=[1].
        let result = Decimal::checked_from_postgres(PostgresDecimal {
            neg: false,
            weight: 11,
            scale: 0,
            digits: std::iter::once(1u16),
        });
        assert!(
            result.is_none(),
            "expected None for value exceeding Decimal::MAX, got {result:?}"
        );
    }
}
