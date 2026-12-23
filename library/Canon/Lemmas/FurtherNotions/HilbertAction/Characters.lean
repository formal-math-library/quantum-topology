/-
Factors that do not vanish for independent characters.
-/
import Canon.Lemmas.FurtherTheory.EllipticHall.GenericParameters
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Independent characters of the torus

The factors `1 - q^a t^b` do not vanish for independent characters, so the coefficient of one box in
the image of the empty subscheme can be simplified, and the generators of the elliptic Hall algebra
have the same coefficients as the operators of the flags of ideals, up to a factor.
-/

namespace FurtherNotions.HilbertAction

open FurtherTheory

variable {K : Type*} [Field K] [CharZero K] {q t : K}

/-- No character of the torus but the trivial one is `1`. -/
theorem one_sub_ne_zero (hqt : AlgebraicIndependent ℚ ![q, t]) {a b : ℤ} (h : a ≠ 0 ∨ b ≠ 0) :
    1 - q ^ a * t ^ b ≠ 0 := fun e => by
  have := eq_zero_of_zpow_mul_zpow_eq_one hqt (sub_eq_zero.1 e).symm
  omega

/-- The factor between the operators of the flags of ideals and the generators. -/
theorem slope_mul_eq_iff (hqt : AlgebraicIndependent ℚ ![q, t]) (N : ℤ) (a b : K) :
    (q - 1) * (1 - t) / (-t) ^ N * a = b ↔ a = (-t) ^ N / ((q - 1) * (1 - t)) * b := by
  have h1 : q - 1 ≠ 0 := neg_ne_zero.1 (by
    simpa using one_sub_ne_zero hqt (a := 1) (b := 0) (by decide))
  have h2 : 1 - t ≠ 0 := by simpa using one_sub_ne_zero hqt (a := 0) (b := 1) (by decide)
  have h3 : (-t) ^ N ≠ 0 := zpow_ne_zero _ (neg_ne_zero.2 (hqt.ne_zero 1))
  rw [← inv_div, inv_mul_eq_iff_eq_mul₀ (div_ne_zero h3 (mul_ne_zero h1 h2))]

end FurtherNotions.HilbertAction
