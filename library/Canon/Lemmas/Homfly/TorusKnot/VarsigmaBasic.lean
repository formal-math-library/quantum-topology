/-
The series `q^a` and `q^(a/2) - q^(-a/2)`.
-/
import Canon.Lemmas.Homfly.TorusKnot.VertexOperator

/-!
# The series `q^a` and `ς(a)`

## Main results

* `Homfly.TorusKnot.expPow_add`: powers add.
* `Homfly.TorusKnot.varsigma_eq_halfPow`: `ς` through half powers.
* `Homfly.TorusKnot.varsigma_ne_zero`: `ς(a) ≠ 0` for `a ≠ 0`.
-/

noncomputable section

namespace Homfly.TorusKnot

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Over the complex numbers `expPow` is `qPow`. -/
theorem expPow_eq_qPow (a : ℂ) : expPow a = qPow a := rfl

/-- Powers add. -/
theorem expPow_add (a b : R) : expPow (a + b) = expPow a * expPow b := by
  rw [expPow, expPow, expPow, ← map_mul, PowerSeries.exp_mul_exp_eq_exp_add]

/-- The power `0` is `1`. -/
@[simp]
theorem expPow_zero : expPow (0 : R) = 1 := by
  rw [expPow, PowerSeries.rescale_zero_apply, PowerSeries.constantCoeff_exp, map_one, map_one]

/-- Natural powers of a power. -/
theorem expPow_pow (a : R) (k : ℕ) : expPow a ^ k = expPow ((k : R) * a) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← expPow_add, Nat.cast_succ, add_mul, one_mul]

/-- The half of an argument as a power: `q^(a/2)`. -/
def halfPow (a : R) : LaurentSeries R :=
  expPow ((2⁻¹ : ℚ) • a)

/-- The series `ς` through half powers. -/
theorem varsigma_eq_halfPow (a : R) : varsigma a = halfPow a - halfPow (-a) := by
  rw [varsigma, halfPow, halfPow, smul_neg]

/-- Half powers add. -/
theorem halfPow_add (a b : R) : halfPow (a + b) = halfPow a * halfPow b := by
  rw [halfPow, halfPow, halfPow, smul_add, expPow_add]

/-- The half power `0` is `1`. -/
@[simp]
theorem halfPow_zero : halfPow (0 : R) = 1 := by
  simp [halfPow]

/-- A half power times its inverse is `1`. -/
theorem halfPow_mul_neg (a : R) : halfPow a * halfPow (-a) = 1 := by
  rw [← halfPow_add, add_neg_cancel, halfPow_zero]

/-- Natural powers of a half power. -/
theorem halfPow_pow (a : R) (k : ℕ) : halfPow a ^ k = halfPow ((k : R) * a) := by
  rw [halfPow, halfPow, expPow_pow, mul_smul_comm]

/-- The series `ς` is odd. -/
@[simp]
theorem varsigma_neg (a : R) : varsigma (-a) = -varsigma a := by
  rw [varsigma_eq_halfPow, varsigma_eq_halfPow, neg_neg, neg_sub]

/-- The series `ς` vanishes at `0`. -/
@[simp]
theorem varsigma_zero : varsigma (0 : R) = 0 := by
  simp [varsigma]

/-- The product of two values of `ς`. -/
theorem varsigma_mul_varsigma (a b : R) :
    varsigma a * varsigma b =
      halfPow (a + b) + halfPow (-(a + b)) - (halfPow (a - b) + halfPow (-(a - b))) := by
  rw [varsigma_eq_halfPow, varsigma_eq_halfPow, neg_add, neg_sub, sub_eq_add_neg a b, sub_eq_add_neg b a,
    halfPow_add, halfPow_add, halfPow_add, halfPow_add]
  ring

/-- The coefficients of `q^a`. -/
theorem coeff_expPow (a : R) (n : ℕ) :
    (expPow a).coeff n = algebraMap ℚ R (n.factorial : ℚ)⁻¹ * a ^ n := by
  rw [expPow, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp, mul_comm, one_div]

/-- The coefficient of the first power of `ς(a)` is `a`. -/
theorem coeff_varsigma_one (a : R) : (varsigma a).coeff ((1 : ℕ) : ℤ) = a := by
  rw [varsigma, HahnSeries.coeff_sub, coeff_expPow, coeff_expPow]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_mul, pow_one, sub_neg_eq_add]
  rw [← add_smul]
  norm_num

/-- The series `ς(a)` vanishes only at `a = 0`. -/
theorem varsigma_ne_zero {a : R} (ha : a ≠ 0) : varsigma a ≠ 0 := fun h => by
  have h1 := coeff_varsigma_one a
  rw [h] at h1
  exact ha (by simpa using h1.symm)

end Homfly.TorusKnot
