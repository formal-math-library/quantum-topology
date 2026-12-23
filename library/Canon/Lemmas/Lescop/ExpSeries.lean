/-
The exponential series of an integral combination of real exponents.
-/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Exponential series with real exponents

`Lescop.expSeries` sends `∑ c t` in `ℤ[ℝ]` to the series `∑ c exp (t X)`.

## Main definitions

* `Lescop.expSeries`: the ring homomorphism.
-/

noncomputable section

namespace Lescop

open AddMonoidAlgebra PowerSeries

/-- The exponential `exp (t X)` as a monoid homomorphism in `t`. -/
def realExpHom : Multiplicative ℝ →* PowerSeries ℝ where
  toFun t := rescale t.toAdd (exp ℝ)
  map_one' := by simp [rescale_zero]
  map_mul' s t := by rw [toAdd_mul, exp_mul_exp_eq_exp_add]

/-- The series `∑ c exp (t X)` of `∑ c t`. -/
def expSeries : AddMonoidAlgebra ℤ ℝ →+* PowerSeries ℝ :=
  (AddMonoidAlgebra.lift ℤ (PowerSeries ℝ) ℝ realExpHom).toRingHom

theorem expSeries_single (t : ℝ) (c : ℤ) :
    expSeries (single t c) = PowerSeries.C (c : ℝ) * rescale t (exp ℝ) := by
  simp [expSeries, realExpHom, Algebra.smul_def]

theorem coeff_expSeries_single (d : ℕ) (t : ℝ) (c : ℤ) :
    coeff d (expSeries (single t c)) = c * t ^ d / d.factorial := by
  rw [expSeries_single, coeff_C_mul, coeff_rescale, coeff_exp]
  simp [div_eq_mul_inv]
  ring

theorem coeff_zero_expSeries_single (t : ℝ) (c : ℤ) : coeff 0 (expSeries (single t c)) = c := by
  simp [coeff_expSeries_single]

theorem coeff_one_expSeries_single (t : ℝ) (c : ℤ) :
    coeff 1 (expSeries (single t c)) = c * t := by
  simp [coeff_expSeries_single]

theorem coeff_two_expSeries_single (t : ℝ) (c : ℤ) :
    coeff 2 (expSeries (single t c)) = c * t ^ 2 / 2 := by
  simp [coeff_expSeries_single]

@[simp]
theorem constantCoeff_expSeries_single (t : ℝ) (c : ℤ) :
    constantCoeff (expSeries (single t c)) = c := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_zero_expSeries_single]

theorem coeff_one_mul_eq (p q : PowerSeries ℝ) :
    coeff 1 (p * q) = coeff 0 p * coeff 1 q + coeff 1 p * coeff 0 q := by
  simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]

theorem coeff_two_mul_eq (p q : PowerSeries ℝ) :
    coeff 2 (p * q) = coeff 0 p * coeff 2 q + coeff 1 p * coeff 1 q + coeff 2 p * coeff 0 q := by
  simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, add_assoc]

end Lescop

end
