/-
The substitution of a multiple of the variable into a formal Laurent series.
-/
import Mathlib.RingTheory.LaurentSeries

/-!
# Scaling of the variable of Laurent series

For a non-zero `q` the substitution `t ↦ q t` multiplies the coefficient of degree `n` by `q ^ n`
and is an algebra endomorphism of the Laurent series.

## Main definitions

* `LaurentSeries.scaleVariable`: the substitution.
-/

open HahnSeries

noncomputable section

namespace LaurentSeries

universe u

variable {k : Type u} [Field k]

attribute [local instance 1100] HahnSeries.instAlgebra

/-- The series with the coefficient of degree `n` multiplied by `q ^ n`. -/
def scaledSeries (q : k) (f : LaurentSeries k) : LaurentSeries k where
  coeff n := q ^ n * f.coeff n
  isPWO_support' := f.isPWO_support.mono (Function.support_mul_subset_right _ _)

/-- The substitution `t ↦ q t`. -/
def scaleVariable {q : k} (hq : q ≠ 0) : LaurentSeries k →ₐ[k] LaurentSeries k where
  toFun := scaledSeries q
  map_one' := HahnSeries.ext (funext fun n => by
    show q ^ n * _ = _
    rcases eq_or_ne n 0 with rfl | h
    · simp
    · simp [HahnSeries.coeff_one, h])
  map_mul' f g := HahnSeries.ext (funext fun n => by
    show q ^ n * (f * g).coeff n = (scaledSeries q f * scaledSeries q g).coeff n
    rw [HahnSeries.coeff_mul, HahnSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr (Finset.ext fun ij => ?_) fun ij hij => ?_
    · simp only [Finset.mem_antidiagonal, HahnSeries.mem_support, scaledSeries, ne_eq, mul_eq_zero,
        zpow_ne_zero _ hq, false_or]
    · show _ = q ^ ij.1 * f.coeff ij.1 * (q ^ ij.2 * g.coeff ij.2)
      rw [← (Finset.mem_antidiagonal.mp hij).2.2, zpow_add₀ hq]
      ring)
  map_zero' := HahnSeries.ext (funext fun n => mul_zero _)
  map_add' f g := HahnSeries.ext (funext fun n => mul_add _ _ _)
  commutes' a := HahnSeries.ext (funext fun n => by
    show q ^ n * _ = _
    rw [HahnSeries.algebraMap_apply, HahnSeries.C_apply]
    rcases eq_or_ne n 0 with rfl | h
    · simp
    · simp [h])

/-- The coefficients of a scaled series. -/
theorem scaleVariable_coeff {q : k} (hq : q ≠ 0) (f : LaurentSeries k) (n : ℤ) :
    (scaleVariable hq f).coeff n = q ^ n * f.coeff n := rfl

/-- The scaling of a monomial. -/
theorem scaleVariable_single {q : k} (hq : q ≠ 0) (m : ℤ) (a : k) :
    scaleVariable hq (single m a) = single m (q ^ m * a) := HahnSeries.ext (funext fun n => by
  rw [scaleVariable_coeff]
  rcases eq_or_ne n m with rfl | h
  · simp
  · simp [coeff_single_of_ne h])

end LaurentSeries

end
