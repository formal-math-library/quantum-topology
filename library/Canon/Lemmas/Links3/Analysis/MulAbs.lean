/-
The function `t * |t|` is once, but not twice continuously differentiable.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The function `t * |t|`

Its derivative is `2 * |t|`, so it is continuously differentiable, but not smooth.

## Main results

* `Published3.deriv_mul_abs`, `Published3.contDiff_one_mul_abs`, `Published3.not_contDiff_mul_abs`.
-/

open scoped ContDiff

namespace Published3

/-- The function `t * |t|` has the derivative `2 * |t|`. -/
theorem hasDerivAt_mul_abs (t : ℝ) : HasDerivAt (fun t : ℝ => t * |t|) (2 * |t|) t := by
  rcases eq_or_ne t 0 with rfl | ht
  · refine hasDerivAt_iff_tendsto_slope_zero.2 ?_
    have h : Filter.Tendsto (fun t : ℝ => |t|) (nhdsWithin 0 {0}ᶜ) (nhds (2 * |(0 : ℝ)|)) := by
      simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    simp [ht']
  · refine ((hasDerivAt_id t).mul (hasDerivAt_abs ht)).congr_deriv ?_
    rw [id, one_mul, self_mul_sign, two_mul]

/-- The derivative of `t * |t|` is `2 * |t|`. -/
theorem deriv_mul_abs : (deriv fun t : ℝ => t * |t|) = fun t => 2 * |t| :=
  funext fun t => (hasDerivAt_mul_abs t).deriv

/-- The function `t * |t|` is continuously differentiable. -/
theorem contDiff_one_mul_abs : ContDiff ℝ 1 fun t : ℝ => t * |t| :=
  contDiff_one_iff_deriv.2 ⟨fun t => (hasDerivAt_mul_abs t).differentiableAt,
    deriv_mul_abs ▸ continuous_const.mul continuous_abs⟩

/-- The function `t * |t|` is not smooth. -/
theorem not_contDiff_mul_abs : ¬ ContDiff ℝ ∞ fun t : ℝ => t * |t| := by
  intro h
  have h1 : Differentiable ℝ fun t : ℝ => 2 * |t| :=
    deriv_mul_abs ▸ (contDiff_infty_iff_deriv.1 h).2.differentiable (by simp)
  refine not_differentiableAt_abs_zero (((h1 0).const_mul (1 / 2)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => ?_))
  simp

end Published3
