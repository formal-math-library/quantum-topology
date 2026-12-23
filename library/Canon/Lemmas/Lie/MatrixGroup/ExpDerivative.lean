/-
The derivative of the exponential of a Banach algebra away from the origin.
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The derivative of the exponential

In a real Banach algebra the exponential of a curve `Z` has at `t` the derivative
`exp (Z t) ∫₀¹ exp (-u Z t) Z' exp (u Z t) du`, by Duhamel's formula
`exp (-A) exp B - 1 = ∫₀¹ exp (-u A) (B - A) exp (u B) du`.

## Main results

* `NormedSpace.exp_neg_mul_exp_sub_one`: Duhamel's formula.
* `NormedSpace.hasDerivAt_exp_comp`: the derivative of the exponential of a curve.
-/

open Filter Topology MeasureTheory
open scoped Topology

namespace NormedSpace

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- `exp (-x) * exp x = 1`. -/
theorem exp_neg_mul_exp (x : 𝔸) : exp (-x) * exp x = 1 := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  rw [← exp_add_of_commute (Commute.neg_left (Commute.refl _)), neg_add_cancel, exp_zero]

/-- `exp x * exp (-x) = 1`. -/
theorem exp_mul_exp_neg (x : 𝔸) : exp x * exp (-x) = 1 := by
  simpa using exp_neg_mul_exp (-x)

/-- A one-parameter group is continuous. -/
theorem continuous_exp_smul (A : 𝔸) : Continuous fun u : ℝ => exp (u • A) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  fun_prop

/-- The derivative of `u ↦ exp (-u A) * exp (u B)`. -/
theorem hasDerivAt_exp_neg_mul_exp (A B : 𝔸) (u : ℝ) :
    HasDerivAt (fun u : ℝ => exp ((-u) • A) * exp (u • B))
      (exp ((-u) • A) * (B - A) * exp (u • B)) u := by
  have h1 : HasDerivAt (fun u : ℝ => exp ((-u) • A)) (exp (u • -A) * -A) u := by
    simpa [neg_smul, smul_neg] using hasDerivAt_exp_smul_const (-A) u
  refine (h1.mul (hasDerivAt_exp_smul_const' B u)).congr_deriv ?_
  rw [smul_neg, ← neg_smul]
  noncomm_ring

/-- **Duhamel's formula.** -/
theorem exp_neg_mul_exp_sub_one (A B : 𝔸) :
    exp (-A) * exp B - 1 = ∫ u in (0 : ℝ)..1, exp ((-u) • A) * (B - A) * exp (u • B) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hasDerivAt_exp_neg_mul_exp A B u)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [h]
  simp

/-- The derivative of the exponential along a line. -/
theorem hasDerivAt_exp_line (A W : 𝔸) :
    HasDerivAt (fun ε : ℝ => exp (A + ε • W))
      (exp A * ∫ u in (0 : ℝ)..1, exp ((-u) • A) * W * exp (u • A)) 0 := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  set I : ℝ → 𝔸 := fun ε => ∫ u in (0 : ℝ)..1, exp ((-u) • A) * W * exp (u • (A + ε • W)) with hI
  have hc : Continuous I :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1
  have hI0 : I 0 = ∫ u in (0 : ℝ)..1, exp ((-u) • A) * W * exp (u • A) := by simp [hI]
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hs : Tendsto (fun ε => exp A * I ε) (𝓝[≠] 0) (𝓝 (exp A * I 0)) :=
    ((continuous_const.mul hc).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [hI0] at hs
  refine hs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : ε ≠ 0 := hε
  have h := exp_neg_mul_exp_sub_one A (A + ε • W)
  simp only [add_sub_cancel_left, mul_smul_comm, smul_mul_assoc, intervalIntegral.integral_smul]
    at h
  have h2 : exp (A + ε • W) - exp A = exp A * (exp (-A) * exp (A + ε • W) - 1) := by
    rw [mul_sub, ← mul_assoc, exp_mul_exp_neg, one_mul, mul_one]
  rw [zero_add, zero_smul, add_zero, h2, h, mul_smul_comm, smul_smul, inv_mul_cancel₀ hε',
    one_smul]

/-- **The derivative of the exponential of a curve.** -/
theorem hasDerivAt_exp_comp {Z : ℝ → 𝔸} {Z' : 𝔸} {t : ℝ} (hZ : HasDerivAt Z Z' t) :
    HasDerivAt (fun t => exp (Z t))
      (exp (Z t) * ∫ u in (0 : ℝ)..1, exp ((-u) • Z t) * Z' * exp (u • Z t)) t := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hd : HasFDerivAt (exp : 𝔸 → 𝔸) (fderiv ℝ exp (Z t)) (Z t) :=
    (exp_analytic (𝕂 := ℝ) (Z t)).differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun ε : ℝ => exp (Z t + ε • Z')) (fderiv ℝ exp (Z t) Z') 0 := by
    have h1 : HasDerivAt (fun ε : ℝ => Z t + ε • Z') Z' 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Z').const_add (Z t)
    exact HasFDerivAt.comp_hasDerivAt_of_eq 0 hd h1 (by simp)
  rw [← hline.unique (hasDerivAt_exp_line (Z t) Z')]
  exact hd.comp_hasDerivAt t hZ

end NormedSpace
