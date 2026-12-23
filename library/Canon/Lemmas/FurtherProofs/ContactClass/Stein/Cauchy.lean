/-
Cauchy's estimates for holomorphic functions of two variables.
-/
import Canon.Lemmas.ContactOpenBook.ScaledBound
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

/-!
# Cauchy's estimates at a scale

A bounded holomorphic function of two variables has bounds at the scale of the distance to the
boundary.

## Main results

* `FurtherProofs.ContactClass.Stein.isScaledBound_of_differentiableOn`: these bounds.
-/

open scoped ContDiff
open Set Metric ContactOpenBook

noncomputable section

namespace FurtherProofs.ContactClass.Stein

/-- A holomorphic function with bound `M` on the `r`-neighbourhood of a set has the bound `M` on the
set at the scale `r / 2`. -/
theorem isScaledBound_of_differentiableOn {f : ℂ × ℂ → ℂ} {U O : Set (ℂ × ℂ)} (hO : IsOpen O)
    (hf : DifferentiableOn ℂ f O) {r M : ℝ} (hr : 0 < r) (hU : ∀ y ∈ U, closedBall y r ⊆ O)
    (hM : ∀ y ∈ O, ‖f y‖ ≤ M) : IsScaledBound ((2 / r) ^ 2) M U f := by
  have hUO : U ⊆ O := fun y hy => hU y hy (mem_closedBall_self hr.le)
  have hsm := StableMappingClass.Moduli.contDiffOn_of_differentiableOn hO hf
  refine ⟨(hsm.mono hUO).restrict_scalars ℝ, fun y hy j hj => ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM y (hUO hy))
  have hy' : ContDiffAt ℂ j f y :=
    (hsm.contDiffAt (hO.mem_nhds (hUO hy))).of_le (by exact_mod_cast le_top)
  rw [← hy'.restrictScalars_iteratedFDeriv (𝕜 := ℝ), Function.comp_apply,
    ContinuousMultilinearMap.norm_restrictScalars, Real.sqrt_sq (by positivity)]
  refine (StableMappingClass.Moduli.norm_iteratedFDeriv_le hO hf hr (hU y hy)
    (fun z hz => hM z (hU y hy hz)) j).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ j) hM0
  exact div_le_div_of_nonneg_right (by exact_mod_cast hj) hr.le

end FurtherProofs.ContactClass.Stein
