/-
Rules for the Cauchy-Riemann operator.
-/
import Canon.Lemmas.FurtherProofs.HolomorphicCurve.Division
import Mathlib.Analysis.Complex.Conformal

/-!
# The Cauchy-Riemann operator

The operator `∂f/∂x + i ∂f/∂y` satisfies the product rule, and its solutions are the holomorphic
functions.

## Main results

* `HolomorphicCurve.dbar_mul`: the product rule.
* `HolomorphicCurve.differentiableAt_iff_dbar`: holomorphic functions.
-/

namespace HolomorphicCurve

variable {f g : ℂ → ℂ} {z : ℂ}

/-- The product rule. -/
theorem dbar_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbar (fun z => f z * g z) z = f z * dbar g z + dbar f z * g z := by
  rw [dbar, fderiv_fun_mul hf hg, dbar, dbar]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- The operator of a difference. -/
theorem dbar_sub (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbar (fun z => f z - g z) z = dbar f z - dbar g z := by
  rw [dbar, fderiv_fun_sub hf hg, dbar, dbar]
  simp only [sub_apply, smul_eq_mul]
  ring

/-- Holomorphic functions are the solutions of the homogeneous equation. -/
theorem differentiableAt_iff_dbar :
    DifferentiableAt ℂ f z ↔ DifferentiableAt ℝ f z ∧ dbar f z = 0 := by
  rw [differentiableAt_complex_iff_differentiableAt_real, dbar]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩ <;> simp only [smul_eq_mul] at *
  · rw [h]
    linear_combination fderiv ℝ f z 1 * Complex.I_mul_I
  · linear_combination -Complex.I * h + fderiv ℝ f z Complex.I * Complex.I_mul_I

end HolomorphicCurve
