/-
The direction of a complex number depends smoothly on it.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Directions of complex numbers

The point of the unit circle in the direction of a complex number other than zero depends smoothly
on the number.

## Main result

* `FurtherProofs.PropertyP.contMDiffAt_exp_arg`
-/

open Complex Filter
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

/-- The direction of a complex number other than zero depends smoothly on it. -/
theorem contMDiffAt_exp_arg {z : ℂ} (hz : z ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ (fun w => Circle.exp (arg w)) z := by
  have h1 : ContDiffAt ℝ ∞ (fun w => arg z + (log (w / z)).im) z :=
    contDiffAt_const.add (imCLM.contDiff.contDiffAt.comp z
      (((contDiffAt_log (by simp [div_self hz])).restrict_scalars ℝ).comp z
        (contDiffAt_id.div_const z)))
  refine (contMDiff_circleExp.contMDiffAt.comp z h1.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with w (hw : w ≠ 0)
  refine Circle.ext ?_
  have h2 : (‖w / z‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 (div_ne_zero hw hz))
  have h3 : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  simp only [Function.comp_apply, log_im, Circle.exp_add, Circle.coe_mul, Circle.coe_exp]
  refine mul_left_cancel₀ (mul_ne_zero h3 h2) ?_
  rw [mul_mul_mul_comm, norm_mul_exp_arg_mul_I, norm_mul_exp_arg_mul_I, mul_div_cancel₀ _ hz,
    ← ofReal_mul, ← norm_mul, mul_div_cancel₀ _ hz, norm_mul_exp_arg_mul_I]

end FurtherProofs.PropertyP
