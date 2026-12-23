import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Loops around the components of the complex Hopf link

The complex Hopf link consists of the great circles `t ↦ (e^{it}, 0)` and `t ↦ (0, e^{it})` of
the 3-sphere.  The first one is the great circle `x 2 = x 3 = 0`, and the loops on the unit torus
of the first solid torus of `Kirby.hopfTube k` are loops on the `k` times twisted tube of
`Knot.SphereTube`, whose winding numbers around the first component are known.  The exchange of
the two complex coordinates carries the second component to the first one; it gives the winding
number of a loop around the second component, which counts how often the first complex
coordinate of the loop winds around the origin.  The loops are given by their points only.
-/

open Metric unitInterval

noncomputable section

namespace FurtherProofs.DInvariant.Kirby

/-- The standard diffeomorphism of `ℂ` onto the disc of radius `r` multiplies each point `w` by
the positive number `r / √(1 + |w|²)`. -/
theorem univBall_zero_apply {r : ℝ} (hr : 0 < r) (w : ℂ) :
    OpenPartialHomeomorph.univBall (0 : ℂ) r w = ((r * (√(1 + ‖w‖ ^ 2))⁻¹ : ℝ) : ℂ) * w := by
  have e : OpenPartialHomeomorph.univBall (0 : ℂ) r w =
      (OpenPartialHomeomorph.unitBallBall (0 : ℂ) r hr)
        (OpenPartialHomeomorph.univUnitBall (w : ℂ)) := by
    unfold OpenPartialHomeomorph.univBall
    rw [dif_pos hr]
    rfl
  rw [e, OpenPartialHomeomorph.unitBallBall_apply, OpenPartialHomeomorph.univUnitBall_apply]
  simp only [vadd_eq_add, add_zero, Complex.real_smul]
  push_cast
  ring

/-- The standard diffeomorphism of `ℂ` onto the disc of radius `√2` fixes the unit circle. -/
theorem univBall_sqrt_two_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) :
    OpenPartialHomeomorph.univBall (0 : ℂ) (√2) w = w := by
  rw [univBall_zero_apply (by positivity), hw]
  have h2 : (1 : ℝ) + 1 ^ 2 = 2 := by norm_num
  rw [h2, mul_inv_cancel₀ (by positivity)]
  simp

end FurtherProofs.DInvariant.Kirby
