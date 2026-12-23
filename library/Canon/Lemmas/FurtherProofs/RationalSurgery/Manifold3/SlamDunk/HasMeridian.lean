/-
A link with a meridian of one of its components added.
-/
import Canon.Lemmas.Knot.TubeShrink

/-!
# Adding a meridian

`L.HasMeridian j L'` says that the link `L'` of space is the link `L` followed by one more
component, the counterclockwise meridian `t ↦ T j (0, e^{it} / 2)` of the component `j` in some
tube `T` of `L` in the 3-sphere that preserves orientation.

## Main definitions

* `Knot.Link.HasMeridian L j L'`.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace FurtherProofs.RationalSurgery.Knot

open _root_.Knot

namespace Tube

/-- The point of parameter `t` of the meridian of the tube squeezed by `3` is at radius `1/2`. -/
theorem radialShrink_three_exp (t : ℝ) :
    radialShrink 3 (Complex.exp (t * Complex.I)) = Complex.exp (t * Complex.I) / 2 := by
  have h : √(1 + 3 * Complex.normSq (Complex.exp (t * Complex.I))) = 2 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I,
      show (1 : ℝ) + 3 * 1 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [radialShrink, h, Complex.real_smul]
  push_cast
  ring

end Tube

end FurtherProofs.RationalSurgery.Knot

end
