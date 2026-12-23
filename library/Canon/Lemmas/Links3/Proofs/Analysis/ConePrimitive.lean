import Canon.Lemmas.Analysis.AveragedPoincare
import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic

/-!
# The cone primitive of a one-form

The primitive that the Poincaré lemma gives to a one-form on a star-shaped domain is its integral
along the segment from the centre.

## Main results

* `Published3.Links.ConePrimitive.conePrimitive_eq`
-/

namespace Published3.Links.ConePrimitive

/-- **The cone primitive of a one-form is its integral along the segment from the centre.** -/
theorem conePrimitive_eq {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (β : E → E →L[ℝ] F) (a x : E) :
    AveragedPoincare.conePrimitive β a x = curveIntegral β (Path.segment a x) := by
  rw [curveIntegral_segment, AveragedPoincare.conePrimitive]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp [AffineMap.lineMap_apply, add_comm]

end Published3.Links.ConePrimitive
