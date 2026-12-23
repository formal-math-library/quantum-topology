/-
The reversed mirror image of a knot, taken by any orientation-reversing homeomorphism.
-/
import Canon.Lemmas.Knot.MirrorReflection

/-!
# The reversed mirror image does not depend on the mirror

The reversed mirror image of a knot of the 3-sphere is formed with the reflection in one great
2-sphere.  Every homeomorphism of the sphere that reverses the orientation gives an equivalent knot.

## Main results

* `Knot.homeomorphEquivalent_reversedMirror`
-/

open Metric Manifold
open scoped Manifold

namespace Knot

/-- **The reversed mirror image.**  The image of a knot under any homeomorphism of the 3-sphere that
reverses the orientation, run backwards, is equivalent to its reversed mirror image. -/
theorem homeomorphEquivalent_reversedMirror
    {r : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hr : (sphereOrientation 3).HomeomorphPreserves (-sphereOrientation 3) r)
    (k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    HomeomorphEquivalent (r ∘ reverseCurve k) (reversedMirror k) := by
  refine ⟨r.symm.trans mirrorReflection, ?_, Homeomorph.refl Circle,
    ContinuousMap.Homotopic.refl _, fun z => congrArg mirrorReflection (r.symm_apply_apply _)⟩
  have h := (hr.symm_of_isInteriorPoint fun y _ =>
    BoundarylessManifold.isInteriorPoint).trans_of_isInteriorPoint
      homeomorphPreserves_neg_mirrorReflection fun y _ => BoundarylessManifold.isInteriorPoint
  refine Orientation.homeomorphPreserves_iff_forall_exists_chart.2 fun x hx => ?_
  obtain ⟨A, U, G, hA, hU, hG, hv⟩ :=
    Orientation.homeomorphPreserves_iff_forall_exists_chart.1 h x hx
  refine ⟨A, U, G, neg_injective ?_, hU, hG, hv⟩
  exact (Orientation.reindex_map_neg A.finrank_eq A _).symm.trans hA

end Knot
