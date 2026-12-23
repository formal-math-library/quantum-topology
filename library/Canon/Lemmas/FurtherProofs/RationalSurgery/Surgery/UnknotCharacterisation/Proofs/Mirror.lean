/-
Mirror images of knots and of their surgeries.
-/
import Canon.Lemmas.Knot.SphereReflection
import Canon.Lemmas.FurtherProofs.RationalSurgery.Knot.ConnectedSum

/-!
# Mirror images in the surgery characterisation of the unknot

With the orientation of the result reversed, the `p / q` surgery on a knot is the `-p / q`
surgery on its mirror image.  The unknot is its own mirror image and mirror images have
homeomorphic complements, so the question for a negative slope is the one for a positive slope.

## Main results

* `Knot.isotopicB_unknot_mapDiffeo_reflect_iff`: the mirror image is the unknot exactly when the
  knot is.
-/

noncomputable section

open Metric
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.Knot

open _root_.Knot

/-- Reflecting a link of the sphere twice gives it back. -/
theorem mapDiffeo_reflect_reflect {m : ℕ}
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    (L.mapDiffeo Braid.reflectDiffeomorph).mapDiffeo Braid.reflectDiffeomorph = L :=
  Link.ext fun i t => sphereReflect_sphereReflect (L i t)

/-- The reflection of the sphere fixes the unknot. -/
theorem mapDiffeo_reflect_unknot :
    unknot.toSphere.mapDiffeo Braid.reflectDiffeomorph = unknot.toSphere := by
  rw [← Braid.mirror_toSphere_eq_mapDiffeo, mirror_unknot_eq]

/-- The mirror image of a knot is the unknot exactly when the knot is. -/
theorem isotopicB_unknot_mapDiffeo_reflect_iff
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    (K.mapDiffeo Braid.reflectDiffeomorph).IsotopicB unknot.toSphere ↔
      K.IsotopicB unknot.toSphere := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> have h' := h.mapDiffeo Braid.reflectDiffeomorph
  · rwa [mapDiffeo_reflect_reflect, mapDiffeo_reflect_unknot] at h'
  · rwa [mapDiffeo_reflect_unknot] at h'

end FurtherProofs.RationalSurgery.Knot

end
