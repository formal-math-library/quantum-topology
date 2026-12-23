/-
The mirror image of a link of the sphere as a reflection.
-/
import Canon.Knot.SphereMirror
import Canon.Lemmas.Knot.SphereReflection

/-!
# The mirror image of the sphere as a reflection

## Main results

* `Knot.Link.sphereMirror_eq_reflected`: the mirror image is the image under the reflection
  diffeomorphism.
-/

open scoped Manifold

noncomputable section

namespace Knot

/-- The mirror image of a link of the sphere is its image under the reflection diffeomorphism. -/
theorem Link.sphereMirror_eq_reflected {n : ℕ}
    (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    L.sphereMirror = L.mapDiffeo Braid.reflectDiffeomorph := by
  refine Link.ext fun i t => Subtype.ext ?_
  show sphereMirrorMap (L i t) = reflectFour (L i t)
  rw [sphereMirrorMap_apply, reflectFour_apply]

end Knot
