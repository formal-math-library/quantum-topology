/-
The writhe of a framed link with chosen directions, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.Knot.SpatialFramedLink
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.Basic
import Canon.Published2.FramedLinkWrithe

/-!
# The writhe of a framed link with chosen directions

The framed links of the proofs consist of closed curves in space with vector fields along them. With
the numbers of turns of the fields they give official framed links of the 3-sphere. The writhes
agree, for every choice of the directions of the components.

## Main statement

* `Published2.Links.FramedLink.orientedWrithe_eq_writhe`
-/

noncomputable section

open scoped Manifold
open Canon.Skein.WritheForm

namespace Published2.Links.FramedLink

/-- **The writhes agree**: for every framed link in space and every choice `σ` of the directions of
its components, `Canon.Skein.WritheForm.orientedWrithe` is the official writhe of the corresponding
framed link of the 3-sphere. -/
theorem orientedWrithe_eq_writhe (L : Canon.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (σ : Fin L.numComponents → ℤˣ) :
    orientedWrithe L σ =
      Published2.FramedLink.writhe (SpatialFramedLink.sphereLink (toSpatial L)) σ := by
  rw [orientedWrithe, SpatialFramedLink.linkingMatrix_eq]
  rfl

end Published2.Links.FramedLink
