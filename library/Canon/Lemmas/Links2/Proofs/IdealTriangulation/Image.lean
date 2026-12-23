/-
The image of an ideal triangulation under a homeomorphism: the construction used in the proofs and
the official one.
-/
import Canon.Lemmas.Skein.IntervalCollapse.Triangulation
import Canon.Published2.IdealTriangulation.Image

/-!
# The image of an ideal triangulation under a homeomorphism

The proofs follow an ideal triangulation by a homeomorphism,
`Surface.IdealTriangulation.pushforward`. The result is the official image of the triangulation,
`Published2.IdealTriangulation.image`.

## Main results

* `Published2.Links.IdealTriangulation.pushforward_eq_image`: the two triangulations are the same.
-/

namespace Published2.Links.IdealTriangulation

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {F E : Type*}

/-- An ideal triangulation followed by a homeomorphism in the sense of the proofs is its official
image under the homeomorphism. -/
theorem pushforward_eq_image (T : Surface.IdealTriangulation S F E) (φ : S ≃ₜ S') :
    T.pushforward φ = Published2.IdealTriangulation.image φ T :=
  rfl

end Published2.Links.IdealTriangulation
