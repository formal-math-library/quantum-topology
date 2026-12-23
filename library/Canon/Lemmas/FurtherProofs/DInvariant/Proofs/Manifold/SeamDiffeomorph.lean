import Canon.Lemmas.Manifold.HalfLine

/-!
# A manifold glued from two pieces along a face is unique

Let two manifolds `A` and `B` have a common face `F`, with a collar `c₁` of `F` in `A` and a
collar `c₂` of `F` in `B`. A manifold `X` with maps `j₁ : A → X` and `j₂ : B → X` is the two
pieces glued along the face when the maps are injective, cover `X`, agree exactly on the face,
are local diffeomorphisms off the face, and the two collars make a map `ℝ × F → X` which is a
local diffeomorphism along `0 × F`. Two manifolds that are glued from the same pieces in this
sense are diffeomorphic by a diffeomorphism that matches the pieces.
-/

open scoped Manifold ContDiff Topology

open Set Function

noncomputable section

namespace FurtherProofs.DInvariant.Manifold

open _root_.Manifold

section Cover

/-- A point of the product of the half line with `F` whose half-line coordinate is `0` is of the
form `(0, y)`. -/
theorem eq_halfLineMk_zero_prod {F : Type*} {p : EuclideanHalfSpace 1 × F} (h : p.1.1 0 = 0) :
    p = (halfLineMk 0, p.2) :=
  Prod.ext (halfLine_ext (by rw [halfLineCoord_mk, max_self]; exact h)) rfl

end Cover

end FurtherProofs.DInvariant.Manifold

end
