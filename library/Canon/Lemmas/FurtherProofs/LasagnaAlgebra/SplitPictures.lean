/-
Pictures of two separated links of space side by side.
-/
import Canon.FoamCategories.Lasagna.LinkKhR
import Canon.Lemmas.Lasagna.GlTwo.SpaceTheory
import Canon.Lemmas.FurtherProofs.SplitProduct.Drawings.Beside

/-!
# Split pictures

A split picture of two links separated by the planes `x₀ = c`, `a ≤ c ≤ b`, is a picture of each
and one of their union: the tracks stay on their sides of all these planes and the union is drawn
as the two side by side.

## Main definitions

* `FurtherProofs.LasagnaAlgebra.SplitPictures`: the pictures.
-/

open FoamCat Lasagna.GlTwo

noncomputable section

namespace FurtherProofs.LasagnaAlgebra

/-- Pictures of two links and of their union, drawn side by side, whose tracks keep to the two
sides of the planes `x₀ = c` with `a ≤ c ≤ b`. -/
structure SplitPictures {A B : SpaceLink} (h : IsSeparated A B) (a b : ℝ) where
  /-- The picture of the first link. -/
  left : LinkPicture A.2
  /-- The picture of the second link. -/
  right : LinkPicture B.2
  /-- The picture of the union. -/
  whole : LinkPicture (A.join B h).2
  /-- The union is drawn as the two links side by side. -/
  isBeside : SplitProduct.IsBeside left.target right.target whole.target
  /-- The track of the union is the union of the tracks. -/
  isUnionOf : IsUnionOf (L := A) (L' := ⟨_, left.target.link⟩) (K := B)
    (K' := ⟨_, right.target.link⟩) (U := A.join B h) (U' := ⟨_, whole.target.link⟩)
    whole.track left.track right.track
  /-- The first track lies left of all the planes. -/
  lt_left : ∀ p ∈ left.track.carrier, p.1 0 < a
  /-- The second track lies right of all the planes. -/
  lt_right : ∀ p ∈ right.track.carrier, b < p.1 0

/-- Pictures for an interval of planes serve any interval inside. -/
def SplitPictures.mono {A B : SpaceLink} {h : IsSeparated A B} {a b a' b' : ℝ}
    (P : SplitPictures h a b) (ha : a ≤ a') (hb : b' ≤ b) : SplitPictures h a' b' where
  left := P.left
  right := P.right
  whole := P.whole
  isBeside := P.isBeside
  isUnionOf := P.isUnionOf
  lt_left p hp := (P.lt_left p hp).trans_le ha
  lt_right p hp := hb.trans_lt (P.lt_right p hp)

end FurtherProofs.LasagnaAlgebra

end
