/-
Enhanced knot contact homology that is the triple of cords of the knot.
-/
import Canon.Knot.AssociatedSphereLink
import Canon.Knot.PeripheralPair
import Canon.Lemmas.FurtherProofs.KnotContact.Cord.Official

/-!
# The triple of cords of a knot

The group of a knot and its meridian and longitude give a triple of cords.

## Main definitions

* `KnotContact.LinkChoices.HasCordTriple`: the enhanced knot contact homology computed from
  given data is the triple of cords of the knot.
-/

namespace KnotContact.LinkChoices

/-- The enhanced knot contact homology computed from `D` is the triple of cords of the group of the
knot, for a meridian `m` and a longitude `l`.  The class `(i, j)` goes to `l ^ -i * m ^ -j` up to
sign, as words run along the boundary of a disc, against the direction of their chords. -/
def HasCordTriple {K : SpaceKnot} (D : LinkChoices K) : Prop :=
  ∃ (x : K.associatedSphereLink.complement)
    (t : Multiplicative (ℤ × ℤ) →* FundamentalGroup K.associatedSphereLink.complement x),
    Knot.IsPeripheralPair K.associatedSphereLink (t (.ofAdd (0, -1))) (t (.ofAdd (-1, 0))) ∧
      Cord.IsCordTriple D t

end KnotContact.LinkChoices
