/-
The places of the field of rational functions at the points of the line.
-/
import Canon.Lemmas.AlgebraicSet.LineCurve
import Canon.Published2.AffineLine.Place

/-!
# The places at the points of the line

The proofs about curves with a rational coordinate use the place `AlgebraicSet.placeAt a` of the
field of rational functions at a point `a` of the line.  It is `Published2.AffineLine.place a`, over
every field and for every point.
-/

namespace Published2.Links.AffineLine

/-- **The place at a point of the line.**  Over every field `k` and for every `a` in `k` the place
of `k(X)` at `a` of the proofs is the official one: the same functions have no pole. -/
theorem placeAt_eq {k : Type*} [Field k] (a : k) :
    AlgebraicSet.placeAt a = Published2.AffineLine.place a :=
  rfl

end Published2.Links.AffineLine
