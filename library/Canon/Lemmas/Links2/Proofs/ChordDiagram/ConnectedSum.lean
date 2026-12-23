/-
The connected sum of unframed chord diagrams of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.ChordDiagram.Unframed

/-!
# The connected sum of unframed chord diagrams

In the proofs a diagram on a circle is added to a diagram on any skeleton of circles and intervals
at one of its components by `Canon.FiniteType.ChordSpace.connectSumAt`.  Officially a diagram on a
circle is added along the `i`-th of `k` circles by `ChordDiagram.ReducedSpace.connectedSum i`.  On a
skeleton without intervals the two connected sums agree, under the isomorphism
`Published2.Links.ChordDiagram.unframedEquiv` of the two spaces of diagrams.

## Main statement

* `Published2.Links.ChordDiagram.unframedEquiv_connectSumAt`: the connected sums.
-/

open ChordDiagram
open Canon.FiniteType (Skeleton ChordSpace)

namespace Published2.Links.ChordDiagram

variable {k d : ℕ} {R : Type*} [CommRing R]

/-- On a skeleton of circles the connected sum of the proofs at the component `c` is the official
connected sum along that circle. -/
theorem unframedEquiv_connectSumAt (c : Fin k) {i j : ℕ} (h : i + j = d)
    (x : ChordSpace R (Skeleton.circles k) i) (y : ChordSpace R (Skeleton.circles 1) j) :
    (unframedEquiv k d R (ChordSpace.connectSumAt (.inl c) h x y) : ReducedSpace R k) =
      ReducedSpace.connectedSum c (unframedEquiv 1 j R y) (unframedEquiv k i R x) :=
  Space.ofUnframed_connectSumAt R c h x y

end Published2.Links.ChordDiagram
