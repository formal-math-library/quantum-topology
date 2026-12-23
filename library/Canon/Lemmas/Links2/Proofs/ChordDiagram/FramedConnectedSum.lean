import Canon.Bridge.Proofs.ChordDiagram.Unframed
import Canon.Other.Proofs.Lemmas.FiniteType.ConnectSum.At

/-!
# The product of framed chord diagrams on a circle

In the proofs on finite type invariants two framed chord diagrams on a circle are multiplied by
`Canon.FiniteType.FramedChordSpace.connectSum`: the two circles are cut and joined into one. This is
the official connected sum `ChordDiagram.Space.connectedSum` along the only circle.

## Main statement

* `Published2.Links.ChordDiagram.ofFramed_connectSum`
-/

namespace Published2.Links.ChordDiagram

open Canon.FiniteType (Skeleton FramedChordSpace)
open _root_.ChordDiagram

/-- The connected sum of the proofs, of a framed combination of diagrams with `i` chords and one of
diagrams with `j` chords on a circle, is the official connected sum of the two. -/
theorem ofFramed_connectSum {R : Type*} [CommRing R] {i j : ℕ}
    (a : FramedChordSpace R (Skeleton.circles 1) i)
    (b : FramedChordSpace R (Skeleton.circles 1) j) :
    Space.ofFramed 1 (i + j) R (FramedChordSpace.connectSum a b) =
      Space.connectedSum 0 (Space.ofFramed 1 i R a) (Space.ofFramed 1 j R b) := by
  rw [← FramedChordSpace.connectSumAt_circle, Space.connectedSum_comm]
  exact Space.ofFramed_connectSumAt R 0 rfl a b

end Published2.Links.ChordDiagram
