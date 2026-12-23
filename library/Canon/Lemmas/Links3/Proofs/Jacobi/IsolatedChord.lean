import Canon.Lemmas.Jacobi.Forest.SelfChords
import Canon.Published3.Jacobi.IsolatedChord

/-!
# The isolated chord on a strand

The proofs have the isolated chord on a strand for any set of strands. For the `n` numbered strands
of a string link it is the official element of the centre of the algebra of diagrams.
-/

namespace Published3.Links.IsolatedChord

open Jacobi

/-- **The isolated chord** on a strand of a string link is the official one. -/
theorem chordCenter_eq (k : Type*) [CommRing k] (n : ℕ) (i : Fin n) :
    TangleSpace.chordCenter k i = isolatedChord k n i :=
  rfl

end Published3.Links.IsolatedChord
