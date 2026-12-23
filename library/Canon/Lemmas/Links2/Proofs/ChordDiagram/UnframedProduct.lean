/-
The product of unframed chord diagrams of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.ChordDiagram.FramedConnectedSum
import Canon.Lemmas.Links2.Proofs.ChordDiagram.Unframed
import Canon.Other.Proofs.FiniteType.UnframedConnectSum

/-!
# The product of unframed chord diagrams on a circle

In the proofs on finite type invariants two unframed chord diagrams on a circle are multiplied by
`Canon.FiniteType.ChordSpace.connectSum`.  This is the official connected sum
`ChordDiagram.ReducedSpace.connectedSum` along the only circle, under the isomorphism
`Published2.Links.ChordDiagram.unframedEquiv` of the two spaces of diagrams.

## Main statement

* `Published2.Links.ChordDiagram.unframedEquiv_connectSum`
-/

open ChordDiagram
open Canon.FiniteType (Skeleton ChordSpace)

namespace Published2.Links.ChordDiagram

variable {R : Type*} [CommRing R] {i j : ℕ}

/-- **The products of unframed chord diagrams agree**: the product of the proofs, of a combination
of unframed diagrams with `i` chords and one of unframed diagrams with `j` chords on a circle, is
the official connected sum of the two. -/
theorem unframedEquiv_connectSum (a : ChordSpace R (Skeleton.circles 1) i)
    (b : ChordSpace R (Skeleton.circles 1) j) :
    (unframedEquiv 1 (i + j) R (ChordSpace.connectSum a b) : ReducedSpace R 1) =
      ReducedSpace.connectedSum 0 (unframedEquiv 1 i R a) (unframedEquiv 1 j R b) := by
  obtain ⟨a, rfl⟩ := ChordSpace.ofFramed_surjective R a
  obtain ⟨b, rfl⟩ := ChordSpace.ofFramed_surjective R b
  have h : ∀ (n : ℕ) (x : Canon.FiniteType.FramedChordSpace R (Skeleton.circles 1) n),
      (unframedEquiv 1 n R (ChordSpace.ofFramed R x) : ReducedSpace R 1) =
        Space.toReduced R 1 (Space.ofFramed 1 n R x) := fun n x => Space.ofUnframed_ofFramed 1 n R x
  rw [h, h, ← Space.toReduced_connectedSum, ← ofFramed_connectSum]
  exact (congrArg (fun x => (unframedEquiv 1 (i + j) R x : ReducedSpace R 1))
    (ChordSpace.connectSum_ofFramed a b)).trans (h _ _)

end Published2.Links.ChordDiagram
