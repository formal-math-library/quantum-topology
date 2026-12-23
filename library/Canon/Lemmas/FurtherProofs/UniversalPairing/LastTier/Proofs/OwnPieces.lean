/-
The pieces of a union that belong to its first part alone.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Places
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.SeamGraph

/-!
# The pieces of one part of a union

Let a space be the union of two closed sets `K` and `L'`.  The elements of its fundamental group
which a piece carries may fix exactly one vertex of the tree of `K ∩ L'`.  If this vertex lies over
`K`, then the piece belongs to `K` alone.

## Main definitions

* `UniversalPairing.GroupPieces.IsOwn`: the pieces of the first part alone.
-/

open MulAction
open Canon (Piece)

namespace UniversalPairing

/-- **Pieces of the first part alone**: the elements that they carry fix exactly one vertex of the
tree of the surface, and this vertex is a copy of the first part. -/
def GroupPieces.IsOwn {C O Q : Type} {V : GroupPoints C} (L : GroupPieces V O Q) {X : Type}
    [TopologicalSpace X] (K K' : Set X) (c : X) (z : L.SpacePiece X) : Prop :=
  ∃ p : L.Pt (FundamentalGroup X c), L.spacePiece p = z ∧ ∃ v : Piece c K,
    ∀ u : Piece c K ⊕ Piece c K', (∀ q, L.val q p ∈ stabilizer _ u) ↔ u = .inl v

end UniversalPairing
