import Canon.Diagram.MoveBound.Proofs.Reduction
import Canon.Published2.MoveSequence

/-!
# Sequences of Reidemeister moves

## Main result

* `Published2.Links.MoveSequence.joinedWithin_iff`: diagrams that at most `m` Reidemeister moves
  join.
-/

namespace Published2.Links.MoveSequence

/-- For all link diagrams and all `m`, diagrams are joined by at most `m` Reidemeister moves in the
sense of the proofs exactly when they officially are. -/
theorem joinedWithin_iff {n m : ℕ} {D D' : Diagram.PlaneDiagram n} :
    LowDimensionalTopology.JoinedWithin m D D' ↔ Published2.MoveSequence.JoinedWithin m D D' :=
  ⟨fun ⟨l, hl, E, h0, hE, h1⟩ => ⟨⟨l, E, hE⟩, hl, h0, h1⟩,
    fun ⟨⟨l, E, hE⟩, hl, h0, h1⟩ => ⟨l, hl, E, h0, hE, h1⟩⟩

end Published2.Links.MoveSequence
