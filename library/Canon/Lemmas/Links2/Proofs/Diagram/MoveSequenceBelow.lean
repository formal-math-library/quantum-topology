/-
Bounded sequences of Reidemeister moves, in the proofs and officially.
-/
import Canon.Diagram.MoveBound.Proofs.Simplifies
import Canon.Published2.MoveSequence

/-!
# Bounded sequences of Reidemeister moves

`LowDimensionalTopology.SimplifiesWithin m B` says that at most `m` Reidemeister moves turn one knot diagram
into another, through diagrams with at most `B` crossings.  For knot diagrams it is the official
`Published2.MoveSequence.JoinedBelow`, which is about link diagrams and lists its arguments in
another order.

## Main result

* `Published2.Links.MoveSequence.simplifiesWithin_iff`: the two agree.
-/

namespace Published2.Links.MoveSequence

open Published2.MoveSequence

/-- **Bounded sequences of moves agree** for all pairs of knot diagrams and all bounds `m` and `B`
for the numbers of moves and crossings. -/
theorem simplifiesWithin_iff {m B : ℕ} {D D' : Diagram.PlaneDiagram 1} :
    LowDimensionalTopology.SimplifiesWithin m B D D' ↔ JoinedBelow B m D D' := by
  constructor
  · rintro ⟨m', hm', E, h₀, hs, hB, hl⟩
    refine ⟨⟨m', E, hs⟩, hm', h₀, hl, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hB i
  · rintro ⟨s, hs, h₀, hl, hB⟩
    exact ⟨s.length, hs, s, h₀, s.step, fun i => hB _ ⟨i, rfl⟩, hl⟩

end Published2.Links.MoveSequence
