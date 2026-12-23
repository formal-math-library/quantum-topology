import Canon.Diagram.MoveInDisc
import Canon.Lemmas.Diagram.PlaneDisc
import Canon.Lemmas.Links3.Proofs.DiscMove.DrawnMoves
import Canon.Lemmas.Links3.Proofs.DiscMove.SlidArcs

/-!
# Reidemeister moves in a round disc

The Reidemeister moves of plane diagrams in a round disc (`IsReidemeisterMoveIn`) are the moves
between drawings over the open disc (`ReidemeisterMove.IsDrawnOver`), for diagrams that differ only
on arcs of the disc that take part in the move.

## Main results

* `Published3.Links.DiscMove.isReidemeisterMoveIn_iff`.
-/

noncomputable section

open Set Real
open scoped Manifold
open Canon (openRoundDisc)
open Canon.LinkHomology (ReidemeisterMove)
open Diagram (PlaneDiagram coordPairL)
open Diagram.PlaneDiagram (AddsKink AddsBigon SlidesTriangle)

namespace Published3.Links.DiscMove

variable {n : ℕ} {ι : Type*} {E E' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
  {A : ι → Fin n × ℝ × ℝ}

/-- Moves in a round disc, described with its interior or with the open disc. -/
theorem isReidemeisterMoveIn_closedBall (hr : 0 < r) :
    E.IsReidemeisterMoveIn E' (Metric.closedBall c r) ↔
      (E.IsTransversalToBoundary (Metric.closedBall c r) ∧
        E'.IsTransversalToBoundary (Metric.closedBall c r)) ∧
      ((∃ i a b s t, AddsKink E E' c r i a b s t ∨ AddsKink E' E c r i a b s t) ∨
        (∃ i j a b a' b' p q,
          AddsBigon E E' c r i j a b a' b' p q ∨ AddsBigon E' E c r i j a b a' b' p q) ∨
        ∃ i j k a b a' b' a'' b'' x y z x' y' z',
          SlidesTriangle E E' c r i j k a b a' b' a'' b'' x y z x' y' z') := by
  have ho : ∀ s t s' t' : ℝ, Diagram.PlaneDiagram.OppositeOrder s t s' t' ↔
      s < t ∧ t' < s' ∨ t < s ∧ s' < t' := fun s t s' t' => by
    rw [Diagram.PlaneDiagram.OppositeOrder, mul_neg_iff, sub_pos, sub_neg, sub_neg, sub_pos,
      or_comm]
  refine and_congr (and_iff_right (Diagram.isClosedDisc_closedBall c hr)) ?_
  simp only [Diagram.PlaneDiagram.AddsKinkIn, Diagram.PlaneDiagram.AddsBigonIn,
    Diagram.PlaneDiagram.SlidesTriangleIn, Diagram.PlaneDiagram.ChangedInRegion,
    Diagram.PlaneDiagram.IsTriangleIn, Diagram.PlaneDiagram.MeetsRegion, ho,
    interior_closedBall c hr.ne']
  exact Iff.rfl

/-- A drawn move on arcs that it moves is a move of plane diagrams. -/
theorem MovesArcs.exists_move (h : MovesArcs E E' c r A) (hr : 0 < r)
    (hmove : HasDrawnMove E E' c r) :
    (∃ i a b s t, AddsKink E E' c r i a b s t) ∨
      (∃ i j a b a' b' p q, AddsBigon E E' c r i j a b a' b' p q) ∨
      ∃ i j k a b a' b' a'' b'' x y z x' y' z',
        SlidesTriangle E E' c r i j k a b a' b' a'' b'' x y z x' y' z' := by
  obtain ⟨L, L', D, D', V, V', m, hL, hL', hm⟩ := hmove
  cases m with
  | one M => exact .inl (exists_addsKink h.changed hr hL hL' h.crosses hm)
  | two M => exact .inr (.inl (exists_addsBigon h.changed hr hL hL' h.crosses hm))
  | three M =>
    obtain ⟨S⟩ := ReidemeisterMove.exists_slide (.inl ⟨M, rfl⟩)
    exact .inr (.inr (exists_slidesTriangle h.changed hr hL hL' h.crosses h.keeps S hm))
  | mirrorThree M =>
    obtain ⟨S⟩ := ReidemeisterMove.exists_slide (.inr ⟨M, rfl⟩)
    exact .inr (.inr (exists_slidesTriangle h.changed hr hL hL' h.crosses h.keeps S hm))

/-- **Reidemeister moves in a round disc.**  Two plane diagrams that the boundary circle crosses
transversally differ by a Reidemeister move in the disc exactly if, in one of the two orders, they
are the projections of two links with drawings that differ by a drawn Reidemeister move over the
open disc, and they differ only on the arcs in the disc, each of which has a crossing after the
move, with no two arcs changing places.  A drawn move says nothing about arcs without crossings,
and does not compare the arcs of its two triangles, so the conditions on the arcs are needed. -/
theorem isReidemeisterMoveIn_iff (hr : 0 < r) :
    E.IsReidemeisterMoveIn E' (Metric.closedBall c r) ↔
      (E.IsTransversalToBoundary (Metric.closedBall c r) ∧
        E'.IsTransversalToBoundary (Metric.closedBall c r)) ∧
      ∃ F F' : PlaneDiagram n, (F = E ∧ F' = E' ∨ F = E' ∧ F' = E) ∧
        (∃ (q : ℕ) (A : Fin q → Fin n × ℝ × ℝ), MovesArcs F F' c r A) ∧
        ∃ (L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (D D' : Canon.LinkDiagram)
          (V : D.Drawing L.toPeriodOne) (V' : D'.Drawing L'.toPeriodOne)
          (m : ReidemeisterMove D D'), F.IsProjectionOf L ∧ F'.IsProjectionOf L' ∧
            m.IsDrawnOver V V' (openRoundDisc (coordPairL c) r) := by
  refine (isReidemeisterMoveIn_closedBall hr).trans (and_congr_right fun _ => ⟨?_, ?_⟩)
  · have arcs : ∀ {F F' : PlaneDiagram n}, (∃ (q : ℕ) (A : Fin q → Fin n × ℝ × ℝ),
        MovesArcs F F' c r A ∧ PassesTwice F A ∧ PassesTwice F' A) →
        ∃ (q : ℕ) (A : Fin q → Fin n × ℝ × ℝ), MovesArcs F F' c r A :=
      fun ⟨q, A, h, _⟩ => ⟨q, A, h⟩
    rintro (⟨i, a, b, s, t, h | h⟩ | ⟨i, j, a, b, a', b', p, q, h | h⟩ |
      ⟨i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h⟩)
    exacts [⟨E, E', .inl ⟨rfl, rfl⟩, arcs (exists_movesArcs_of_addsKink h),
        hasDrawnMove_of_changedInDisc hr h.1 fun _ _ h1 h2 h3 =>
          differByMove_of_addsKink h1 h2 h3 h⟩,
      ⟨E', E, .inr ⟨rfl, rfl⟩, arcs (exists_movesArcs_of_addsKink h),
        hasDrawnMove_of_changedInDisc hr h.1 fun _ _ h1 h2 h3 =>
          differByMove_of_addsKink h1 h2 h3 h⟩,
      ⟨E, E', .inl ⟨rfl, rfl⟩, arcs (exists_movesArcs_of_addsBigon h),
        hasDrawnMove_of_changedInDisc hr h.1 fun _ _ h1 h2 h3 =>
          differByMove_of_addsBigon h1 h2 h3 h⟩,
      ⟨E', E, .inr ⟨rfl, rfl⟩, arcs (exists_movesArcs_of_addsBigon h),
        hasDrawnMove_of_changedInDisc hr h.1 fun _ _ h1 h2 h3 =>
          differByMove_of_addsBigon h1 h2 h3 h⟩,
      ⟨E, E', .inl ⟨rfl, rfl⟩, arcs (exists_movesArcs_of_slidesTriangle h),
        hasDrawnMove_of_changedInDisc hr h.changedInDisc fun _ _ h1 h2 h3 =>
          differByMove_of_slidesTriangle h1 h2 h3 h⟩]
  · rintro ⟨F, F', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨q, A, h⟩, hmove⟩
    · rcases h.exists_move hr hmove with ⟨i, a, b, s, t, h⟩ | ⟨i, j, a, b, a', b', p, q, h⟩ | h
      exacts [.inl ⟨i, a, b, s, t, .inl h⟩, .inr (.inl ⟨i, j, a, b, a', b', p, q, .inl h⟩),
        .inr (.inr h)]
    · rcases h.exists_move hr hmove with ⟨i, a, b, s, t, h⟩ | ⟨i, j, a, b, a', b', p, q, h⟩ |
        ⟨i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h⟩
      exacts [.inl ⟨i, a, b, s, t, .inr h⟩, .inr (.inl ⟨i, j, a, b, a', b', p, q, .inr h⟩),
        .inr (.inr ⟨i, j, k, a, b, a', b', a'', b'', x', y', z', x, y, z, h.reverse⟩)]

end Published3.Links.DiscMove
