import Canon.Lemmas.Links2.Proofs.BridgeMove.Lift
import Canon.Lemmas.Links2.Proofs.BridgeMove.Official

/-!
# Moves of marked diagrams

The proofs on bordered knot algebras read a marked sliced diagram as the word of its pieces and
compare diagrams whose words are joined by the moves `BorderedKnot.WordMove`.  Officially marked
diagrams are joined by the moves `Published2.BridgeMove.IsMarkedMove` of their rows.  A move of
words between two diagrams is an official move, and each official move is a chain of moves of words,
so both generate the same equivalence relation.

## Main results

* `Published2.Links.BridgeMove.eqvGen_wordMove`: the equivalence relations agree.
* `Published2.Links.BridgeMove.markedEquiv_iff`: the same for chains of words.
-/

open BorderedKnot Diagram
open Published2.BridgeMove

namespace Published2.Links.BridgeMove

variable {v w : List Piece} {D D' : MarkedSlicedDiagram}

/-- A diagram is determined by its pieces. -/
theorem eq_of_pieces_eq (h : D.pieces = D'.pieces) : D = D' := by
  obtain ⟨h1, h2, -⟩ := diagram_eq D
  obtain ⟨h1', h2', -⟩ := diagram_eq D'
  rw [h, ← h1'] at h1
  rw [h, ← h2'] at h2
  obtain ⟨W, O, _, _, _⟩ := D
  obtain ⟨W', O', _, _, _⟩ := D'
  obtain rfl : W = W' := h1
  obtain rfl : O = O' := h2
  rfl

/-- Moves keep the words with directions at their maxima only. -/
theorem isPlain_iff (h : WordMove v w) : IsPlain v ↔ IsPlain w := by
  have hc : ∀ p c, (Piece.crossing p c).2.2 = false := fun _ _ => rfl
  have key : ∀ {x y}, PieceMove x y → (IsPlain x ↔ IsPlain y) := fun {x y} h => by
    cases h <;> simp [IsPlain, hc, and_comm]
  cases h with
  | inside h before after =>
    have := key h
    simp only [IsPlain, List.forall_mem_append] at this ⊢
    rw [this]
  | closing p =>
    simp only [IsPlain, List.forall_mem_append]
    simp [hc]

/-- A chain of moves between the words of two diagrams passes through words of diagrams. -/
theorem eqvGen_of_markedEquiv (h : MarkedEquiv D.pieces D'.pieces) :
    Relation.EqvGen (fun E E' : MarkedSlicedDiagram => WordMove E.pieces E'.pieces) D D' := by
  suffices ∀ {v w}, MarkedEquiv v w →
      ((IsMarkedWord v ∧ IsCircleFree id v ∧ IsPlain v) ↔
        IsMarkedWord w ∧ IsCircleFree id w ∧ IsPlain w) ∧
      ∀ D D' : MarkedSlicedDiagram, D.pieces = v → D'.pieces = w →
        Relation.EqvGen (fun E E' : MarkedSlicedDiagram => WordMove E.pieces E'.pieces) D D' from
    (this h).2 D D' rfl rfl
  intro v w h
  induction h with
  | rel v w h =>
    obtain ⟨hv, hw, hm⟩ := h
    refine ⟨and_congr (iff_of_true hv hw) (and_congr (hm.isCircleFree_iff hv hw id)
      (isPlain_iff hm)), ?_⟩
    rintro D D' rfl rfl
    exact .rel _ _ hm
  | refl v =>
    refine ⟨Iff.rfl, fun D D' h h' => ?_⟩
    obtain rfl := eq_of_pieces_eq (h.trans h'.symm)
    exact .refl _
  | symm v w _ ih => exact ⟨ih.1.symm, fun D D' h h' => .symm _ _ (ih.2 D' D h' h)⟩
  | trans u v w _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun D D' h h' => ?_⟩
    obtain ⟨-, -, -, hp⟩ := diagram_eq D
    obtain ⟨h1, h2, h3⟩ := ih.1.1 ⟨h ▸ D.isMarkedWord_pieces, h ▸ D.isCircleFree_pieces,
      h ▸ fun x hx => hp x (List.mem_append_left _ hx)⟩
    obtain ⟨E, hE⟩ := exists_diagram h1 h2 h3
    exact .trans _ _ _ (ih.2 D E h hE) (ih'.2 E D' hE h')

/-- **Chains of moves.**  The words of two marked diagrams are joined by moves of marked words if
and only if the diagrams are joined by official moves. -/
theorem markedEquiv_iff :
    MarkedEquiv D.pieces D'.pieces ↔ Relation.EqvGen IsMarkedMove D D' := by
  refine ⟨fun h => (eqvGen_of_markedEquiv h).mono fun _ _ => isMarkedMove_of_wordMove,
    fun h => ?_⟩
  induction h with
  | rel D D' h => exact markedEquiv_of_isMarkedMove h
  | refl D => exact .refl _
  | symm D D' _ ih => exact .symm _ _ ih
  | trans D D' D'' _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- **Moves of marked diagrams.**  On marked diagrams the moves `BorderedKnot.WordMove` of their
words and the official moves `Published2.BridgeMove.IsMarkedMove` generate the same equivalence
relation.  Each single move of words is an official move; an official move can need several moves of
words. -/
theorem eqvGen_wordMove :
    Relation.EqvGen (fun D D' : MarkedSlicedDiagram => WordMove D.pieces D'.pieces) =
      Relation.EqvGen IsMarkedMove := by
  funext D D'
  exact propext ⟨fun h => h.mono fun _ _ => isMarkedMove_of_wordMove,
    fun h => eqvGen_of_markedEquiv (markedEquiv_iff.2 h)⟩

end Published2.Links.BridgeMove
