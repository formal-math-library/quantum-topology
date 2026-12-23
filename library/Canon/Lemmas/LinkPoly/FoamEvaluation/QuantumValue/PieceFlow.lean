/-
Colourings of the resolutions of a drawn diagram as sets of letters on their pieces.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexPieces
import Canon.Lemmas.LinkPoly.FoamEvaluation.QuantumValue.EndPieces

/-!
# Sets of letters on the pieces

A colouring of a resolution is the same as a set of letters on every piece, as many as its
thickness, such that the letters are carried through the ends of the segments and split or merge at
the inner vertices of the ladders.

## Main definitions

* `GlFoam.DrawnDiagram.IsPieceFlow`: these sets of letters.

## Main results

* `GlFoam.DrawnDiagram.isColouring_iff_isPieceFlow`
-/

namespace GlFoam.DrawnDiagram

variable (D : DrawnDiagram) {N : ℕ}

/-- Sets of letters on the pieces of the resolutions that are carried through every point: from each
segment to the next one, and at the inner vertices `4`, `5`, `6` and `7` of each ladder. -/
structure IsPieceFlow (X : D.Piece → Finset (Fin N)) : Prop where
  follow e : X (D.endPiece false (D.succEdge e)) = X (D.endPiece true e)
  node_four c : Disjoint (X (.inr (c, 0))) (X (.inr (c, 4))) ∧
    X (.inr (c, 0)) ∪ X (.inr (c, 4)) = X (.inr (c, 2))
  node_five c : Disjoint (X (.inr (c, 4))) (X (.inr (c, 3))) ∧
    X (.inr (c, 4)) ∪ X (.inr (c, 3)) = X (.inr (c, 1))
  node_six c : Disjoint (X (.inr (c, 5))) (X (.inr (c, 3))) ∧
    X (.inr (c, 5)) ∪ X (.inr (c, 3)) = X (.inr (c, 6))
  node_seven c : Disjoint (X (.inr (c, 7))) (X (.inr (c, 5))) ∧
    X (.inr (c, 7)) ∪ X (.inr (c, 5)) = X (.inr (c, 2))

/-- A disjoint union by indicators. -/
theorem disjoint_union_iff {A B C : Finset (Fin N)} : Disjoint A B ∧ A ∪ B = C ↔
    ∀ i, ((if i ∈ A then (1 : ℤ) else 0) + if i ∈ B then 1 else 0) = if i ∈ C then 1 else 0 := by
  constructor
  · rintro ⟨h, rfl⟩ i
    have : i ∈ A → i ∉ B := fun hi => Finset.disjoint_left.1 h hi
    by_cases h1 : i ∈ A <;> by_cases h2 : i ∈ B <;> simp_all
  · intro h
    refine ⟨Finset.disjoint_left.2 fun i h1 h2 => ?_, Finset.ext fun i => ?_⟩
    · have := h i
      rw [if_pos h1, if_pos h2] at this
      split_ifs at this <;> omega
    · have := h i
      rw [Finset.mem_union]
      split_ifs at this <;> simp_all

variable {D} {r : D.State} {X : D.Piece → Finset (Fin N)}

/-- A point at which a piece starts or ends is the end of a segment or an inner vertex of a
ladder. -/
theorem exists_end_or_inner {p : ℝ × ℝ} {x : D.Piece} (h : D.pieceHead x = p ∨ D.pieceTail x = p) :
    (∃ e, D.head e = p) ∨ ∃ c, ∃ k : Fin 8, 4 ≤ k ∧ D.node c k = p := by
  have ht : ∀ e, D.tail e = p → ∃ e, D.head e = p := fun e he => by
    obtain ⟨f, rfl⟩ := D.succEdge.bijective.2 e
    exact ⟨f, (D.tail_succEdge f).symm.trans he⟩
  rcases x with e | ⟨c, j⟩
  · rcases h with h | h
    · exact .inl ⟨e, h⟩
    · exact .inl (ht e h)
  · obtain ⟨k, hk⟩ : ∃ k, D.node c k = p := by
      rcases h with h | h
      exacts [⟨_, h⟩, ⟨_, h⟩]
    by_cases h4 : 4 ≤ k
    · exact .inr ⟨c, k, h4, hk⟩
    · refine .inl ?_
      fin_cases k
      · exact ht _ hk
      · exact ht _ hk
      · exact ⟨_, hk⟩
      · exact ⟨_, hk⟩
      all_goals exact absurd (by decide) h4

/-- **Colourings of a resolution are sets of letters carried through every point.** -/
theorem isColouring_iff_isPieceFlow (hX : ∀ x, (X x).card = D.pieceThickness r x) :
    (D.resolution r).IsColouring (fun e => X (D.pieceAt r e)) ↔ D.IsPieceFlow X := by
  classical
  have h0 : ∀ e, ¬ D.IsPlain e → X (.inl e) = ∅ := fun e he => by
    rw [← Finset.card_eq_zero, hX, pieceThickness_inl, if_neg he]
  have hG : ∀ i e, ¬ D.IsPlain e → (if i ∈ X (.inl e) then (1 : ℤ) else 0) = 0 := fun i e he => by
    rw [h0 e he, if_neg (Finset.notMem_empty i)]
  have key : (D.resolution r).IsColouring (fun e => X (D.pieceAt r e)) ↔ ∀ p i,
      (∑ x, if p = D.pieceHead x then (if i ∈ X x then (1 : ℤ) else 0) else 0) =
        ∑ x, if p = D.pieceTail x then (if i ∈ X x then (1 : ℤ) else 0) else 0 := by
    rw [isColouring_pieces_iff D hX]
    refine forall_congr' fun p => forall_congr' fun i => ?_
    refine Iff.trans ?_ sub_eq_zero
    rw [← Finset.sum_sub_distrib]
    refine Eq.congr (Finset.sum_congr rfl fun x _ => ?_) rfl
    simp only [mul_sub, mul_ite, mul_one, mul_zero, eq_comm (a := p)]
  have hend : ∀ e i,
      ((∑ x, if D.head e = D.pieceHead x then (if i ∈ X x then (1 : ℤ) else 0) else 0) =
        ∑ x, if D.head e = D.pieceTail x then (if i ∈ X x then (1 : ℤ) else 0) else 0) ↔
      (i ∈ X (D.endPiece false (D.succEdge e)) ↔ i ∈ X (D.endPiece true e)) := fun e i => by
    rw [D.sum_pieceHead_eq (hG i), D.sum_pieceTail_eq (hG i)]
    split_ifs <;> simp_all
  have hinner : ∀ c i (k : Fin 8), 4 ≤ k →
      ((∑ x, if D.node c k = D.pieceHead x then (if i ∈ X x then (1 : ℤ) else 0) else 0) =
        ∑ x, if D.node c k = D.pieceTail x then (if i ∈ X x then (1 : ℤ) else 0) else 0) =
      ((∑ j, if k = ladderTarget j then (if i ∈ X (.inr (c, j)) then (1 : ℤ) else 0) else 0) =
        ∑ j, if k = ladderSource j then (if i ∈ X (.inr (c, j)) then (1 : ℤ) else 0) else 0) :=
    fun c i k hk => by rw [D.sum_pieceHead_inner c hk, D.sum_pieceTail_inner c hk]
  rw [key]
  constructor
  · intro h
    refine ⟨fun e => Finset.ext fun i => (hend e i).1 (h _ i),
      fun c => disjoint_union_iff.2 fun i => ?_, fun c => disjoint_union_iff.2 fun i => ?_,
      fun c => disjoint_union_iff.2 fun i => ?_, fun c => disjoint_union_iff.2 fun i => ?_⟩
    · have := h (D.node c 4) i
      rw [hinner c i 4 (by decide)] at this
      simpa [Fin.sum_univ_eight, ladderTarget, ladderSource] using this
    · have := h (D.node c 5) i
      rw [hinner c i 5 (by decide)] at this
      simpa [Fin.sum_univ_eight, ladderTarget, ladderSource, add_comm] using this.symm
    · have := h (D.node c 6) i
      rw [hinner c i 6 (by decide)] at this
      simpa [Fin.sum_univ_eight, ladderTarget, ladderSource, add_comm] using this
    · have := h (D.node c 7) i
      rw [hinner c i 7 (by decide)] at this
      simpa [Fin.sum_univ_eight, ladderTarget, ladderSource, add_comm] using this.symm
  · intro h p i
    by_cases hp : ∃ x, D.pieceHead x = p ∨ D.pieceTail x = p
    · obtain ⟨x, hx⟩ := hp
      rcases exists_end_or_inner hx with ⟨e, rfl⟩ | ⟨c, k, hk, rfl⟩
      · rw [hend, h.follow]
      · rw [hinner c i k hk]
        have h4 := disjoint_union_iff.1 (h.node_four c) i
        have h5 := disjoint_union_iff.1 (h.node_five c) i
        have h6 := disjoint_union_iff.1 (h.node_six c) i
        have h7 := disjoint_union_iff.1 (h.node_seven c) i
        have hk4 : ∀ k : Fin 8, 4 ≤ k → k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by decide
        rcases hk4 k hk with rfl | rfl | rfl | rfl
        · simpa [Fin.sum_univ_eight, ladderTarget, ladderSource] using h4
        · simpa [Fin.sum_univ_eight, ladderTarget, ladderSource, add_comm] using h5.symm
        · simpa [Fin.sum_univ_eight, ladderTarget, ladderSource, add_comm] using h6
        · simpa [Fin.sum_univ_eight, ladderTarget, ladderSource, add_comm] using h7.symm
    · simp only [not_exists, not_or] at hp
      rw [Finset.sum_eq_zero fun x _ => if_neg fun h => (hp x).1 h.symm,
        Finset.sum_eq_zero fun x _ => if_neg fun h => (hp x).2 h.symm]

end GlFoam.DrawnDiagram
