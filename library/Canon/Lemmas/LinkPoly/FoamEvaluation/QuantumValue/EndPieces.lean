/-
The pairs of pieces of a resolution that meet at a point.
-/
import Canon.LinkPoly.FoamEvaluation.Resolution
import Canon.Lemmas.LinkPoly.FoamEvaluation.QuantumValue.StrandColouring

/-!
# Pieces of a resolution that meet

In a resolution of a drawn diagram the piece at the end of a segment is the segment itself, if it is
in no crossing, and an end of the ladder of its crossing otherwise.  So two pieces meet either at an
end of two segments that follow each other or inside one ladder.

## Main definitions

* `GlFoam.DrawnDiagram.endPiece`: the first and the last piece of a segment.

## Main results

* `GlFoam.DrawnDiagram.sum_head_tail`, `GlFoam.DrawnDiagram.sum_head_head`,
  `GlFoam.DrawnDiagram.sum_tail_tail`: sums over the pairs of pieces that meet.
-/

namespace GlFoam.DrawnDiagram

variable (D : DrawnDiagram)

open Classical in
/-- The first piece of a segment in a resolution, for `b = false`, and the last one, for
`b = true`. -/
noncomputable def endPiece (b : Bool) (e : Fin D.numEdges) : D.Piece :=
  if h : ∃ x, Sum.elim D.leftStrand D.rightStrand x = e then
    Sum.elim (fun c => .inr (c, if b then 6 else 0)) (fun c => .inr (c, if b then 7 else 1))
      h.choose
  else .inl e

theorem endPiece_leftStrand (b : Bool) (c : Fin D.numCrossings) :
    D.endPiece b (D.leftStrand c) = .inr (c, if b then 6 else 0) := by
  have h : ∃ x, Sum.elim D.leftStrand D.rightStrand x = D.leftStrand c := ⟨.inl c, rfl⟩
  rw [endPiece, dif_pos h, D.strands_injective (h.choose_spec.trans rfl : _ = Sum.elim D.leftStrand
    D.rightStrand (.inl c)), Sum.elim_inl]

theorem endPiece_rightStrand (b : Bool) (c : Fin D.numCrossings) :
    D.endPiece b (D.rightStrand c) = .inr (c, if b then 7 else 1) := by
  have h : ∃ x, Sum.elim D.leftStrand D.rightStrand x = D.rightStrand c := ⟨.inr c, rfl⟩
  rw [endPiece, dif_pos h, D.strands_injective (h.choose_spec.trans rfl : _ = Sum.elim D.leftStrand
    D.rightStrand (.inr c)), Sum.elim_inr]

variable {D}

theorem IsPlain.endPiece {e : Fin D.numEdges} (h : D.IsPlain e) (b : Bool) :
    D.endPiece b e = .inl e :=
  dif_neg fun ⟨x, hx⟩ => (D.isPlain_iff e).1 h x hx

/-- A segment is plain or a strand of a crossing. -/
theorem isPlain_or (e : Fin D.numEdges) :
    D.IsPlain e ∨ ∃ c, e = D.leftStrand c ∨ e = D.rightStrand c := by
  by_cases h : D.IsPlain e
  · exact .inl h
  · rw [D.isPlain_iff] at h
    push Not at h
    obtain ⟨c | c, hc⟩ := h
    · exact .inr ⟨c, .inl hc.symm⟩
    · exact .inr ⟨c, .inr hc.symm⟩

variable (D)

theorem pieceTail_endPiece (e : Fin D.numEdges) : D.pieceTail (D.endPiece false e) = D.tail e := by
  rcases D.isPlain_or e with h | ⟨c, rfl | rfl⟩
  · rw [h.endPiece]; rfl
  · rw [endPiece_leftStrand]; rfl
  · rw [endPiece_rightStrand]; rfl

theorem pieceHead_endPiece (e : Fin D.numEdges) : D.pieceHead (D.endPiece true e) = D.head e := by
  rcases D.isPlain_or e with h | ⟨c, rfl | rfl⟩
  · rw [h.endPiece]; rfl
  · rw [endPiece_leftStrand]; rfl
  · rw [endPiece_rightStrand]; rfl

/-- A sum over the segments, by plain segments and crossings. -/
theorem sum_plain_add_strands {M : Type*} [AddCommMonoid M] (F : Fin D.numEdges → M) :
    open Classical in
    ∑ e, F e = (∑ e, if D.IsPlain e then F e else 0) +
      ∑ c, (F (D.leftStrand c) + F (D.rightStrand c)) := by
  classical
  have h : ∑ e ∈ Finset.univ.filter (fun e => ¬ D.IsPlain e), F e =
      ∑ x : Fin D.numCrossings ⊕ Fin D.numCrossings, F (Sum.elim D.leftStrand D.rightStrand x) := by
    rw [← Finset.sum_image fun a _ b _ h => D.strands_injective h]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext e
    simp only [D.isPlain_iff e, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      not_forall, ne_eq, not_not]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ D.IsPlain F, Finset.sum_filter, h,
    Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  simp

/-- The segment that starts at the end of `e` is the one that follows it. -/
theorem eq_succEdge {e f : Fin D.numEdges} (h : D.tail f = D.head e) : f = D.succEdge e :=
  (D.existsUnique_next e).unique h (D.tail_succEdge e)

variable {M : Type*} [AddCommMonoid M]

open Classical in
/-- At the end of a segment the first piece of the next one starts. -/
theorem sum_pieceTail_eq {G : D.Piece → M} (hG : ∀ e, ¬ D.IsPlain e → G (.inl e) = 0)
    (e : Fin D.numEdges) :
    (∑ y, if D.head e = D.pieceTail y then G y else 0) = G (D.endPiece false (D.succEdge e)) := by
  rw [Finset.sum_eq_single (D.endPiece false (D.succEdge e)), if_pos]
  · rw [pieceTail_endPiece, tail_succEdge]
  · intro y _ hy
    refine ite_eq_right_iff.2 fun h => ?_
    rcases y with f | ⟨c, j⟩
    · by_cases hf : D.IsPlain f
      · exact absurd (by rw [← D.eq_succEdge h.symm, hf.endPiece]) hy
      · exact hG f hf
    · have hj : ladderSource j < 4 := by
        by_contra h4
        exact (D.inner_ne_end c (not_lt.1 h4) e).2 h.symm
      fin_cases j
      · rw [← D.eq_succEdge (f := D.leftStrand c) h.symm, endPiece_leftStrand] at hy
        exact absurd rfl hy
      · rw [← D.eq_succEdge (f := D.rightStrand c) h.symm, endPiece_rightStrand] at hy
        exact absurd rfl hy
      all_goals exact absurd hj (by decide)
  · simp

open Classical in
/-- At the end of a segment its last piece ends. -/
theorem sum_pieceHead_eq {G : D.Piece → M} (hG : ∀ e, ¬ D.IsPlain e → G (.inl e) = 0)
    (e : Fin D.numEdges) :
    (∑ y, if D.head e = D.pieceHead y then G y else 0) = G (D.endPiece true e) := by
  rw [Finset.sum_eq_single (D.endPiece true e), if_pos (D.pieceHead_endPiece e).symm]
  · intro y _ hy
    refine ite_eq_right_iff.2 fun h => ?_
    rcases y with f | ⟨c, j⟩
    · by_cases hf : D.IsPlain f
      · exact absurd (by rw [D.head_injective h, hf.endPiece]) hy
      · exact hG f hf
    · have hj : ladderTarget j < 4 := by
        by_contra h4
        exact (D.inner_ne_end c (not_lt.1 h4) e).2 h.symm
      fin_cases j
      rotate_left 6
      · obtain rfl := D.head_injective (a₂ := D.leftStrand c) h
        exact absurd (D.endPiece_leftStrand true c).symm hy
      · obtain rfl := D.head_injective (a₂ := D.rightStrand c) h
        exact absurd (D.endPiece_rightStrand true c).symm hy
      all_goals exact absurd hj (by decide)
  · simp

open Classical in
/-- The pieces that start inside a ladder. -/
theorem sum_pieceTail_inner (c : Fin D.numCrossings) {k : Fin 8} (hk : 4 ≤ k) (G : D.Piece → M) :
    (∑ y, if D.node c k = D.pieceTail y then G y else 0) =
      ∑ j, if k = ladderSource j then G (.inr (c, j)) else 0 := by
  rw [Fintype.sum_sum_type, Finset.sum_eq_zero, zero_add, Fintype.sum_prod_type,
    Finset.sum_eq_single c]
  · exact Finset.sum_congr rfl fun j _ => if_congr (D.node_injective c).eq_iff rfl rfl
  · exact fun c' _ hc => Finset.sum_eq_zero fun j _ => if_neg fun h => hc (D.inner_inj hk h).1.symm
  · simp
  · exact fun e _ => if_neg (D.inner_ne_end c hk e).1

open Classical in
/-- The pieces that end inside a ladder. -/
theorem sum_pieceHead_inner (c : Fin D.numCrossings) {k : Fin 8} (hk : 4 ≤ k) (G : D.Piece → M) :
    (∑ y, if D.node c k = D.pieceHead y then G y else 0) =
      ∑ j, if k = ladderTarget j then G (.inr (c, j)) else 0 := by
  rw [Fintype.sum_sum_type, Finset.sum_eq_zero, zero_add, Fintype.sum_prod_type,
    Finset.sum_eq_single c]
  · exact Finset.sum_congr rfl fun j _ => if_congr (D.node_injective c).eq_iff rfl rfl
  · exact fun c' _ hc => Finset.sum_eq_zero fun j _ => if_neg fun h => hc (D.inner_inj hk h).1.symm
  · simp
  · exact fun e _ => if_neg (D.inner_ne_end c hk e).2

variable {F : D.Piece → D.Piece → M}

open Classical in
/-- **Pieces that follow each other** meet at the end of a segment or inside a ladder. -/
theorem sum_head_tail (hF : ∀ e, ¬ D.IsPlain e → ∀ x, F (.inl e) x = 0 ∧ F x (.inl e) = 0) :
    (∑ x, ∑ y, if D.pieceHead x = D.pieceTail y then F x y else 0) =
      (∑ e, F (D.endPiece true e) (D.endPiece false (D.succEdge e))) +
        ∑ c, ∑ i, ∑ j, if ladderTarget i = ladderSource j then F (.inr (c, i)) (.inr (c, j))
          else 0 := by
  have h1 : ∀ e, (∑ y, if D.pieceHead (D.endPiece true e) = D.pieceTail y then
        F (D.endPiece true e) y else 0) =
      F (D.endPiece true e) (D.endPiece false (D.succEdge e)) := by
    intro e
    rw [pieceHead_endPiece]
    exact D.sum_pieceTail_eq (fun f hf => (hF f hf _).2) e
  have h2 : ∀ c, ∀ i : Fin 8, i < 6 →
      (∑ y, if D.pieceHead (.inr (c, i)) = D.pieceTail y then F (.inr (c, i)) y else 0) =
        ∑ j, if ladderTarget i = ladderSource j then F (.inr (c, i)) (.inr (c, j)) else 0 :=
    fun c i hi => D.sum_pieceTail_inner c (by revert i; decide) (F (.inr (c, i)))
  rw [D.sum_plain_add_strands, Fintype.sum_sum_type, Fintype.sum_prod_type, add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs with he
    · rw [← h1, he.endPiece]
    · exact Finset.sum_eq_zero fun y _ => by rw [(hF e he y).1, ite_self]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [← h1, ← h1, endPiece_leftStrand, endPiece_rightStrand, Fin.sum_univ_eight,
      Fin.sum_univ_eight, h2 c 0 (by decide), h2 c 1 (by decide), h2 c 2 (by decide),
      h2 c 3 (by decide), h2 c 4 (by decide), h2 c 5 (by decide)]
    have h6 : ∀ i : Fin 8, 6 ≤ i → ∀ j, ladderTarget i ≠ ladderSource j := by decide
    rw [Finset.sum_eq_zero fun j _ => if_neg (h6 6 (by decide) j),
      Finset.sum_eq_zero fun j _ => if_neg (h6 7 (by decide) j)]
    simp only [if_true, add_zero]
    abel

open Classical in
/-- **Pieces that end at one point** do so inside a ladder. -/
theorem sum_head_head (hF : ∀ e, ¬ D.IsPlain e → ∀ x, F (.inl e) x = 0 ∧ F x (.inl e) = 0) :
    (∑ x, ∑ y, if x ≠ y ∧ D.pieceHead x = D.pieceHead y then F x y else 0) =
      ∑ c, ∑ i, ∑ j, if i ≠ j ∧ ladderTarget i = ladderTarget j then F (.inr (c, i)) (.inr (c, j))
        else 0 := by
  have h1 : ∀ e, (∑ y, if D.endPiece true e ≠ y ∧ D.pieceHead (D.endPiece true e) = D.pieceHead y
      then F (D.endPiece true e) y else 0) = 0 := by
    intro e
    have h := D.sum_pieceHead_eq (G := fun y => if D.endPiece true e ≠ y then
      F (D.endPiece true e) y else 0) (fun f hf => by rw [(hF f hf _).2, ite_self]) e
    simp only [← ite_and, ne_eq, not_true_eq_false, if_false] at h
    rw [pieceHead_endPiece]
    exact (Finset.sum_congr rfl fun y _ => if_congr and_comm rfl rfl).trans h
  rw [Fintype.sum_sum_type, Finset.sum_eq_zero, zero_add, Fintype.sum_prod_type]
  · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i < 6
    · refine Eq.trans ?_ ((D.sum_pieceHead_inner c (k := ladderTarget i) (by revert i; decide)
        fun y => if (.inr (c, i) : D.Piece) ≠ y then F (.inr (c, i)) y else 0).trans ?_)
      · refine Finset.sum_congr rfl fun y _ => ?_
        rw [← ite_and]
        exact if_congr and_comm rfl rfl
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [← ite_and]
        exact if_congr (by rw [and_comm]; simp) rfl rfl
    · have h0 : ∀ i : Fin 8, ¬ i < 6 → ∀ j, ¬ (i ≠ j ∧ ladderTarget i = ladderTarget j) := by decide
      rw [Finset.sum_eq_zero fun j _ => if_neg (h0 i hi j)]
      rcases (by revert i; decide : i = 6 ∨ i = 7) with rfl | rfl
      · simpa [endPiece_leftStrand] using h1 (D.leftStrand c)
      · simpa [endPiece_rightStrand] using h1 (D.rightStrand c)
  · intro e _
    by_cases he : D.IsPlain e
    · simpa [he.endPiece] using h1 e
    · exact Finset.sum_eq_zero fun y _ => by rw [(hF e he y).1, ite_self]

open Classical in
/-- **Pieces that start at one point** do so inside a ladder. -/
theorem sum_tail_tail (hF : ∀ e, ¬ D.IsPlain e → ∀ x, F (.inl e) x = 0 ∧ F x (.inl e) = 0) :
    (∑ x, ∑ y, if x ≠ y ∧ D.pieceTail x = D.pieceTail y then F x y else 0) =
      ∑ c, ∑ i, ∑ j, if i ≠ j ∧ ladderSource i = ladderSource j then F (.inr (c, i)) (.inr (c, j))
        else 0 := by
  have h1 : ∀ e, (∑ y, if D.endPiece false e ≠ y ∧ D.pieceTail (D.endPiece false e) = D.pieceTail y
      then F (D.endPiece false e) y else 0) = 0 := by
    intro e
    obtain ⟨e, rfl⟩ := D.succEdge.bijective.2 e
    have h := D.sum_pieceTail_eq (G := fun y => if D.endPiece false (D.succEdge e) ≠ y then
      F (D.endPiece false (D.succEdge e)) y else 0) (fun f hf => by rw [(hF f hf _).2, ite_self]) e
    simp only [← ite_and, ne_eq, not_true_eq_false, if_false] at h
    rw [pieceTail_endPiece, tail_succEdge]
    exact (Finset.sum_congr rfl fun y _ => if_congr and_comm rfl rfl).trans h
  rw [Fintype.sum_sum_type, Finset.sum_eq_zero, zero_add, Fintype.sum_prod_type]
  · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : 2 ≤ i
    · refine Eq.trans ?_ ((D.sum_pieceTail_inner c (k := ladderSource i) (by revert i; decide)
        fun y => if (.inr (c, i) : D.Piece) ≠ y then F (.inr (c, i)) y else 0).trans ?_)
      · refine Finset.sum_congr rfl fun y _ => ?_
        rw [← ite_and]
        exact if_congr and_comm rfl rfl
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [← ite_and]
        exact if_congr (by rw [and_comm]; simp) rfl rfl
    · have h0 : ∀ i : Fin 8, ¬ 2 ≤ i → ∀ j, ¬ (i ≠ j ∧ ladderSource i = ladderSource j) := by decide
      rw [Finset.sum_eq_zero fun j _ => if_neg (h0 i hi j)]
      rcases (by revert i; decide : i = 0 ∨ i = 1) with rfl | rfl
      · simpa [endPiece_leftStrand] using h1 (D.leftStrand c)
      · simpa [endPiece_rightStrand] using h1 (D.rightStrand c)
  · intro e _
    by_cases he : D.IsPlain e
    · simpa [he.endPiece] using h1 e
    · exact Finset.sum_eq_zero fun y _ => by rw [(hF e he y).1, ite_self]

end GlFoam.DrawnDiagram
