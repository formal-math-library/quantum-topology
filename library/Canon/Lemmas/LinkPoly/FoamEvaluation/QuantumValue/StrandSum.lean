/-
The invariant of a drawn diagram as a sum over colourings of its strands.
-/
import Canon.LinkPoly.FoamEvaluation.ColouredInvariant
import Canon.Lemmas.LinkPoly.FoamEvaluation.QuantumValue.PieceDegree

/-!
# The coloured invariant as a state sum on the diagram

The invariant of Murakami, Ohtsuki and Yamada is a sum over the resolutions of a diagram and their
colourings.  Gathered by the letters on the strands it is a state sum on the diagram: every turn
through the angle `0` and every crossing has a weight, that of a crossing being its ladder sum.

## Main definitions

* `GlFoam.DrawnDiagram.ladderPieces`: the letters on the pieces for given letters on the strands and
  the lower rungs.

## Main results

* `GlFoam.DrawnDiagram.eval₂_colouredMOYInvariant`
-/

namespace GlFoam.DrawnDiagram

variable (D : DrawnDiagram) {N : ℕ}

open Classical in
/-- The letters on the pieces of a resolution for the letters `χ` on the halves of the segments and
`S` on the lower rungs. -/
noncomputable def ladderPieces (χ : Fin D.numEdges × Bool → Finset (Fin N))
    (S : Fin D.numCrossings → Finset (Fin N)) : D.Piece → Finset (Fin N) :=
  Sum.elim (fun e => if D.IsPlain e then χ (e, false) else ∅) fun x =>
    ![χ (D.leftStrand x.1, false), χ (D.rightStrand x.1, false),
      χ (D.leftStrand x.1, false) ∪ S x.1, χ (D.rightStrand x.1, false) \ S x.1, S x.1,
      (χ (D.leftStrand x.1, false) ∪ S x.1) \ χ (D.rightStrand x.1, true),
      χ (D.leftStrand x.1, true), χ (D.rightStrand x.1, true)] x.2

/-- The sets that the lower rung at a crossing can carry. -/
def IsRung (A B C E S : Finset (Fin N)) : Prop :=
  S ⊆ B \ A ∧ C ⊆ A ∪ S ∧ Disjoint ((A ∪ S) \ C) (B \ S) ∧ ((A ∪ S) \ C) ∪ (B \ S) = E

variable {D} {χ : Fin D.numEdges × Bool → Finset (Fin N)} {S : Fin D.numCrossings → Finset (Fin N)}

theorem ladderPieces_endPiece (hχ : D.IsStrandColouring χ) (b : Bool) (e : Fin D.numEdges) :
    D.ladderPieces χ S (D.endPiece b e) = χ (e, b) := by
  rcases D.isPlain_or e with he | ⟨c, rfl | rfl⟩
  · rw [he.endPiece, ladderPieces, Sum.elim_inl, if_pos he]
    cases b
    · rfl
    · exact (hχ.plain e he).symm
  · rw [endPiece_leftStrand]
    cases b <;> rfl
  · rw [endPiece_rightStrand]
    cases b <;> rfl

/-- The letters on the strands and on the rungs are carried through every point. -/
theorem isPieceFlow_ladderPieces (hχ : D.IsStrandColouring χ)
    (hS : ∀ c, IsRung (χ (D.leftStrand c, false)) (χ (D.rightStrand c, false))
      (χ (D.rightStrand c, true)) (χ (D.leftStrand c, true)) (S c)) :
    D.IsPieceFlow (D.ladderPieces χ S) where
  follow e := by rw [ladderPieces_endPiece hχ, ladderPieces_endPiece hχ, hχ.follow]
  node_four c := ⟨(Finset.disjoint_sdiff).mono_right (hS c).1, rfl⟩
  node_five c := ⟨Finset.disjoint_sdiff, Finset.union_sdiff_of_subset
    ((hS c).1.trans Finset.sdiff_subset)⟩
  node_six c := (hS c).2.2
  node_seven c := ⟨Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (hS c).2.1⟩

variable {r : D.State} {X : D.Piece → Finset (Fin N)}

/-- The first and the last piece of a segment have its colour. -/
theorem pieceThickness_endPiece (r : D.State) (b : Bool) (e : Fin D.numEdges) :
    D.pieceThickness r (D.endPiece b e) = D.colour e := by
  rcases D.isPlain_or e with he | ⟨c, rfl | rfl⟩
  · rw [he.endPiece, pieceThickness_inl, if_pos he]
  · rw [endPiece_leftStrand]
    cases b <;> rfl
  · rw [endPiece_rightStrand]
    cases b <;> rfl

/-- Letters on the pieces of a resolution colour the strands. -/
theorem IsPieceFlow.isStrandColouring (h : D.IsPieceFlow X)
    (hX : ∀ x, (X x).card = D.pieceThickness r x) :
    D.IsStrandColouring fun x => X (D.endPiece x.2 x.1) where
  card x := (hX _).trans (pieceThickness_endPiece r _ _)
  plain e he := by rw [he.endPiece, he.endPiece]
  follow e := h.follow e

/-- Letters on the pieces of a resolution are allowed on the lower rungs. -/
theorem IsPieceFlow.isRung (h : D.IsPieceFlow X) (c : Fin D.numCrossings) :
    IsRung (X (.inr (c, 0))) (X (.inr (c, 1))) (X (.inr (c, 7))) (X (.inr (c, 6)))
      (X (.inr (c, 4))) := by
  have h5 : (X (.inr (c, 0)) ∪ X (.inr (c, 4))) \ X (.inr (c, 7)) = X (.inr (c, 5)) := by
    rw [(h.node_four c).2, ← (h.node_seven c).2, Finset.union_sdiff_cancel_left (h.node_seven c).1]
  have h3 : X (.inr (c, 1)) \ X (.inr (c, 4)) = X (.inr (c, 3)) := by
    rw [← (h.node_five c).2, Finset.union_sdiff_cancel_left (h.node_five c).1]
  refine ⟨Finset.subset_sdiff.2 ⟨?_, (h.node_four c).1.symm⟩, ?_, ?_⟩
  · rw [← (h.node_five c).2]
    exact Finset.subset_union_left
  · rw [(h.node_four c).2, ← (h.node_seven c).2]
    exact Finset.subset_union_left
  · rw [h5, h3]
    exact h.node_six c

/-- Letters on the pieces are those of the strands and the lower rungs. -/
theorem IsPieceFlow.ladderPieces_eq (h : D.IsPieceFlow X)
    (hX : ∀ x, (X x).card = D.pieceThickness r x) :
    D.ladderPieces (fun x => X (D.endPiece x.2 x.1)) (fun c => X (.inr (c, 4))) = X := by
  funext x
  rcases x with e | ⟨c, i⟩
  · by_cases he : D.IsPlain e
    · simp only [ladderPieces, Sum.elim_inl, if_pos he, he.endPiece]
    · simp only [ladderPieces, Sum.elim_inl, if_neg he]
      rw [eq_comm, ← Finset.card_eq_zero, hX, pieceThickness_inl, if_neg he]
  · simp only [ladderPieces, Sum.elim_inr, endPiece_leftStrand, endPiece_rightStrand]
    fin_cases i
    · rfl
    · rfl
    · exact (h.node_four c).2
    · show X (.inr (c, 1)) \ X (.inr (c, 4)) = X (.inr (c, 3))
      rw [← (h.node_five c).2, Finset.union_sdiff_cancel_left (h.node_five c).1]
    · rfl
    · show (X (.inr (c, 0)) ∪ X (.inr (c, 4))) \ X (.inr (c, 7)) = X (.inr (c, 5))
      rw [(h.node_four c).2, ← (h.node_seven c).2,
        Finset.union_sdiff_cancel_left (h.node_seven c).1]
    · rfl
    · rfl

/-- The number of letters on a lower rung. -/
theorem IsRung.card {A B C E S : Finset (Fin N)} (h : IsRung A B C E S) (hC : C.card = B.card) :
    (A ∪ S).card = A.card + S.card ∧ (B \ S).card = B.card - S.card ∧
      ((A ∪ S) \ C).card = A.card + S.card - B.card ∧ S.card ≤ B.card ∧
      B.card ≤ A.card + S.card := by
  obtain ⟨h1, h2, -⟩ := h
  have hA : (A ∪ S).card = A.card + S.card :=
    Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right h1)
  have hS : S ⊆ B := h1.trans Finset.sdiff_subset
  refine ⟨hA, Finset.card_sdiff_of_subset hS, ?_, Finset.card_le_card hS, ?_⟩
  · rw [Finset.card_sdiff_of_subset h2, hA, hC]
  · rw [← hC, ← hA]
    exact Finset.card_le_card h2

/-- The choice of the ladders whose lower rungs carry given letters. -/
noncomputable def rungState (S : Fin D.numCrossings → Finset (Fin N)) : D.State := fun c =>
  ⟨min ((S c).card - (D.rightColour c - D.leftColour c)) (min (D.leftColour c) (D.rightColour c)),
    Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- The letters on the strands and the rungs are as many as the thicknesses. -/
theorem card_ladderPieces (hχ : D.IsStrandColouring χ)
    (hS : ∀ c, IsRung (χ (D.leftStrand c, false)) (χ (D.rightStrand c, false))
      (χ (D.rightStrand c, true)) (χ (D.leftStrand c, true)) (S c)) (x : D.Piece) :
    (D.ladderPieces χ S x).card = D.pieceThickness (rungState S) x := by
  classical
  rcases x with e | ⟨c, i⟩
  · rw [pieceThickness_inl]
    by_cases he : D.IsPlain e
    · simp only [ladderPieces, Sum.elim_inl, if_pos he, hχ.card]
    · simp only [ladderPieces, Sum.elim_inl, if_neg he, Finset.card_empty]
  · have hl : (χ (D.leftStrand c, false)).card = D.leftColour c := hχ.card _
    have hr : (χ (D.rightStrand c, false)).card = D.rightColour c := hχ.card _
    obtain ⟨h1, h2, h3, h4, h5⟩ := (hS c).card ((hχ.card (_, true)).trans hr.symm)
    rw [hl, hr] at h5
    rw [hl] at h1
    rw [hr] at h2 h4
    rw [hl, hr] at h3
    have hrung : D.rung (rungState S) c = (S c).card := by
      simp only [rung, rungState]
      omega
    show _ = ladderLabel (D.leftColour c) (D.rightColour c) (D.rung (rungState S) c) i
    rw [hrung]
    fin_cases i
    · exact hl
    · exact hr
    · exact h1
    · exact h2
    · rfl
    · exact h3
    · exact hχ.card _
    · exact hχ.card _

open Classical in
/-- The colourings of a resolution as letters on the pieces. -/
theorem sum_colourings {M : Type*} [AddCommMonoid M] (r : D.State)
    (f : (Fin (D.resolution r).numEdges → Finset (Fin N)) → M) :
    ∑ γ ∈ (D.resolution r).colourings N, f γ =
      ∑ X : D.Piece → Finset (Fin N) with
          (∀ x, (X x).card = D.pieceThickness r x) ∧ D.IsPieceFlow X,
        f fun e => X (D.pieceAt r e) := by
  refine Finset.sum_nbij' (D.pieceColour r) (fun X e => X (D.pieceAt r e)) (fun γ hγ => ?_)
    (fun X hX => ?_) (fun γ _ => ?_) (fun X hX => ?_) fun γ _ => ?_
  · have hγ' : (D.resolution r).IsColouring γ := (Finset.mem_filter.1 hγ).2
    have hc := D.card_pieceColour hγ'.1
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hc, (isColouring_iff_isPieceFlow hc).1 ?_⟩
    convert hγ' using 2 with e
    exact D.pieceColour_pieceAt γ e
  · obtain ⟨-, hc, hf⟩ := Finset.mem_filter.1 hX
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (isColouring_iff_isPieceFlow hc).2 hf⟩
  · exact funext fun e => D.pieceColour_pieceAt γ e
  · exact D.pieceColour_comp (Finset.mem_filter.1 hX).2.1
  · exact congrArg f (funext fun e => (D.pieceColour_pieceAt γ e).symm)

/-- The sign of a choice of resolutions. -/
theorem negOnePow_stateDegree (r : D.State) :
    (D.stateDegree r).negOnePow = ∏ c, (-1 : ℤˣ) ^ (r c : ℕ) := by
  have hz : ∀ f : Fin D.numCrossings → ℤ, (∑ c, f c).negOnePow = ∏ c, (f c).negOnePow := fun f => by
    induction (Finset.univ : Finset (Fin D.numCrossings)) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, Int.negOnePow_add, ih]
  rw [stateDegree, Int.negOnePow_neg, hz]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [crossingSign]
  split_ifs
  · rw [one_mul, Int.negOnePow_def, zpow_natCast]
  · rw [neg_one_mul, Int.negOnePow_neg, Int.negOnePow_def, zpow_natCast]

open Classical in
/-- **The coloured invariant as a state sum on the diagram.**  At `q = v⁻¹` the invariant is a sum
over the colourings of the strands by sets of letters.  The letters of a strand count where it turns
through the angle `0`, and at a crossing with the angle `0` between the strands the letters that
change the left strand count. -/
theorem eval₂_colouredMOYInvariant {K : Type*} [Field K] (v : Kˣ) :
    LaurentPolynomial.eval₂ (Int.castRingHom K) v⁻¹ (D.colouredMOYInvariant N) =
      ∑ χ : Fin D.numEdges × Bool → Finset (Fin N) with D.IsStrandColouring χ,
        ((v ^ (-∑ e,
            letterWeight (χ (e, true)) * passage (D.dir e) (D.dir (D.succEdge e))) : Kˣ) : K) *
          ∏ c, (((v ^ ((letterWeight (χ (D.leftStrand c, true)) -
              letterWeight (χ (D.leftStrand c, false))) *
                passage (D.dir (D.leftStrand c)) (D.dir (D.rightStrand c))) : Kˣ) : K) *
            ladderSum v (D.crossingSign c) (χ (D.leftStrand c, false)) (χ (D.rightStrand c, false))
              (χ (D.rightStrand c, true)) (χ (D.leftStrand c, true))) := by
  rw [colouredMOYInvariant, map_sum]
  simp only [map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, PlaneWeb.moyEvaluation,
    map_sum, Finset.mul_sum, sum_colourings]
  simp only [ladderSum, Finset.mul_sum, Finset.prod_univ_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  have hmem : ∀ A B C E S : Finset (Fin N), (S ∈ (B \ A).powerset.filter fun S => C ⊆ A ∪ S ∧
      Disjoint ((A ∪ S) \ C) (B \ S) ∧ ((A ∪ S) \ C) ∪ (B \ S) = E) ↔ IsRung A B C E S := by
    simp [IsRung]
  have hl : ∀ (b : Bool) c, D.endPiece b (D.leftStrand c) = .inr (c, if b then 6 else 0) :=
    fun b c => D.endPiece_leftStrand b c
  have hr : ∀ (b : Bool) c, D.endPiece b (D.rightStrand c) = .inr (c, if b then 7 else 1) :=
    fun b c => D.endPiece_rightStrand b c
  refine Finset.sum_nbij'
    (fun x => ⟨fun y => x.2 (D.endPiece y.2 y.1), fun c => x.2 (.inr (c, 4))⟩)
    (fun y => ⟨rungState y.2, D.ladderPieces y.1 y.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨r, X⟩ hx
    obtain ⟨hc, hf⟩ := (Finset.mem_filter.1 (Finset.mem_sigma.1 hx).2).2
    refine Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hf.isStrandColouring hc⟩,
      Fintype.mem_piFinset.2 fun c => (hmem _ _ _ _ _).2 ?_⟩
    simp only [hl, hr]
    exact hf.isRung c
  · rintro ⟨χ, S⟩ hy
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 hy
    have hχ := (Finset.mem_filter.1 h1).2
    have hS := fun c => (hmem _ _ _ _ _).1 (Fintype.mem_piFinset.1 h2 c)
    exact Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      card_ladderPieces hχ hS, isPieceFlow_ladderPieces hχ hS⟩⟩
  · rintro ⟨r, X⟩ hx
    obtain ⟨hc, hf⟩ := (Finset.mem_filter.1 (Finset.mem_sigma.1 hx).2).2
    refine Sigma.ext (funext fun c => Fin.ext ?_) (heq_of_eq (hf.ladderPieces_eq hc))
    have h4 : (X (.inr (c, 4))).card = D.rung r c := hc _
    have := (r c).isLt
    simp only [rungState, h4, rung]
    omega
  · rintro ⟨χ, S⟩ hy
    have hχ := (Finset.mem_filter.1 (Finset.mem_sigma.1 hy).1).2
    exact Sigma.ext (funext fun y => ladderPieces_endPiece hχ y.2 y.1) HEq.rfl
  · rintro ⟨r, X⟩ hx
    obtain ⟨hc, hf⟩ := (Finset.mem_filter.1 (Finset.mem_sigma.1 hx).2).2
    simp only [hl, hr, if_true, if_false, Bool.false_eq_true]
    rw [colouringDegree_pieces hc hf, negOnePow_stateDegree]
    have h0 : ∀ c, (X (.inr (c, 0))).card = D.leftColour c := fun c => hc _
    have h1 : ∀ c, (X (.inr (c, 1))).card = D.rightColour c := fun c => hc _
    have h4 : ∀ c, (X (.inr (c, 4))).card = D.rung r c := fun c => hc _
    have hn : ∀ c, D.rung r c - (D.rightColour c - D.leftColour c) = r c := fun c => by
      simp [rung]
    have hz : ∀ f : Fin D.numCrossings → ℤ, v ^ (∑ c, f c) = ∏ c, v ^ f c := fun f => by
      induction (Finset.univ : Finset (Fin D.numCrossings)) using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, zpow_add, ih]
    simp only [h0, h1, h4, hn]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Units.coe_prod, ← Units.coe_prod, ← hz,
      ← hz]
    have hs : Int.castRingHom K ((∏ c, (-1 : ℤˣ) ^ (r c : ℕ) : ℤˣ) : ℤ) =
        ∏ c, (-1 : K) ^ (r c : ℕ) := by simp
    rw [hs, mul_left_comm _ (∏ c, (-1 : K) ^ (r c : ℕ)),
      mul_left_comm _ (∏ c, (-1 : K) ^ (r c : ℕ)), mul_assoc, ← Units.val_mul, ← Units.val_mul,
      ← Units.val_mul, inv_zpow', inv_zpow', ← zpow_add, ← zpow_add, ← zpow_add]
    congr 3
    rw [neg_add, ← Finset.sum_add_distrib, stateShift, ← Finset.sum_neg_distrib,
      ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, add_left_comm, ← Finset.sum_add_distrib]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun c _ => ?_)
    rw [baseShift]
    ring

end GlFoam.DrawnDiagram
