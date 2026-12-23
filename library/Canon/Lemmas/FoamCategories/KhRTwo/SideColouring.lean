/-
Colourings of resolutions by the sides of the segments.
-/
import Canon.Lemmas.FloerLinks.TraceMatching.Ladders
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeArcs
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexPieces

/-!
# Colourings of resolutions by sides

Let every segment of an uncoloured diagram have one of two sides, kept along segments off the
crossings and changed along each strand of a crossing, so that the two strands enter from different
sides.  The sides are then the pigments of a colouring of every resolution.

## Main definitions

* `FoamCat.KhRTwo.sideColour`: the pigments of the pieces.

## Main results

* `FoamCat.KhRTwo.isColouring_sideColour`: they colour the resolution.
-/

noncomputable section

open GlFoam FloerLinks.TraceMatching

namespace FoamCat.KhRTwo

variable {D : DrawnDiagram} {r : D.State}

/-- The pigment of a side. -/
def sidePigment (b : Bool) : Finset (Fin 2) := if b then {1} else {0}

open Classical in
/-- The pigments of a piece, from the sides of segments. -/
def sideColour (r : D.State) (W : Fin D.numEdges → Bool) : D.Piece → Finset (Fin 2) :=
  Sum.elim (fun e => if D.IsPlain e then sidePigment (W e) else ∅) fun x =>
    if (r x.1 : ℕ) = 0 then
      ![sidePigment (W (D.strand (x.1, true))), sidePigment (!W (D.strand (x.1, true))),
        sidePigment (W (D.strand (x.1, true))), sidePigment (!W (D.strand (x.1, true))), ∅, ∅,
        sidePigment (!W (D.strand (x.1, true))), sidePigment (W (D.strand (x.1, true)))] x.2
    else
      ![sidePigment (W (D.strand (x.1, true))), sidePigment (!W (D.strand (x.1, true))),
        Finset.univ, ∅, sidePigment (!W (D.strand (x.1, true))),
        sidePigment (!W (D.strand (x.1, true))), sidePigment (!W (D.strand (x.1, true))),
        sidePigment (W (D.strand (x.1, true)))] x.2

/-- They are as many as the thickness. -/
theorem card_sideColour (hu : D.IsUncoloured) (W : Fin D.numEdges → Bool) (x : D.Piece) :
    (sideColour r W x).card = D.pieceThickness r x := by
  have hp : ∀ b, (sidePigment b).card = 1 := by decide
  rcases x with e | ⟨c, i⟩
  · by_cases he : D.IsPlain e <;> simp [sideColour, DrawnDiagram.pieceThickness, he, hp, hu e]
  · rw [pieceThickness_inr hu]
    rcases state_eq_zero_or_one (r := r) (c := c) hu with h | h <;>
      simp only [sideColour, Sum.elim_inr, h, if_true, one_ne_zero, if_false] <;>
      generalize W (D.strand (c, true)) = b <;> revert b i <;> decide

open Classical in
/-- The flow of a pigment through the ladder of a crossing. -/
theorem sum_sideColour_crossing (hu : D.IsUncoloured) (W : Fin D.numEdges → Bool)
    (c : Fin D.numCrossings) (h₁ : W (D.strand (c, false)) = !W (D.strand (c, true)))
    (h₂ : W (D.succEdge (D.strand (c, true))) = !W (D.strand (c, true)))
    (h₃ : W (D.succEdge (D.strand (c, false))) = W (D.strand (c, true))) (p : ℝ × ℝ) (i : Fin 2) :
    ∑ k, (if i ∈ sideColour r W (.inr (c, k)) then (1 : ℤ) else 0) *
        ((if D.pieceHead (.inr (c, k)) = p then 1 else 0) -
          if D.pieceTail (.inr (c, k)) = p then 1 else 0) =
      ∑ l, ((if i ∈ sidePigment (W (D.succEdge (D.strand (c, l)))) then (1 : ℤ) else 0) *
        (if D.head (D.strand (c, l)) = p then 1 else 0) -
        (if i ∈ sidePigment (W (D.strand (c, l))) then (1 : ℤ) else 0) *
          if D.tail (D.strand (c, l)) = p then 1 else 0) := by
  have hn : ∀ k, (D.pieceHead (.inr (c, k)) = D.node c (ladderTarget k)) ∧
      D.pieceTail (.inr (c, k)) = D.node c (ladderSource k) := fun k => ⟨rfl, rfl⟩
  have e₀ : D.tail (D.strand (c, true)) = D.node c 0 := rfl
  have e₁ : D.tail (D.strand (c, false)) = D.node c 1 := rfl
  have e₂ : D.head (D.strand (c, true)) = D.node c 2 := rfl
  have e₃ : D.head (D.strand (c, false)) = D.node c 3 := rfl
  simp only [hn, Fintype.sum_bool, e₀, e₁, e₂, e₃, h₁, h₂, h₃]
  generalize hδ : (fun k => if D.node c k = p then (1 : ℤ) else 0) = δ
  have hδ' : ∀ k, (if D.node c k = p then (1 : ℤ) else 0) = δ k := fun k => congrFun hδ k
  simp only [hδ']
  rw [Fin.sum_univ_eight]
  rcases state_eq_zero_or_one (r := r) (c := c) hu with h | h <;>
    simp only [sideColour, Sum.elim_inr, h, if_true, one_ne_zero, if_false] <;>
    generalize W (D.strand (c, true)) = b <;> cases b <;> fin_cases i <;>
    simp [ladderSource, ladderTarget, sidePigment] <;> ring

open Classical in
/-- A sum over the segments is one over those off the crossings and one over the strands. -/
theorem sum_edges_eq {M : Type*} [AddCommMonoid M] (F : Fin D.numEdges → M) :
    ∑ e, F e = (∑ e, if D.IsPlain e then F e else 0) + ∑ c, ∑ l, F (D.strand (c, l)) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ D.IsPlain F, Finset.sum_filter,
    ← Fintype.sum_prod_type fun x => F (D.strand x),
    ← Finset.sum_image (f := F) fun a _ b _ h => D.strand_injective h]
  congr 2
  ext e
  simp [D.not_isPlain_iff]

/-- Sides that change across each crossing colour a resolution. -/
theorem isColouring_sideColour (hu : D.IsUncoloured) {W : Fin D.numEdges → Bool}
    (h₀ : ∀ e, D.IsPlain e → W (D.succEdge e) = W e)
    (h₁ : ∀ c, W (D.strand (c, false)) = !W (D.strand (c, true)))
    (h₂ : ∀ c, W (D.succEdge (D.strand (c, true))) = !W (D.strand (c, true)))
    (h₃ : ∀ c, W (D.succEdge (D.strand (c, false))) = W (D.strand (c, true))) :
    (D.resolution r).IsColouring fun e => sideColour r W (D.pieceAt r e) := by
  classical
  refine (D.isColouring_pieces_iff (card_sideColour hu W)).2 fun p i => ?_
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [sum_sideColour_crossing hu W _ (h₁ _) (h₂ _) (h₃ _)]
  have key := sum_edges_eq (D := D) fun e =>
    (if i ∈ sidePigment (W (D.succEdge e)) then (1 : ℤ) else 0) *
      (if D.head e = p then 1 else 0) -
    (if i ∈ sidePigment (W e) then (1 : ℤ) else 0) * if D.tail e = p then 1 else 0
  refine (Eq.trans ?_ key.symm).trans ?_
  · congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : D.IsPlain e
    · simp only [sideColour, Sum.elim_inl, he, if_true, h₀ e he, mul_sub]
      rfl
    · simp [sideColour, he]
  · rw [Finset.sum_sub_distrib, sub_eq_zero]
    simp only [← D.tail_succEdge]
    exact Equiv.sum_comp D.succEdge fun e =>
      (if i ∈ sidePigment (W e) then (1 : ℤ) else 0) * if D.tail e = p then 1 else 0

end FoamCat.KhRTwo

end
