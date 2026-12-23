/-
The zip at the second of two crossings acts by a map that is not zero.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CurlZip

/-!
# A foam map at two crossings

Of two circles that cross twice, one over the other, resolve the first crossing with a thick edge.
For `gl_2` the membrane that thickens the second crossing as well acts by a map that is not zero.

* `GlFoam.OverlapZip.foamMap_membrane_ne_zero`: the membrane at the second crossing.
-/

namespace GlFoam.OverlapZip

set_option maxSynthPendingDepth 3

open Witness DrawnDiagram IntegerWebs ResolutionValues

/-- A colouring of the resolution with one thick edge, on the pieces. -/
def oneColour : Fin 10 ⊕ Fin 2 × Fin 8 → Finset (Fin 2) :=
  Sum.elim ![∅, {0}, ∅, {1}, {1}, ∅, {1}, {1}, ∅, {0}] fun x =>
    ![![{1}, {0}, {0, 1}, ∅, {0}, {0}, {0}, {1}], ![{1}, {0}, {1}, {0}, ∅, ∅, {0}, {1}]] x.1 x.2

/-- The colouring with two thick edges that follows from it by the step of the pigment `0`. -/
def twoColour : Fin 10 ⊕ Fin 2 × Fin 8 → Finset (Fin 2) :=
  Sum.elim ![∅, {0}, ∅, {1}, {1}, ∅, {1}, {1}, ∅, {0}] fun x =>
    ![{1}, {0}, {0, 1}, ∅, {0}, {0}, {0}, {1}] x.2

/-- Conservation at the pairs of ends gives conservation at every point of the two circles. -/
theorem conserved (g : Fin 10 ⊕ Fin 2 × Fin 8 → Finset (Fin 2))
    (h : ∀ y i, ∑ x, (if i ∈ g x then (1 : ℤ) else 0) *
      ((if pairEnd x = pairStart y then 1 else 0) - if pairStart x = pairStart y then 1 else 0) = 0)
    (h' : ∀ y i, ∑ x, (if i ∈ g x then (1 : ℤ) else 0) *
      ((if pairEnd x = pairEnd y then 1 else 0) - if pairStart x = pairEnd y then 1 else 0) = 0)
    (p : ℝ × ℝ) (i : Fin 2) :
    ∑ x, (if i ∈ g x then (1 : ℤ) else 0) *
      ((if (twoCircles false 1 1 one_pos one_pos).pieceHead x = p then 1 else 0) -
        if (twoCircles false 1 1 one_pos one_pos).pieceTail x = p then 1 else 0) = 0 := by
  by_cases hp : ∃ y, (twoCircles false 1 1 one_pos one_pos).pieceTail y = p
  · obtain ⟨y, rfl⟩ := hp
    refine (Finset.sum_congr rfl fun x _ => ?_).trans (h y i)
    simp only [pair_start, pair_end, halfPoint_injective.eq_iff]
  by_cases hp' : ∃ y, (twoCircles false 1 1 one_pos one_pos).pieceHead y = p
  · obtain ⟨y, rfl⟩ := hp'
    refine (Finset.sum_congr rfl fun x _ => ?_).trans (h' y i)
    simp only [pair_start, pair_end, halfPoint_injective.eq_iff]
  simp only [not_exists] at hp hp'
  exact Finset.sum_eq_zero fun x _ => by simp [hp x, hp' x]

variable {r r' : (twoCircles false 1 1 one_pos one_pos).State}

/-- For `gl_2` the membrane that thickens the second crossing acts by a map that is not zero. -/
theorem foamMap_membrane_ne_zero (hr : (fun c => (r c : ℕ)) = ![1, 0])
    (hr' : (fun c => (r' c : ℕ)) = ![1, 1]) {P : Fin 4 → ℝ × ℝ}
    (hs : IsSquareStep ((twoCircles false 1 1 one_pos one_pos).resolution r)
      ((twoCircles false 1 1 one_pos one_pos).resolution r') P) :
    StateSpace.foamMap 2 ℚ (FoamBetween.membrane hs) ≠ 0 := by
  classical
  let D := twoCircles false 1 1 one_pos one_pos
  have hd : ∀ s, HasDualFamilies 2 (D.resolution s) :=
    D.hasDualFamilies_resolution_of_moves 2 (isTraceInvariant_hasDualFamilies 2)
      (Brick.brickMoves_hasDualFamilies 2)
  have hg : ∀ x, (oneColour x).card = D.pieceThickness r x :=
    fun x => by rw [pair_thickness, hr]; revert x; decide
  have hg' : ∀ x, (twoColour x).card = D.pieceThickness r' x :=
    fun x => by rw [pair_thickness, hr']; clear hg; revert x; decide
  have hγ := (D.isColouring_pieces_iff hg).2
    (conserved oneColour (by clear hg hg'; decide +kernel) (by clear hg hg'; decide +kernel))
  have hγ' := (D.isColouring_pieces_iff hg').2
    (conserved twoColour (by clear hg hg' hγ; decide +kernel) (by clear hg hg' hγ; decide +kernel))
  refine StateSpace.foamMap_ne_zero_of_colourMatrix (hd r) (hd r') _
    ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ⟩⟩
    ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ'⟩⟩
    (DrawnDiagram.colourMatrix_membrane_ne_zero hs (x := .inr ((1 : Fin 2), 4))
      (by rw [pair_thickness, pair_thickness, hr, hr']; decide) hγ hγ' (a := 0) ?_)
  rw [D.pieceColour_comp hg, D.pieceColour_comp hg']
  intro x i
  rw [pair_thickness, pair_thickness, hr, hr']
  clear hg hg' hγ hγ'
  revert x i
  decide +kernel

end GlFoam.OverlapZip
