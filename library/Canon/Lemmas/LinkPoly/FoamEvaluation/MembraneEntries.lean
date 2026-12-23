/-
Which entries of the colour matrix of a membrane between two resolutions are not zero.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceSteps
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamComposite

/-!
# Entries of the membrane of a step

The colour matrix of the membrane between two resolutions has an entry that is not zero exactly
where one pigment moves round the square of the step.

* `GlFoam.DrawnDiagram.colourMatrix_membrane_ne_zero`: a change of pigments gives such an entry.
* `GlFoam.DrawnDiagram.exists_change_of_colourMatrix_ne_zero`: such an entry comes from one.
-/

namespace GlFoam.DrawnDiagram

set_option maxSynthPendingDepth 3

variable {D : DrawnDiagram} {N : ℕ} {r r' : D.State} {P : Fin 4 → ℝ × ℝ}

/-- A change of pigments along the membrane of a step gives an entry that is not zero. -/
theorem colourMatrix_membrane_ne_zero (hs : IsSquareStep (D.resolution r) (D.resolution r') P)
    {x : D.Piece} (hx : D.pieceThickness r' x ≠ D.pieceThickness r x) {γ γ'}
    (hγ : (D.resolution r).IsColouring γ) (hγ' : (D.resolution r').IsColouring γ') {a : Fin N}
    (ha : D.IsPigmentChange a (D.pieceThickness r) (D.pieceThickness r') (D.pieceColour r γ)
      (D.pieceColour r' γ')) :
    FoamBetween.colourMatrix N (FoamBetween.membrane hs) γ γ' ≠ 0 := by
  have hf := (D.isThinning_pieceThickness r).isFillable (N := N)
  have hf' := (D.isThinning_pieceThickness r').isFillable (N := N)
  refine ne_of_eq_of_ne
    (congrFun (congrFun (SlabFoam.colourMatrix_toSlab _ hf hf').symm γ) γ')
    (((isPieceStep_membrane hs hx).colourMatrix_ne_zero_iff (hf γ hγ) (hf' γ' hγ')).2
      ⟨hγ, hγ', a, ?_⟩)
  erw [webColour_pieceThickness, webColour_pieceThickness]
  exact ha

/-- An entry between two resolutions comes from a change of the pigments. -/
theorem exists_change_of_colourMatrix_ne_zero
    (hs : IsSquareStep (D.resolution r) (D.resolution r') P) {x : D.Piece}
    (hx : D.pieceThickness r' x ≠ D.pieceThickness r x) {γ γ'}
    (hne : FoamBetween.colourMatrix N (FoamBetween.membrane hs) γ γ' ≠ 0) :
    (D.resolution r).IsColouring γ ∧ (D.resolution r').IsColouring γ' ∧ ∃ a,
      D.IsPigmentChange a (D.pieceThickness r) (D.pieceThickness r') (D.pieceColour r γ)
        (D.pieceColour r' γ') := by
  have hf := (D.isThinning_pieceThickness r).isFillable (N := N)
  have hf' := (D.isThinning_pieceThickness r').isFillable (N := N)
  obtain ⟨h₁, h₂, a, ha⟩ := (isPieceStep_membrane (N := N) hs hx).exists_of_ne_zero
    (γ := γ) (γ' := γ')
    (ne_of_eq_of_ne (congrFun (congrFun (SlabFoam.colourMatrix_toSlab _ hf hf') γ) γ') hne)
  erw [webColour_pieceThickness, webColour_pieceThickness] at ha
  exact ⟨h₁, h₂, a, ha⟩

end GlFoam.DrawnDiagram
