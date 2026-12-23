/-
Square steps between the resolutions of a diagram.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexStepPieces
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneStep

/-!
# Square steps between the resolutions of a diagram

* `GlFoam.DrawnDiagram.isSquareStep_resolution_iff`: the steps round the inner square of a
  crossing.
-/

namespace GlFoam.DrawnDiagram

variable {D : DrawnDiagram}

/-- **Steps round the square of a crossing**: the resolutions of two states of a diagram differ by
one step round the inner square of a crossing exactly when the states agree at all other crossings
and the second is one higher at this one. -/
theorem isSquareStep_resolution_iff {r r' : D.State} {c : Fin D.numCrossings} :
    IsSquareStep (D.resolution r) (D.resolution r')
        ![D.node c 5, D.node c 4, D.node c 7, D.node c 6] ↔
      (∀ d, d ≠ c → r' d = r d) ∧ (r' c : ℕ) = r c + 1 := by
  refine ⟨fun h => ?_, fun h => D.isSquareStep_resolution h.1 h.2⟩
  have hrung (d : Fin D.numCrossings) :
      (D.rung r' d : ℤ) - D.rung r d = if d = c then 1 else 0 := by
    have e := D.turns_resolution h (D.pieceTail (.inr (d, 4))) (D.pieceHead (.inr (d, 4)))
    rw [D.sum_pieceSign (f := fun x => (D.pieceThickness r' x : ℤ) - D.pieceThickness r x)
      (fun x hx => by simp [D.pieceThickness_of_not_valid hx]) (fun _ h => by cases h)] at e
    refine Eq.trans e.symm ?_
    have hn (k l : Fin 8) (hk : 4 ≤ k) : D.node c k = D.node d l ↔ d = c ∧ k = l :=
      ⟨fun h => (D.inner_inj hk h).imp_left Eq.symm, fun h => by rw [h.1, h.2]⟩
    have hp (j : Fin 4) (l : Fin 8) :
        ![D.node c 5, D.node c 4, D.node c 7, D.node c 6] j = D.node d l ↔
          d = c ∧ ![5, 4, 7, 6] j = l := by
      fin_cases j
      exacts [hn 5 l (by decide), hn 4 l (by decide), hn 7 l (by decide), hn 6 l (by decide)]
    change ((Finset.univ.filter fun j => _ = D.node d 5 ∧ _ = D.node d 4).card : ℤ) -
      (Finset.univ.filter fun j => _ = D.node d 4 ∧ _ = D.node d 5).card = _
    simp only [hp]
    by_cases hd : d = c
    · simp only [hd, true_and, if_true]
      decide
    · simp [hd]
  constructor
  · intro d hd
    have := hrung d
    rw [if_neg hd] at this
    simp only [rung] at this
    exact Fin.ext (by omega)
  · have := hrung c
    rw [if_pos rfl] at this
    simp only [rung] at this
    omega

end GlFoam.DrawnDiagram
