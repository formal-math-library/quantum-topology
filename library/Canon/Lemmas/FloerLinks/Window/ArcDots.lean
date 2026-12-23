/-
The dots on the pieces of one arc.
-/
import Canon.Lemmas.FloerLinks.Window.StepMaps
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstPigments

/-!
# Dots along arcs

At the end of a segment of a diagram one piece of a resolution comes and one goes, with the same
pigments.  So they have the same dot, and a map that is linear over one is linear over the other.

* `FloerLinks.Window.pieceDot_eq_of_meet`: the dots of two pieces that follow each other there.
* `FloerLinks.Window.Outside.saturated`: an outside with all pieces that have its dots.
-/

open GlFoam GlFoam.FoamBetween FoamCat MvPolynomial

noncomputable section

namespace FloerLinks.Window

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D : DrawnDiagram} {r : D.State}

/-- **Dots along arcs.**  The pieces that come to the end of a segment of the diagram and go from
there have one dot. -/
theorem pieceDot_eq_of_meet {x y : D.Piece} {e : Fin D.numEdges} (hx : D.pieceThickness r x ≠ 0)
    (hy : D.pieceThickness r y ≠ 0) (hxe : D.pieceHead x = D.head e)
    (hye : D.pieceTail y = D.head e) : pieceDot N D r x = pieceDot N D r y := by
  classical
  obtain ⟨i, hi⟩ := D.exists_pieceAt hx
  obtain ⟨j, hj⟩ := D.exists_pieceAt hy
  rw [pieceDot_eq_dotMap r hi, pieceDot_eq_dotMap r hj]
  refine StateSpace.matrixMap_congr _ _ _ fun F => funext fun γ => ?_
  have hdot : ∀ k : Fin (D.resolution r).numEdges, Matrix.vecMul (colourVector N F)
      (dotDiagonal N k) γ = colourVector N F γ * algebraMap _ _ (∑ a ∈ γ k, X a) := fun k => by
    rw [dotDiagonal, Matrix.vecMul_diagonal]
  refine (hdot i).trans (Eq.trans ?_ (hdot j).symm)
  by_cases h0 : colourVector N F γ = 0
  · rw [h0, zero_mul, zero_mul]
  · obtain ⟨c, hc, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    obtain rfl := (Finset.mem_filter.1 hc).2
    have h := (D.colouringsEquiv N r ⟨_, Finset.mem_filter.2
      ⟨Finset.mem_univ _, F.isColouring_topPigments c⟩⟩).2.eq_of_meet
        (D.isThinning_pieceThickness r) hx hy hxe hye
    subst hi hj
    have hij : F.topPigments c i = F.topPigments c j :=
      (D.pieceColour_pieceAt _ i).symm.trans (h.trans (D.pieceColour_pieceAt _ j))
    rw [hij]

variable {D' : DrawnDiagram} {d : ℤ} {O : Outside D D'} {f : GradedChainMap N D D' d}

/-- The outside with all pieces that have the dots of its pieces. -/
def Outside.saturated (N : ℕ) (O : Outside D D') : Outside D D' where
  crossings := O.crossings
  pieces := {x | ∃ z ∈ O.pieces, (∀ r, pieceDot N D r x.1 = pieceDot N D r z.1) ∧
    ∀ r, pieceDot N D' r x.2 = pieceDot N D' r z.2}

/-- Maps that are linear over an outside are so over these pieces. -/
theorem IsOutsideLinear.saturated (hf : IsOutsideLinear O f) :
    IsOutsideLinear (O.saturated N) f := fun r r' =>
  ⟨(hf r r').1, fun x ⟨z, hz, h₁, h₂⟩ => by rw [h₁, h₂, (hf r r').2 z hz]⟩

end FloerLinks.Window

end
