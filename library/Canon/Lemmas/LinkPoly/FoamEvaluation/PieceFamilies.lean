/-
The webs on pieces have dual families, so their colourings can be filled.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickMovesFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.GradedFamiliesFillable
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceWeb
import Canon.Lemmas.LinkPoly.FoamEvaluation.ResolutionFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamFamilies

/-!
# Dual families of webs on pieces

A web of thicknesses on the pieces of a resolution is swept where the resolution is, so it has
dual families over the rationals, and every colouring of it extends to a foam.

* `GlFoam.DrawnDiagram.IsThinning.hasDualFamilies`: the dual families.
* `GlFoam.DrawnDiagram.IsThinning.isFillable`: the colourings can be filled.
-/

namespace GlFoam

namespace DrawnDiagram

variable {D : DrawnDiagram} {r : D.State} {g : D.Piece → ℕ} {N : ℕ}

open ColumnWord PlaneWeb in
/-- A web on pieces has dual families. -/
theorem IsThinning.hasDualFamilies (hg : D.IsThinning r g) (N : ℕ) :
    HasDualFamilies N (D.pieceWeb hg) := by
  by_cases hgl : (D.pieceWeb hg).IsGl N
  · obtain ⟨ε, hε, hs⟩ := D.exists_isSweep_resolution r
    obtain ⟨es, hes⟩ := (D.isSweep_pieceWeb hg hs).exists_hasSweep
    exact (Brick.brickMoves_hasDualFamilies N).of_hasSweep (isTraceInvariant_hasDualFamilies N)
      hε hes hgl
  · exact hasDualFamilies_of_not_isGl hgl

/-- So its colourings can be filled. -/
theorem IsThinning.isFillable (hg : D.IsThinning r g)
    (γ : Fin (D.pieceWeb hg).numEdges → Finset (Fin N))
    (hγ : (D.pieceWeb hg).IsColouring γ) : FoamBetween.IsFillable γ :=
  (hg.hasDualFamilies N).isFillable hγ

end DrawnDiagram

end GlFoam
