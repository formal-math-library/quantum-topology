/-
Integral splittings for webs on the pieces of a diagram.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralSplittingResolution
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralSplittingDual
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceWeb

/-!
# Integral splittings for webs on pieces

A web on the pieces of a resolution is swept where the resolution is, so it too has an integral
splitting.  In particular the webs in the middle of composites of cycle steps are dual webs, so
such composites give maps of state spaces factor by factor.

* `GlFoam.DrawnDiagram.hasIntegralSplitting_pieceWeb`: the splitting.
* `GlFoam.DrawnDiagram.isDualWeb_pieceWeb`, `GlFoam.DrawnDiagram.isDualWeb_resolution`: the dual
  webs.
-/

namespace GlFoam

namespace DrawnDiagram

variable {D : DrawnDiagram} {r : D.State} {g : D.Piece → ℕ}

open ColumnWord PlaneWeb in
/-- **Every web on pieces has an integral splitting.** -/
theorem hasIntegralSplitting_pieceWeb (h : D.IsThinning r g) (N : ℕ) :
    HasIntegralSplitting N (D.pieceWeb h) := by
  by_cases hgl : (D.pieceWeb h).IsGl N
  · obtain ⟨ε, hε, hs⟩ := D.exists_isSweep_resolution r
    obtain ⟨es, hes⟩ := (D.isSweep_pieceWeb h hs).exists_hasSweep
    exact (Brick.brickMoves_hasIntegralSplitting N).of_hasSweep
      (isTraceInvariant_hasIntegralSplitting N) hε hes hgl
  · refine HasIntegralSplitting.of_isEmpty fun c hc => hgl fun e => ?_
    rw [← hc.1 e]
    simpa using Finset.card_le_univ (c e)

/-- A web on pieces is a dual web. -/
theorem isDualWeb_pieceWeb (h : D.IsThinning r g) (N : ℕ) : IsDualWeb N (D.pieceWeb h) :=
  (hasIntegralSplitting_pieceWeb h N).isDualWeb

/-- A resolution is a dual web. -/
theorem isDualWeb_resolution (D : DrawnDiagram) (N : ℕ) (r : D.State) :
    IsDualWeb N (D.resolution r) :=
  (D.hasIntegralSplitting_resolution N r).isDualWeb

end DrawnDiagram

end GlFoam
