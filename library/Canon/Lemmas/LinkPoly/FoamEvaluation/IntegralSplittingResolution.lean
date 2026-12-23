/-
Integral splittings for the resolutions of a diagram.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickMovesFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.ResolutionFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamFamilies

/-!
# Integral splittings for resolutions

A resolution is swept with a positive tilt, and having an integral splitting is a trace invariant
that passes through the moves of brick webs, so every resolution has one.  Hence the covectors
separate its lattice and this lattice is its own dual.

* `GlFoam.DrawnDiagram.hasIntegralSplitting_resolution`: every resolution has a splitting.
-/

namespace GlFoam

namespace DrawnDiagram

open ColumnWord PlaneWeb in
/-- **Every resolution of a diagram has an integral splitting.** -/
theorem hasIntegralSplitting_resolution (D : DrawnDiagram) (N : ℕ) (r : D.State) :
    HasIntegralSplitting N (D.resolution r) := by
  by_cases hgl : (D.resolution r).IsGl N
  · obtain ⟨ε, hε, hs⟩ := D.exists_isSweep_resolution r
    obtain ⟨es, hes⟩ := hs.exists_hasSweep
    exact (Brick.brickMoves_hasIntegralSplitting N).of_hasSweep
      (isTraceInvariant_hasIntegralSplitting N) hε hes hgl
  · refine HasIntegralSplitting.of_isEmpty fun c hc => hgl fun e => ?_
    rw [← hc.1 e]
    simpa using Finset.card_le_univ (c e)

end DrawnDiagram

end GlFoam
