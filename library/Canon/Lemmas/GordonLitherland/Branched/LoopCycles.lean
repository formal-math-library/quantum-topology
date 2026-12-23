/-
The one-cycle that runs once round a closed curve of a surface.
-/
import Canon.Lemmas.AlgebraicTopology.CapPush
import Canon.Lemmas.FundamentalGroup.EdgeLoops
import Canon.Lemmas.FurtherTheorems.GordonLitherland.PieceHomology

/-!
# One-cycles and closed curves

The class of a closed curve of a subset of `ℝ³` in the first homology is that of the one-simplex
that runs once round it.

## Main results

* `Knot.GordonLitherland.curveClass_eq_cycleClass`
-/

open AlgebraicTopology

noncomputable section

namespace Knot.GordonLitherland

variable {F : Set (EuclideanSpace ℝ (Fin 3))}

/-- The one-simplex that runs once round a closed curve is a cycle. -/
theorem singularChainBoundary_single_circleLoop (a : C(Circle, F)) :
    singularChainBoundary F 1
      (Finsupp.single (SingularSimplex.ofPath (FundamentalGroup.circleLoop a)) 1) = 0 := by
  rw [← Hurewicz.pathSimplex_eq_ofPath]
  exact (Hurewicz.cycleClass_single_pathSimplex _).1

/-- The class of a closed curve is that of the one-simplex that runs once round it. -/
theorem curveClass_eq_cycleClass (a : C(Circle, F)) :
    IsGordonLitherlandForm.curveClass a = cycleClass ℤ (singularChainComplexB ℤ F) 1
      ((singularChainLinearEquivFinsupp ℤ F 1).symm
        (Finsupp.single (SingularSimplex.ofPath (FundamentalGroup.circleLoop a)) 1)) := by
  rw [← Hurewicz.pathSimplex_eq_ofPath]
  exact (FurtherTheorems.GordonLitherland.curveClass_eq_loopClass a).trans
    (Hurewicz.cycleClass_single_pathSimplex _).2.symm

end Knot.GordonLitherland
