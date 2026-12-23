/-
The count of rigid triangles at a triple point.
-/
import Canon.Lemmas.FloerTheory.TriangleStepTests.ConstantCorner
import Canon.Lemmas.FloerAnalysis.Naturality.LevelCountAll

/-!
# Nothing rigid at a triple point

For the horizontal, the vertical and the diagonal line, in this order, the constant triangle at
the origin is holomorphic but not of index zero, so no level counts it.

## Main results

* `FloerTheory.TriangleStepTests.triangleLevelCount_triplePoint`: the count is zero.
-/

open Complex Metric Set
open HeegaardFloer HeegaardFloer.PlaneModel HeegaardFloer.ModelDisk
open FloerAnalysis FloerAnalysis.QuarterDisc FloerAnalysis.TriangleModel
open FloerAnalysis.ConstantTriangle
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.TriangleStepTests

/-- At the triple point the count is zero at every level, though a holomorphic triangle of
multiplicity zero lies there. -/
theorem triangleLevelCount_triplePoint (w : ℂ) (n : ℤ) :
    triangleLevelCount (single PlaneTriangle.horizontal) (single PlaneTriangle.vertical)
      (single diagonal) w complexFamily (pt 0) (pt 0) (pt 0) n = 0 := by
  rw [triangleLevelCount_univ]
  convert Nat.cast_zero (R := ZMod 2)
  refine (congrArg Set.ncard (Set.eq_empty_of_forall_notMem ?_)).trans (ncard_empty _)
  rintro u ⟨ψ, hψ, -, -⟩
  exact not_isTriangleIndex_zero ψ ((hψ 0).2 rfl)

end FloerTheory.TriangleStepTests

end
