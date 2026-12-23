/-
The summands of instanton knot homology.
-/
import Canon.InstantonFloer.Admissible.KnotData
import Canon.Lemmas.GaugeAnalysis.CritFinite.ClosedFinite

/-!
# The summands of instanton knot homology

For all data of a knot the instanton knot homology is finite dimensional.  Its summands are
generalised eigenspaces of one operator for distinct eigenvalues, so they are independent.

## Main results

* `GaugeAnalysis.finiteDimensional_khi`: instanton knot homology is finite dimensional.
* `GaugeAnalysis.iSupIndep_khi`: the summands `KHI(K, i)` are independent.
* `GaugeAnalysis.iSup_khi_le`: they lie in `KHI(K)`.
-/

open scoped Manifold ContDiff
open InstantonFloer.Admissible

namespace GaugeAnalysis

/-- The 3-sphere is a smooth manifold: a shortcut, as the search for this instance is long. -/
instance isManifold_sphere_three :
    IsManifold (𝓡 3) ∞ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := inferInstance

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] {K : Knot.Link (𝓡 3) Z 1} {oZ : Manifold.Orientation (𝓡 3) Z}
  (D : KnotData K oZ)

/-- **Instanton knot homology is finite dimensional** for all data of a knot. -/
theorem finiteDimensional_khi : FiniteDimensional ℂ ↥D.knotHomology :=
  D.knotHomology_eq ▸ finiteDimensional_suturedHomology_of_meetsOddly D.meetsOddly D.orientations

/-- The summands `KHI(K, i)` of any data are independent. -/
theorem iSupIndep_khi : iSupIndep D.khi :=
  iSupIndep_doubledEigenPart _ _

/-- The summands `KHI(K, i)` lie in the instanton knot homology. -/
theorem iSup_khi_le : (⨆ i, D.khi i) ≤ D.knotHomology :=
  iSup_le fun _ => inf_le_left

end GaugeAnalysis
