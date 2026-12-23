import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The standard basis, indexed by the dimension

* `Gauge.collarBasis`: the standard basis of Euclidean space, indexed by the dimension.
-/

open Set Filter Module
open scoped Topology

noncomputable section

namespace Gauge

/-- The standard basis of Euclidean space, indexed by the dimension. -/
def collarBasis :
    Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)

end Gauge
