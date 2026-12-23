import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.InfinityCat.CoCartesianDegenerate
import Canon.Lemmas.InfinityCat.NerveInnerFibration

/-!
# Degenerate edges are inert

## Main results

* `InfinityCat.isInertEdgeOver_σ_zero`.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- Degenerate edges are inert. -/
theorem isInertEdgeOver_σ_zero {M : SSet.{u}} [Quasicategory M] (r : M ⟶ NFin.{u}) (x : M _⦋0⦌) :
    IsInertEdgeOver r (M.σ 0 x) := by
  let s : ComposableArrows FinPtd.{u} 0 := r.app _ x
  refine ⟨?_, isCoCartesianEdge_σ_zero (innerFibration_of_quasicategory_nerve r) x⟩
  rw [σ_naturality_apply]
  exact (congrArg FinPtd.IsInert (s.map_id 0)).mpr fun i =>
    ⟨i, rfl, fun _ h => Option.some_injective _ h⟩

end InfinityCat
