/-
The labels of the quantum PSU(n) invariant.
-/
import Canon.Lemmas.RootSystem.FiniteType
import Canon.WRT.PSUInvariant
import Mathlib.Algebra.Group.Subgroup.Finsupp

/-!
# The root lattice of `sl_n` in its weight lattice

## Main results

* `FurtherNotions.LensSeries.mem_rootWeights_iff`
-/

open QuantumGroup QuantumGroup.CartanDatum WRT

namespace FurtherNotions.LensSeries

/-- The root lattice of `sl_n`, as a subgroup of the weights, consists of the weights of the
combinations of the simple roots. -/
theorem mem_rootWeights_iff {m : ℕ} {μ : Fin m → ℤ} :
    μ ∈ IsPSUValue.rootWeights (m + 1) ↔ ∃ β, (typeA m).toWeight β = μ := by
  refine AddSubgroup.mem_closure_range_iff_of_fintype.trans (exists_congr fun β => ?_)
  simp only [toWeight_single]
  exact eq_comm

end FurtherNotions.LensSeries
