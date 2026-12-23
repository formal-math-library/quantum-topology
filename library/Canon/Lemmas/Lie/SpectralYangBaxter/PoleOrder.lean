import Canon.Algebra.Lie.YangBaxter.Spectral
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Meromorphic maps to a finite-dimensional space

A map to a finite-dimensional normed space is analytic or meromorphic when all its coordinates are,
and the poles of a meromorphic map are those of its coordinates.

## Main results

* `LieAlgebra.isRegularAt_iff`, `LieAlgebra.isMeromorphicMapOn_iff`, `LieAlgebra.mem_poleSet_iff`
-/

open Filter Module Set Topology

namespace LieAlgebra

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {r : ℂ → V}
  {u : ℂ} {U : Set ℂ}

/-- The coordinates of a meromorphic map are meromorphic. -/
theorem _root_.MeromorphicAt.dual_apply (hr : MeromorphicAt r u) (φ : Dual ℂ V) :
    MeromorphicAt (fun z => φ (r z)) u := by
  obtain ⟨n, hn⟩ := hr
  refine ⟨n, ((LinearMap.toContinuousLinearMap φ).analyticAt _ |>.comp hn).congr
    (Eventually.of_forall fun z => ?_)⟩
  simp

/-- **Analytic in all coordinates** is analytic. -/
theorem isRegularAt_iff : IsRegularAt r u ↔ AnalyticAt ℂ r u := by
  refine ⟨fun h => ?_, fun h φ => (LinearMap.toContinuousLinearMap φ).analyticAt _ |>.comp h⟩
  let b := finBasis ℂ V
  rw [show r = fun z => ∑ i, b.coord i (r z) • b i from funext fun z => (b.sum_repr (r z)).symm]
  exact Finset.analyticAt_fun_sum _ fun i _ => (h (b.coord i)).smul analyticAt_const

/-- **Meromorphic in all coordinates** is meromorphic. -/
theorem isMeromorphicMapOn_iff : IsMeromorphicMapOn r U ↔ MeromorphicOn r U := by
  refine ⟨fun h u hu => ?_, fun h φ u hu => (h u hu).dual_apply φ⟩
  let b := finBasis ℂ V
  rw [show r = fun z => ∑ i, b.coord i (r z) • b i from funext fun z => (b.sum_repr (r z)).symm]
  exact .fun_sum fun i _ => (h (b.coord i) u hu).smul (.const _ _)

/-- **The poles of the coordinates** of a meromorphic map are its poles. -/
theorem mem_poleSet_iff (hr : MeromorphicAt r u) : u ∈ poleSet r ↔ meromorphicOrderAt r u < 0 := by
  rw [← not_iff_not, not_lt, ← tendsto_nhds_iff_meromorphicOrderAt_nonneg hr]
  simp only [poleSet, mem_ofPred_eq, not_exists, not_lt,
    ← tendsto_nhds_iff_meromorphicOrderAt_nonneg (hr.dual_apply _)]
  refine ⟨fun h => ?_, fun ⟨c, hc⟩ φ => ⟨φ c, ?_⟩⟩
  · let b := finBasis ℂ V
    choose c hc using h
    refine ⟨∑ i, c (b.coord i) • b i, ?_⟩
    rw [show r = fun z => ∑ i, b.coord i (r z) • b i from funext fun z => (b.sum_repr (r z)).symm]
    exact tendsto_finsetSum _ fun i _ => (hc (b.coord i)).smul_const _
  · exact ((LinearMap.toContinuousLinearMap φ).continuous.tendsto c).comp hc

end LieAlgebra
