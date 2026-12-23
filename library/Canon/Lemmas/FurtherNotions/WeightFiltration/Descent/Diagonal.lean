/-
Neighbourhoods of the diagonal of a metrizable space.
-/
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Metrizable.Basic

/-!
# Neighbourhoods of the diagonal

Points of a space are near when they are in a neighbourhood of the diagonal.  In a metrizable space
these neighbourhoods are given by the positive continuous functions: the distance of the points is
less than the value of the function.

## Main results

* `FurtherNotions.WeightFiltration.exists_dist_lt_of_mem_nhdsSet_diagonal`
* `FurtherNotions.WeightFiltration.exists_trans_nhdsSet_diagonal`: points that are near to a third point
  are near.
-/

open Set Topology TopologicalSpace

namespace FurtherNotions.WeightFiltration

/-- A neighbourhood of the diagonal is a neighbourhood of each of its points. -/
theorem mem_nhdsSet_diagonal_iff {T : Type*} [TopologicalSpace T] {V : Set (T × T)} :
    V ∈ 𝓝ˢ (diagonal T) ↔ ∀ x, V ∈ 𝓝 (x, x) := by
  rw [nhdsSet_diagonal, Filter.mem_iSup]

/-- Continuous maps take near points to near points. -/
theorem tendsto_nhdsSet_diagonal {T T' : Type*} [TopologicalSpace T] [TopologicalSpace T']
    {f : T → T'} (hf : Continuous f) :
    Filter.Tendsto (Prod.map f f) (𝓝ˢ (diagonal T)) (𝓝ˢ (diagonal T')) :=
  (hf.prodMap hf).tendsto_nhdsSet fun _ h => congrArg f h

/-- The neighbourhoods of the diagonal are symmetric. -/
theorem tendsto_swap_nhdsSet_diagonal {T : Type*} [TopologicalSpace T] :
    Filter.Tendsto Prod.swap (𝓝ˢ (diagonal T)) (𝓝ˢ (diagonal T)) :=
  continuous_swap.tendsto_nhdsSet fun _ h => Eq.symm h

/-- A positive continuous function gives a neighbourhood of the diagonal. -/
theorem dist_lt_mem_nhdsSet_diagonal {T : Type*} [PseudoMetricSpace T] {δ : T → ℝ}
    (hδ : Continuous δ) (h : ∀ x, 0 < δ x) : {x : T × T | dist x.1 x.2 < δ x.2} ∈ 𝓝ˢ (diagonal T) :=
  (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhdsSet.2 fun x hx => by
    rw [mem_ofPred_eq, show x.1 = x.2 from hx, dist_self]
    exact h _

/-- The neighbourhoods of the diagonal are given by positive continuous functions. -/
theorem exists_dist_lt_of_mem_nhdsSet_diagonal {T : Type*} [MetricSpace T] {V : Set (T × T)}
    (hV : V ∈ 𝓝ˢ (diagonal T)) :
    ∃ δ : C(T, ℝ), (∀ x, 0 < δ x) ∧ ∀ x y, dist x y < δ y → (x, y) ∈ V := by
  obtain ⟨δ, hδ⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun y => {r : ℝ | 0 < r ∧ ∀ x, dist x y < r → (x, y) ∈ V})
    (fun y => OrdConnected.convex ⟨fun r hr s hs t ht =>
      ⟨hr.1.trans_le ht.1, fun x hx => hs.2 x (hx.trans_le ht.2)⟩⟩)
    fun y => by
      obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 (mem_nhdsSet_diagonal_iff.1 hV y)
      refine ⟨ε / 2, ?_⟩
      filter_upwards [Metric.ball_mem_nhds y (half_pos hε)] with z hz
      refine ⟨half_pos hε, fun x hx => h ?_⟩
      rw [Metric.mem_ball] at hz
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt ((dist_triangle x z y).trans_lt (by linarith)) (by linarith)
  exact ⟨δ, fun x => (hδ x).1, fun x y => (hδ y).2 x⟩

/-- Points that are near to a third point are near. -/
theorem exists_trans_nhdsSet_diagonal {T : Type*} [TopologicalSpace T] [MetrizableSpace T]
    {V : Set (T × T)} (hV : V ∈ 𝓝ˢ (diagonal T)) :
    ∃ W ∈ 𝓝ˢ (diagonal T), ∀ x y z, (x, y) ∈ W → (y, z) ∈ W → (x, z) ∈ V := by
  let := metrizableSpaceMetric T
  obtain ⟨δ, hδ, h⟩ := exists_dist_lt_of_mem_nhdsSet_diagonal hV
  refine ⟨{x | dist x.1 x.2 < δ x.2 / 4} ∩ {x | δ x.1 < 2 * δ x.2}, Filter.inter_mem
    (dist_lt_mem_nhdsSet_diagonal (δ := fun y => δ y / 4) (by fun_prop) fun x => by
      linarith [hδ x])
    ((isOpen_lt (by fun_prop) (by fun_prop)).mem_nhdsSet.2 fun x hx => ?_), fun x y z hxy hyz => ?_⟩
  · rw [mem_ofPred_eq, show x.1 = x.2 from hx]
    linarith [hδ x.2]
  · have h1 : dist x y < δ y / 4 := hxy.1
    have h2 : dist y z < δ z / 4 := hyz.1
    have h3 : δ y < 2 * δ z := hyz.2
    exact h x z ((dist_triangle x y z).trans_lt (by linarith [hδ z]))

end FurtherNotions.WeightFiltration
