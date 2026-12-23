import Canon.Bordism.Higher.SubmanifoldSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Open sets of submanifolds

The submanifolds of an open set that miss a compact part of it form an open set of the space of
submanifolds, so that a continuous map to this space has closed total space.

## Main results

* `Published2.ManifoldSpace.isOpen_setOf_inter_eq_empty`: to miss a compact set is an open condition.
* `Published2.ManifoldSpace.mem_of_mem_closure_of_continuous`: the total space is closed.
-/

open Set Filter HigherBord
open scoped Topology

namespace Published2.ManifoldSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ} {U : Set V}

/-- The submanifolds that miss a compact subset of `U` form an open set. -/
theorem isOpen_setOf_inter_eq_empty {K : Set V} (hK : IsCompact K) (hKU : K ⊆ U) :
    IsOpen (X := SubmanifoldSpace U d) {N | N.1 ∩ K = ∅} := by
  intro N hN
  have hd : Disjoint K (closure N.1) := disjoint_left.2 fun x hx hx' =>
    (hN.le ⟨N.2.2.1 ⟨hx', hKU hx⟩, hx⟩ : x ∈ (∅ : Set V))
  obtain ⟨r, hr, hrK⟩ := hd.exists_thickenings hK isClosed_closure
  refine ⟨K, 0, fun _ => r, hK, hKU, continuous_const, fun _ => hr, ?_⟩
  rintro N' ⟨j, -, hj, hN'⟩
  refine hN'.trans (eq_empty_iff_forall_notMem.2 ?_)
  rintro _ ⟨⟨x, rfl⟩, hx⟩
  obtain ⟨g, -, hg, hgr⟩ := hj x
  have h1 : ‖j x - x‖ < r := by simpa [← hg.self_of_nhds] using hgr 0 le_rfl
  exact disjoint_left.1 hrK
    (Metric.mem_thickening_iff.2 ⟨j x, hx, by rwa [dist_comm, dist_eq_norm]⟩)
    (Metric.self_subset_thickening hr _ (subset_closure x.2))

/-- The total space of a continuous map to the space of submanifolds is closed. -/
theorem mem_of_mem_closure_of_continuous [FiniteDimensional ℝ V] {P : Type*} [TopologicalSpace P]
    (hU : IsOpen U) {F : P → SubmanifoldSpace U d} (hF : Continuous F) {z : P × V}
    (hz : z ∈ closure {z : P × V | z.2 ∈ (F z.1).1}) (hzU : z.2 ∈ U) : z.2 ∈ (F z.1).1 := by
  by_contra hzM
  have hM : z.2 ∉ closure (F z.1).1 := fun h => hzM ((F z.1).2.2.1 ⟨h, hzU⟩)
  have := FiniteDimensional.proper ℝ V
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem (hU.mem_nhds hzU) (isClosed_closure.isOpen_compl.mem_nhds hM))
  have hO := (isOpen_setOf_inter_eq_empty (d := d) (isCompact_closedBall z.2 r)
    fun x hx => (hrU hx).1).preimage hF
  obtain ⟨w, hw, hwM⟩ := mem_closure_iff_nhds.1 hz _ (prod_mem_nhds
    (hO.mem_nhds (eq_empty_iff_forall_notMem.2 fun x hx => (hrU hx.2).2 (subset_closure hx.1)))
    (Metric.closedBall_mem_nhds z.2 hr))
  exact (hw.1.le ⟨hwM, hw.2⟩ : w.2 ∈ (∅ : Set V))

end Published2.ManifoldSpace
