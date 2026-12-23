/-
Manifolds modelled on complete spaces are Baire spaces.
-/
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Baire spaces and charts

A space with charts in a Baire space is a Baire space, so a Banach manifold is one.

## Main results

* `FurtherNotions.baireSpace_of_chartedSpace`: the Baire property is local.
-/

open Set Topology

namespace FurtherNotions

/-- A space that has charts in a Baire space is a Baire space. -/
theorem baireSpace_of_chartedSpace (H M : Type*) [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] [BaireSpace H] : BaireSpace M := by
  refine ⟨fun f ho hd => dense_iff_inter_open.2 fun U hU ⟨x, hx⟩ => ?_⟩
  have : BaireSpace (chartAt H x).source := (chartAt H x).isOpenEmbedding_restrict.baireSpace
  obtain ⟨y, hy, h⟩ := (dense_iInter_of_isOpen_nat
    (f := fun n => ((↑) : (chartAt H x).source → M) ⁻¹' f n)
    (fun n => (ho n).preimage continuous_subtype_val)
    fun n => (hd n).preimage (chartAt H x).open_source.isOpenMap_subtype_val).inter_open_nonempty
    _ (hU.preimage continuous_subtype_val) ⟨⟨x, mem_chart_source H x⟩, hx⟩
  exact ⟨y, hy, mem_iInter.2 fun n => mem_iInter.1 h n⟩

end FurtherNotions
