/-
Common orbits of two flows that are equal near their graphs.
-/
import Canon.Lemmas.FloerAnalysis.INV.PointsJoined
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.Sides

/-!
# Common orbits

Two flows are equal on an open set that contains both graphs of one of them.  The points of the
surface between the graphs whose orbits stay in this set form an open set, and their orbits are
orbits of both flows.

## Main results

* `FurtherProofs.TautFoliation.IsFlowCollar.isOpen_setOf_forall_mem`
* `FurtherProofs.TautFoliation.IsFlowCollar.eq_of_forall_mem`: the common orbits.
-/

noncomputable section

open Set Filter Function Topology
open Canon (LinearZeroFlow ClosedOrientedManifold)
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation.IsFlowCollar

variable {M : ClosedOrientedManifold 3} {H H' : LinearZeroFlow M} {U : Set M.carrier}
  {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
  {C C' : X × ℝ → M.carrier}

/-- **The lines that stay in a neighbourhood of the two graphs** form an open set. -/
theorem isOpen_setOf_forall_mem [CompactSpace X] (hC : IsFlowCollar E H C)
    (hH : H.HasBranchesToExtrema) (hU : IsOpen U) (hl : H.lowGraph ⊆ U) (hh : H.highGraph ⊆ U) :
    IsOpen {z | ∀ t, C (z, t) ∈ U} := by
  have hK : IsCompact (range fun z : X => C (z, 0)) :=
    isCompact_range (hC.continuous.comp (continuous_id.prodMk continuous_const))
  have hd : ∀ z : X, C (z, 0) ∉ H.lowGraph ∧ C (z, 0) ∉ H.highGraph := fun z =>
    hC.mem_range_iff.1 (mem_range_self _)
  obtain ⟨R, hR⟩ := LinearZeroFlow.exists_time_mapsTo_lowGraph hH hU hl hK
    (disjoint_left.2 (by rintro _ ⟨z, rfl⟩; exact (hd z).2))
  obtain ⟨R', hR'⟩ := LinearZeroFlow.exists_time_mapsTo_highGraph hH hU hh hK
    (disjoint_left.2 (by rintro _ ⟨z, rfl⟩; exact (hd z).1))
  have h : {z | ∀ t, C (z, t) ∈ U} = {z | ∀ t ∈ Icc (-R) R', C (z, t) ∈ U} := by
    refine Set.ext fun z => ⟨fun h t _ => h t, fun h t => ?_⟩
    by_cases h1 : t < -R
    · simpa [hC.flow_eq] using hR (-t) (by linarith) ⟨z, rfl⟩
    by_cases h2 : R' < t
    · simpa [hC.flow_eq] using hR' t h2.le ⟨z, rfl⟩
    exact h t ⟨not_lt.1 h1, not_lt.1 h2⟩
  rw [h]
  exact isOpen_iff_mem_nhds.2 fun z hz => isCompact_Icc.eventually_forall_of_forall_eventually
    fun t ht => hC.continuous.continuousAt.eventually_mem (hU.mem_nhds (hz t ht))

/-- **Common orbits**: a line along which the fields agree is an orbit of both flows. -/
theorem eq_of_forall_mem (hC : IsFlowCollar E H C) (hC' : IsFlowCollar E H' C')
    (hf : EqOn H'.field H.field U) {z : X} (h0 : C' (z, 0) = C (z, 0)) (hz : ∀ t, C (z, t) ∈ U)
    (t : ℝ) : C' (z, t) = C (z, t) := by
  rw [← hC.flow_eq, ← hC'.flow_eq, h0]
  exact H.isFlow.eq_of_forall_eq H'.isFlow H'.contMDiff_field
    (fun t => by rw [hC.flow_eq]; exact hf (hz t)) t

end FurtherProofs.TautFoliation.IsFlowCollar

end
