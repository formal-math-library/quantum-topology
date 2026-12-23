/-
Flows that are equal near their graphs share the surface between the graphs.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.Sides

/-!
# A common surface for two flows

Two flows with the same zeros which are equal near the two graphs of one of them have the same
graphs.  A surface low enough in the collar of one flow is crossed once by the orbits of the other,
so both have collars over this surface which agree below it.

## Main results

* `FurtherProofs.TautFoliation.lowGraph_eq_of_eqOn`, `highGraph_eq_of_eqOn`.
* `FurtherProofs.TautFoliation.IsFlowCollar.exists_shared`.
-/

noncomputable section

open Set Filter Function Topology
open Canon (LinearZeroFlow ClosedOrientedManifold)
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

variable {M : ClosedOrientedManifold 3} {H H' : LinearZeroFlow M} {U : Set M.carrier}

/-- An orbit in the lower graph along which the fields are equal is one of both flows. -/
theorem flow_eq_of_mem_lowGraph (hl : H.lowGraph ⊆ U) (hf : EqOn H'.field H.field U)
    {x : M.carrier} (hx : x ∈ H.lowGraph) (t : ℝ) : H'.flow t x = H.flow t x :=
  H.isFlow.eq_of_forall_eq H'.isFlow H'.contMDiff_field
    (fun t => hf (hl ((H.flow_mem_lowGraph_iff t).2 hx))) t

/-- Flows with the same zeros which are equal near the lower graph of one have the same lower
graph. -/
theorem lowGraph_eq_of_eqOn (hz : H'.zeros = H.zeros) (hU : IsOpen U) (hl : H.lowGraph ⊆ U)
    (hf : EqOn H'.field H.field U) : H'.lowGraph = H.lowGraph := by
  have hs : H.lowGraph ⊆ H'.lowGraph := fun x hx => by
    refine hx.imp (fun h => hz ▸ h) fun ⟨q, hq, h⟩ => ⟨q, hz ▸ hq, ?_⟩
    simpa only [flow_eq_of_mem_lowGraph hl hf hx] using h
  refine Subset.antisymm ?_ hs
  rintro x (hx | ⟨q, hq, h⟩)
  · exact .inl (hz ▸ hx)
  rw [hz] at hq
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (h.eventually (hU.mem_nhds (hl (mem_lowGraph_of_mem_zeros hq le_rfl))))
  have hy : H'.flow (T + 1) x ∈ H.lowGraph := by
    refine .inr ⟨q, hq, Tendsto.congr' ?_ ((H'.tendsto_atTop_flow_iff (T + 1)).2 h)⟩
    filter_upwards [eventually_ge_atTop 0] with t ht
    refine (H'.isFlow.eqOn_of_forall_eq H.isFlow H.contMDiff_field (x := H'.flow (T + 1) x)
      (a := -1) (b := t + 1) ⟨by linarith, by linarith⟩ (fun u hu => ?_)
      ⟨by linarith, by linarith⟩).symm
    rw [← H'.isFlow.map_add]
    exact (hf (hT _ (by linarith [hu.1]))).symm
  have h' := flow_eq_of_mem_lowGraph hl hf hy (-(T + 1))
  rw [H'.isFlow.neg_apply] at h'
  exact h' ▸ (H.flow_mem_lowGraph_iff _).2 hy

/-- Flows with the same zeros which are equal near the upper graph of one have the same upper
graph. -/
theorem highGraph_eq_of_eqOn (hz : H'.zeros = H.zeros) (hU : IsOpen U) (hh : H.highGraph ⊆ U)
    (hf : EqOn H'.field H.field U) : H'.highGraph = H.highGraph := by
  rw [← H.lowGraph_reverse, ← H'.lowGraph_reverse]
  refine lowGraph_eq_of_eqOn (funext fun i => ?_) hU (H.lowGraph_reverse.trans_subset hh)
    fun x hx => congrArg Neg.neg (hf hx)
  simp only [LinearZeroFlow.reverse, hz]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] {C : X × ℝ → M.carrier}

namespace IsFlowCollar

/-- The collar with the surface moved along the flow. -/
theorem shift (hC : IsFlowCollar E H C) (s : ℝ) : IsFlowCollar E H fun z => C (z.1, s + z.2) := by
  have h : (fun z : X × ℝ => C (z.1, s + z.2)) = H.isFlow.timeDiffeo s ∘ C :=
    funext fun z => (hC.flow_collar z.1 z.2 s).symm
  refine ⟨h ▸ (H.isFlow.timeDiffeo s).isLocalDiffeomorph_diffeomorph_comp_iff.2
      hC.isLocalDiffeomorph,
    h ▸ (H.isFlow.timeDiffeo s).injective.comp hC.injective, ?_, fun p r t => ?_⟩
  · rw [← hC.range_eq]
    refine subset_antisymm (range_subset_iff.2 fun z => mem_range_self _) ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨(z.1, z.2 - s), congrArg (fun t => C (z.1, t)) (add_sub_cancel s z.2)⟩
  · rw [hC.flow_collar]
    exact congrArg (fun t => C (p, t)) (by ring)

variable [CompactSpace X]

/-- **Two flows that are equal near their graphs share the surface between the graphs**, and
everything below it. -/
theorem exists_shared (hC : IsFlowCollar E H C) (hH : H.HasBranchesToExtrema)
    (hz : H'.zeros = H.zeros) (hU : IsOpen U) (hl : H.lowGraph ⊆ U) (hh : H.highGraph ⊆ U)
    (hf : EqOn H'.field H.field U) :
    ∃ C₁ C₂ : X × ℝ → M.carrier, IsFlowCollar E H C₁ ∧ IsFlowCollar E H' C₂ ∧
      ∀ z, ∀ t ≤ 0, C₁ (z, t) = C₂ (z, t) := by
  obtain ⟨R, hR⟩ := LinearZeroFlow.exists_time_mapsTo_lowGraph hH hU hl
    (isCompact_range (hC.continuous.comp (continuous_id.prodMk continuous_const :
      Continuous fun z : X => (z, (0 : ℝ)))))
    (disjoint_left.2 (by
      rintro _ ⟨p, rfl⟩
      exact (hC.mem_range_iff.1 (mem_range_self _)).2))
  have hC₁ := hC.shift (-R - 1)
  set C₁ : X × ℝ → M.carrier := fun z => C (z.1, -R - 1 + z.2)
  have hlow : ∀ z, ∀ t < 1, C₁ (z, t) ∈ U := fun z t ht => by
    have h := hR (R + 1 - t) (by linarith) ⟨z, rfl⟩
    rw [comp_apply, hC.flow_eq, show -(R + 1 - t) = -R - 1 + t by ring] at h
    exact h
  let C₂ : X × ℝ → M.carrier := fun z => H'.flow z.2 (C₁ (z.1, 0))
  have heq : ∀ z, ∀ t < 1, C₂ (z, t) = C₁ (z, t) := fun z t ht => by
    have h := H.isFlow.eqOn_of_forall_eq H'.isFlow H'.contMDiff_field (x := C₁ (z, 0))
      (a := -|t| - 1) (b := 1) ⟨by linarith [abs_nonneg t], one_pos⟩
      (fun u hu => hf (by rw [hC₁.flow_eq]; exact hlow z u hu.2)) ⟨by linarith [neg_abs_le t], ht⟩
    exact h.trans (hC₁.flow_eq z t)
  have hflow : ∀ p s t, H'.flow t (C₂ (p, s)) = C₂ (p, t + s) := fun p s t =>
    (H'.isFlow.map_add t s _).symm
  refine ⟨C₁, C₂, hC₁, ⟨fun z => ?_, fun z z' h => ?_, ?_, hflow⟩,
    fun z t ht => (heq z t (by linarith)).symm⟩
  · have h : C₂ =ᶠ[𝓝 z] H'.flow z.2 ∘ H.flow (-z.2) ∘ C₁ := by
      filter_upwards [continuous_snd.continuousAt.eventually_lt continuousAt_const
        (show z.2 < z.2 + 1 by linarith)] with w hw
      rw [comp_apply, comp_apply, hC₁.flow_collar, ← heq _ _ (by linarith), hflow,
        add_neg_cancel_left]
    exact (((hC₁.isLocalDiffeomorph z).comp (𝓡 3) _
      (H.isFlow.isLocalDiffeomorph_time (-z.2) _)).comp (𝓡 3) _
        (H'.isFlow.isLocalDiffeomorph_time z.2 _)).congr_of_eventuallyEq h
  · have h' := congrArg (H'.flow (-max z.2 z'.2)) h
    rw [hflow, hflow, heq _ _ (by linarith [le_max_left z.2 z'.2]),
      heq _ _ (by linarith [le_max_right z.2 z'.2])] at h'
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hC₁.injective h')
    exact Prod.ext h1 (add_left_cancel h2)
  · have hl' := lowGraph_eq_of_eqOn hz hU hl hf
    have hh' := highGraph_eq_of_eqOn hz hU hh hf
    refine subset_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨z, rfl⟩
      have h := hC₁.mem_range_iff.1 (mem_range_self (z.1, 0))
      rw [← hl', ← hh'] at h
      exact fun hm => hm.elim (fun h' => h.1 ((H'.flow_mem_lowGraph_iff z.2).1 h'))
        fun h' => h.2 ((H'.flow_mem_highGraph_iff z.2).1 h')
    · obtain ⟨p, hp, h⟩ :=
        LinearZeroFlow.exists_tendsto_atBot_of_notMem_highGraph fun h => hx (.inr h)
      have hpl : p ∈ (partAbove H C₁)ᶜ := by
        rw [hC₁.compl_partAbove hH]
        rw [hz] at hp
        exact .inl (hp.elim (fun h => mem_lowGraph_of_mem_zeros h zero_le_one)
          fun h => mem_lowGraph_of_mem_zeros h le_rfl)
      obtain ⟨t, ht⟩ :=
        (h.eventually ((hC₁.isClosed_partAbove hH).isOpen_compl.mem_nhds hpl)).exists
      rw [← mem_compl_iff, hC₁.compl_partAbove hH, ← hl'] at ht
      obtain ⟨⟨q, s⟩, ⟨-, hs⟩, e⟩ := ht.resolve_left fun h =>
        hx (.inl ((H'.flow_mem_lowGraph_iff t).1 h))
      refine ⟨(q, -t + s), ?_⟩
      rw [← hflow, heq q s (lt_trans hs one_pos), e, H'.isFlow.neg_apply]

end IsFlowCollar

end FurtherProofs.TautFoliation

end
