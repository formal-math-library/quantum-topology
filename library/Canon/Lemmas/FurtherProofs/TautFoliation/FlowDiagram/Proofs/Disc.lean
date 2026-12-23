/-
Discs that are swept by the orbits which end at a zero of a flow.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.Sides
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

/-!
# Discs of orbits

The orbits through a circle of feet which come uniformly from one point sweep an embedded disc.

## Main results

* `FurtherProofs.TautFoliation.IsFlowCollar.exists_disc`.
-/

noncomputable section

open Set Filter Function Topology Metric
open Canon (LinearZeroFlow ClosedOrientedManifold)
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

variable {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] {C : X × ℝ → M.carrier}

/-- **Orbits which come uniformly from one point sweep a disc** below the surface, which meets the
part above exactly along its boundary. -/
theorem IsFlowCollar.exists_disc (hC : IsFlowCollar E H C) (hH : H.HasBranchesToExtrema)
    {q : M.carrier} (hq : q ∈ H.lowGraph) {γ : Circle → X} (hγ : Continuous γ) (hi : Injective γ)
    (hlim : ∀ U ∈ 𝓝 q, ∀ᶠ t in atBot, ∀ u, C (γ u, t) ∈ U) :
    ∃ F : closedBall (0 : ℂ) 1 → M.carrier, IsEmbedding F ∧ range F ⊆ partBelow H C ∧
      (∀ z : closedBall (0 : ℂ) 1, F z ∈ partAbove H C ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = C (γ u, 0) := by
  let G : ℂ → M.carrier := fun z => C (γ (Circle.exp (Complex.arg z)), Real.log ‖z‖)
  have hG0 : ∀ z : ℂ, z ≠ 0 → update G 0 q z = G z := fun z hz => update_of_ne hz _ _
  have hpolar : ∀ z : ℂ, (‖z‖ : ℂ) * Circle.exp (Complex.arg z) = z := fun z => by
    rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  have hqr : q ∉ range C := fun h => (hC.mem_range_iff.1 h).1 hq
  have hcont : Continuous (update G 0 q) := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    rcases eq_or_ne z 0 with rfl | hz
    · refine continuousAt_update_same.2 fun U hU => ?_
      have h := (Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_nhdsNE_zero (E := ℂ))).eventually
        (hlim U hU)
      exact h.mono fun z hz => hz _
    · refine (continuousAt_update_of_ne hz).2 ?_
      have hu : ContinuousAt (fun z => Circle.exp (Complex.arg z)) z := by
        refine IsInducing.subtypeVal.continuousAt_iff.2 ?_
        refine ContinuousAt.congr (f := fun z : ℂ => z / ‖z‖) (continuousAt_id.div
          (Complex.continuous_ofReal.comp continuous_norm).continuousAt (by simpa using hz)) ?_
        filter_upwards [isOpen_ne.mem_nhds hz] with w hw
        have hw' : (‖w‖ : ℂ) ≠ 0 := by simpa using hw
        exact (div_eq_iff hw').2 ((mul_comm _ _).trans (hpolar w)).symm
      exact hC.continuous.continuousAt.comp ((hγ.continuousAt.comp hu).prodMk
        (continuous_norm.continuousAt.log (by simpa using hz)))
  have hinj : Injective (update G 0 q) := fun z w h => by
    rcases eq_or_ne z 0 with rfl | hz <;> rcases eq_or_ne w 0 with rfl | hw
    · rfl
    · rw [update_self, hG0 w hw] at h
      exact absurd (h ▸ mem_range_self _) hqr
    · rw [update_self, hG0 z hz] at h
      exact absurd (h ▸ mem_range_self _) hqr
    · rw [hG0 z hz, hG0 w hw] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hC.injective h)
      rw [← hpolar z, ← hpolar w, hi h1, Real.log_injOn_pos (norm_pos_iff.2 hz)
        (norm_pos_iff.2 hw) h2]
  refine ⟨fun z => update G 0 q z, ((hcont.comp continuous_subtype_val).isClosedEmbedding
    (hinj.comp Subtype.val_injective)).isEmbedding, ?_, fun z => ?_, fun z u hz => ?_⟩
  · rintro _ ⟨z, rfl⟩
    rcases eq_or_ne (z : ℂ) 0 with hz | hz
    · simp only [hz, update_self]
      exact .inl hq
    · simp only [hG0 _ hz]
      exact (hC.mem_partBelow_iff _ _).2 (Real.log_nonpos (norm_nonneg _)
        (mem_closedBall_zero_iff.1 z.2))
  · rcases eq_or_ne (z : ℂ) 0 with hz | hz
    · simp only [hz, update_self, norm_zero, zero_ne_one, iff_false]
      rintro (h | ⟨w, -, rfl⟩)
      · exact disjoint_left.1 (LinearZeroFlow.disjoint_lowGraph_highGraph hH) hq h
      · exact hqr (mem_range_self w)
    · simp only [hG0 _ hz]
      rw [hC.mem_partAbove_iff, Real.log_nonneg_iff (norm_pos_iff.2 hz)]
      exact ⟨fun h => (mem_closedBall_zero_iff.1 z.2).antisymm h, fun h => h.ge⟩
  · have h1 : ‖(z : ℂ)‖ = 1 := hz ▸ Circle.norm_coe u
    have h0 : (z : ℂ) ≠ 0 := norm_ne_zero_iff.1 (h1.trans_ne one_ne_zero)
    simp only [hG0 _ h0, G, h1, Real.log_one]
    have := hpolar z
    rw [h1, Complex.ofReal_one, one_mul, hz] at this
    rw [hz, Subtype.ext this]

end FurtherProofs.TautFoliation

end
