import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.Proofs.ConnectedHandles.BandCopy

/-!
# Exact band copies

The band of a bordism in its double carries the height of the bordism itself, continued by the
function of the double outside: this is again a Morse function with that band.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_exact`: the function.
-/

noncomputable section

open Set Function Filter Canon BordismB FurtherProofs.DInvariant.BordismB

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

variable {m : ℕ} {M N : BordismB.ClosedOrientedManifold m} {W : BordismB M N}
  {f : W.carrier → ℝ} {b δ : ℝ} {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X] [IsManifold (𝓡 (m + 1)) ∞ X]
  {j : W.carrier → X} {g : X → ℝ} {O : Set X}

/-- **The exact band.**  Continued by the old function, the height of the bordism is a Morse
function of the double with the same band. -/
theorem exists_exact (hB : IsBandCopy W f b j g O) (hh : IsCollaredHeight W f δ)
    (hfs : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hfn : ∀ x, Canon.IsCriticalPoint (𝓡∂ (m + 1)) f x →
      Canon.IsNondegenerateCriticalPoint (𝓡∂ (m + 1)) f x)
    (hb : 0 < b) :
    ∃ g' : X → ℝ, IsMorseFunction (𝓡 (m + 1)) g' ∧
      HandleCalculus.IsHeightBand (m + 1) g' O b (1 - b) ∧ (∀ z ∉ O, g' =ᶠ[𝓝 z] g) ∧
      ∀ w, f w ∈ Icc b (1 - b) → g' ∘ j =ᶠ[𝓝 w] f := by
  classical
  set g' : X → ℝ := fun z => if h : ∃ w, f w ∈ Ioo b (1 - b) ∧ j w = z then f h.choose else g z
  have hint : ∀ {w}, f w ∈ Icc b (1 - b) → (𝓡∂ (m + 1)).IsInteriorPoint w := fun hw =>
    hh.isInteriorPoint ⟨hb.trans_le hw.1, by linarith [hw.2]⟩
  have hin : ∀ w, f w ∈ Ioo b (1 - b) → g' (j w) = f w := fun w hw => by
    have h : ∃ v, f v ∈ Ioo b (1 - b) ∧ j v = j w := ⟨w, hw, rfl⟩
    simp only [g', dif_pos h]
    rw [hB.injective h.choose_spec.2]
  have hoff : ∀ z ∉ O, g' z = g z := fun z hz =>
    dif_neg fun ⟨w, hw, e⟩ => hz (hB.eq_image ▸ ⟨w, hw, e⟩)
  have hclosed : IsClosed (j '' {w | f w ∈ Icc b (1 - b)}) :=
    ((isClosed_Icc.preimage hfs.continuous).isCompact.image hB.continuous).isClosed
  have hclO : closure O ⊆ j '' {w | f w ∈ Icc b (1 - b)} :=
    closure_minimal (hB.eq_image ▸ image_mono fun w hw => Ioo_subset_Icc_self hw) hclosed
  -- outside the band nothing changes
  have hout : ∀ z ∉ O, g' =ᶠ[𝓝 z] g := fun z hz => by
    by_cases hzc : z ∈ closure O
    · obtain ⟨w, hw, rfl⟩ := hclO hzc
      have hends : f w = b ∨ f w = 1 - b := by
        by_contra! h
        exact hz (hB.eq_image ▸ ⟨w, ⟨hw.1.lt_of_ne h.1.symm, hw.2.lt_of_ne h.2⟩, rfl⟩)
      have hl := hB.isLocalDiffeomorphAt w (hint hw)
      have h1 : Tendsto hl.localInverse (𝓝 (j w)) (𝓝 w) := by
        have := hl.localInverse_contMDiffAt.continuousAt.tendsto
        rwa [hl.localInverse_left_inv hl.localInverse_mem_target] at this
      filter_upwards [h1.eventually (hB.eventuallyEq w hends),
        hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source] with y hy hys
      have e := hl.localInverse_right_inv hys
      by_cases hyO : y ∈ O
      · obtain ⟨v, hv, rfl⟩ := hB.eq_image.subset hyO
        rw [hin v hv]
        have ev : hl.localInverse (j v) = v := hB.injective e
        simp only [comp_apply, ev] at hy
        exact hy.symm
      · exact hoff y hyO
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hzc] with y hy
      exact hoff y fun h => hy (subset_closure h)
  have hj : ∀ w, f w ∈ Icc b (1 - b) → g' ∘ j =ᶠ[𝓝 w] f := fun w hw => by
    by_cases hw' : f w ∈ Ioo b (1 - b)
    · filter_upwards [(isOpen_Ioo.preimage hfs.continuous).mem_nhds hw'] with v hv using hin v hv
    · have hends : f w = b ∨ f w = 1 - b := by
        by_contra! h
        exact hw' ⟨hw.1.lt_of_ne h.1.symm, hw.2.lt_of_ne h.2⟩
      have hwO : j w ∉ O := fun h => by
        obtain ⟨v, hv, e⟩ := hB.eq_image.subset h
        exact hw' (hB.injective e ▸ hv)
      filter_upwards [(hout _ hwO).comp_tendsto hB.continuous.continuousAt,
        hB.eventuallyEq w hends] with v h1 h2
      exact h1.trans h2
  -- in the band it is the height read through the copy
  have hback : ∀ w, f w ∈ Ioo b (1 - b) → ∃ hl : IsLocalDiffeomorphAt (𝓡∂ (m + 1))
      (𝓡 (m + 1)) ∞ j w, g' =ᶠ[𝓝 (j w)] f ∘ hl.localInverse := fun w hw => by
    have hl := hB.isLocalDiffeomorphAt w (hint (Ioo_subset_Icc_self hw))
    refine ⟨hl, ?_⟩
    have h1 : Tendsto hl.localInverse (𝓝 (j w)) (𝓝 w) := by
      have := hl.localInverse_contMDiffAt.continuousAt.tendsto
      rwa [hl.localInverse_left_inv hl.localInverse_mem_target] at this
    filter_upwards [h1.eventually ((isOpen_Ioo.preimage hfs.continuous).mem_nhds hw),
      hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source] with y hy hys
    conv_lhs => rw [← hl.localInverse_right_inv hys]
    exact hin _ hy
  have hg's : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ g' := fun z => by
    by_cases hz : z ∈ O
    · obtain ⟨w, hw, rfl⟩ := hB.eq_image.subset hz
      obtain ⟨hl, e⟩ := hback w hw
      exact (hfs.contMDiffAt.comp _ hl.localInverse_contMDiffAt).congr_of_eventuallyEq e
    · exact hB.isMorse.1.contMDiffAt.congr_of_eventuallyEq (hout z hz)
  refine ⟨g', ⟨hg's, fun z hz => ?_⟩, ⟨hB.isBand.isOpen, hB.isBand.isPreconnected, hB.isBand.lt,
    fun z hz => ?_, fun z hz hzO => ?_, fun z hz hzO hc => ?_, ?_, ?_⟩, hout, hj⟩
  · by_cases hzO : z ∈ O
    · obtain ⟨w, hw, rfl⟩ := hB.eq_image.subset hzO
      obtain ⟨hl, e⟩ := hback w hw
      have hwc : Canon.IsCriticalPoint (𝓡∂ (m + 1)) f w := by
        refine (Manifold.isCriticalPoint_congr_of_eventuallyEq
          (hj w (Ioo_subset_Icc_self hw))).1 ?_
        exact (SmallFacts.isCriticalPoint_comp_isLocalDiffeomorphAt_iff hl
          (hg's.mdifferentiable (by simp) _)).2 hz
      refine IsNondegenerateCriticalPoint.congr_of_eventuallyEq ?_ e
      exact IsNondegenerateCriticalPoint.comp_isLocalDiffeomorphAt
        hl.localInverse_isLocalDiffeomorphAt
        (by rw [hl.localInverse_left_inv hl.localInverse_mem_target]; exact hfn w hwc)
    · exact (hB.isMorse.2 z
        ((isCriticalPoint_iff_of_eventuallyEq (hout z hzO)).1 hz)).congr_of_eventuallyEq
        (hout z hzO)
  · obtain ⟨w, hw, rfl⟩ := hB.eq_image.subset hz
    rwa [hin w hw]
  · rw [hoff z hzO]
    exact hB.isBand.eq_or_eq z hz hzO
  · exact hB.isBand.not_critical z hz hzO
      ((isCriticalPoint_iff_of_eventuallyEq (hout z hzO)).1 hc)
  · obtain ⟨z, hz, e⟩ := hB.isBand.exists_eq_low
    have hzO : z ∉ O := fun h => (hB.isBand.mem_Ioo z h).1.ne' e
    exact ⟨z, hz, (hoff z hzO).trans e⟩
  · obtain ⟨z, hz, e⟩ := hB.isBand.exists_eq_high
    have hzO : z ∉ O := fun h => (hB.isBand.mem_Ioo z h).2.ne e
    exact ⟨z, hz, (hoff z hzO).trans e⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite
