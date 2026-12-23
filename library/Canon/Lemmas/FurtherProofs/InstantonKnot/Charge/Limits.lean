/-
The charges of connections with the same limits at the ends up to gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Degree
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Ends
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt

/-!
# Charges with the same limits differ by integers

Let a gauge transformation of the ends turn the limits of a connection into those of another one.
Extend it to a section over the whole manifold.  The difference of the charges is the number of the
zeros of this section, with signs.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.integral_chargeDensity_sub_eq_sum`: the difference
  of the charges as a number of zeros.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_int_charge_eq`: it is an integer.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory Module

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {A B : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {v w : M → ℍ[ℝ]} {τ : M → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [T2Space M] in
/-- The transform of a connection at a point depends on the gauge transformation near the point. -/
theorem gaugeTransform_congr {x : M} (h : v =ᶠ[𝓝 x] w) :
    F.gaugeTransform v A x = F.gaugeTransform w A x := by
  ext i : 1
  rw [gaugeTransform_apply, gaugeTransform_apply, h.self_of_nhds,
    MetricBundle.deriv_congr_of_eventuallyEq h]

/-- **The difference of the charges as a number of zeros.**  The section `w` is a gauge
transformation off a compact set, and turns the limits of `A` into those of `B`. -/
theorem integral_chargeDensity_sub_eq_sum (hE : finrank ℝ E = 4)
    (hτ : PropertyP.IsExhaustion T.frame τ) (hA : F.IsConnection A) (hB : F.IsConnection B)
    (hw : F.IsSmooth w) (hr : ∀ x, F.IsRegularAt w x) (hfin : {x | w x = 0}.Finite) {L : Set M}
    (hL : IsCompact L) (hwL : ∀ x ∉ L, ‖w x‖ = 1)
    (h2 : MemLp (fun x => B x - F.gaugeTransform w A x) 2 (T.volume.restrict Lᶜ))
    (h4 : MemLp (fun x => B x - F.gaugeTransform w A x) 4 (T.volume.restrict Lᶜ))
    (hEA : F.HasBoundedEnergy τ A) (hEB : F.HasBoundedEnergy τ B)
    (hi : Integrable (fun x => F.chargeDensity B x - F.chargeDensity A x) T.volume) :
    ∫ x, (F.chargeDensity B x - F.chargeDensity A x) ∂T.volume =
      2 * Real.pi ^ 2 * ∑ p ∈ hfin.toFinset,
        (SignType.sign (PropertyP.quaternionBasis.det fun l => F.deriv l w p) : ℝ) := by
  obtain ⟨C, hC, hCL, hiC, hs⟩ := exists_isConnection_charge_sub hE hA hw hr hfin hL hwL
  have hLo : ∀ x ∉ L, ∀ᶠ y in 𝓝 x, y ∉ L := fun x hx => hL.isClosed.isOpen_compl.mem_nhds hx
  -- off the compact set the connection is the transform by `w`
  have hCw : ∀ x ∉ L, C x = F.gaugeTransform w A x := fun x hx => by
    refine (hCL x hx).trans (gaugeTransform_congr ?_)
    filter_upwards [hLo x hx] with z hz
    rw [hwL z hz, inv_one, one_smul]
  have hCE : F.HasBoundedEnergy τ C := hEA.congr hτ.contMDiff.continuous hL fun x hx => by
    have h := energyDensity_gaugeTransform (hA.1.isDiffAt x) (hw.isSmoothAt x)
      (norm_ne_zero_iff.1 ((hwL x hx).trans_ne one_ne_zero))
    rw [← h]
    simp only [energyDensity, curvature_congr ((hLo x hx).mono hCw)]
  have hm : ∀ p, MemLp (fun x => B x - F.gaugeTransform w A x) p (T.volume.restrict Lᶜ) →
      MemLp (fun x => B x - C x) p T.volume := fun p hp => by
    have h1 := ((memLp_indicator_iff_restrict hL.measurableSet).2
      ((hB.1.sub hC.1).memLp_restrict p hL)).add
      ((memLp_indicator_iff_restrict hL.measurableSet.compl).2 hp)
    refine h1.ae_eq (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ L
    · simp [hx]
    · simp [hx, hCw x hx]
  have h0 := integral_chargeDensity_sub_eq_zero_of_memLp hτ hC hB (hm 2 h2) (hm 4 h4) hCE hEB
    ((hi.sub hiC).congr (ae_of_all _ fun x => sub_sub_sub_cancel_right _ _ _))
  rw [← hs, ← sub_eq_zero, ← integral_sub hi hiC, ← h0]
  exact integral_congr_ae (ae_of_all _ fun x => sub_sub_sub_cancel_right _ _ _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [T2Space M] in
/-- A section which is smooth off a compact set agrees with a smooth one off a larger one. -/
theorem exists_isSmooth_eq (hτ : PropertyP.IsExhaustion T.frame τ) {L : Set M} (hL : IsCompact L)
    (hv : ∀ x ∉ L, F.IsSmoothAt v x) :
    ∃ (u : M → ℍ[ℝ]) (K : Set M), F.IsSmooth u ∧ IsCompact K ∧ L ⊆ K ∧ ∀ x ∉ K, u x = v x := by
  obtain ⟨R, hR⟩ := (hL.image hτ.contMDiff.continuous).bddAbove
  have hLR : ∀ x ∈ L, τ x < R + 1 := fun x hx =>
    (hR (mem_image_of_mem τ hx)).trans_lt (lt_add_one R)
  refine ⟨fun x => (1 - PropertyP.stepCutoff (R + 1) (τ x)) • v x, {x | τ x ≤ R + 1 + 1},
    MetricBundle.isSmooth_iff.2 fun x => ?_, hτ.isCompact_le _,
    fun x hx => (hLR x hx).le.trans (lt_add_one _).le, fun x hx => ?_⟩
  · by_cases hx : x ∈ L
    · refine (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Iio.preimage hτ.contMDiff.continuous).mem_nhds (hLR x hx)] with y hy
      simp only [PropertyP.stepCutoff_eq_one (le_of_lt hy), sub_self, zero_smul, Pi.zero_apply]
    · exact (hv x hx).smul ((hτ.isBoundedCutoff_one_sub_step (R + 1)).contMDiff x)
  · simp only [PropertyP.stepCutoff_eq_zero (le_of_lt (not_le.1 hx)), sub_zero, one_smul]

omit [BoundarylessManifold I M] in
/-- **Charges with the same limits differ by integers.**  The section `v` is a gauge transformation
off a compact set, and turns the limits of `A` into those of `B`. -/
theorem exists_int_charge_eq [I.Boundaryless] (hE : finrank ℝ E = 4)
    (hτ : PropertyP.IsExhaustion T.frame τ) (hA : F.IsConnection A) (hB : F.IsConnection B)
    (hv : F.IsSmooth v) {K : Set M} (hK : IsCompact K) (hvK : ∀ x ∉ K, ‖v x‖ = 1)
    (h2 : MemLp (fun x => B x - F.gaugeTransform v A x) 2 (T.volume.restrict Kᶜ))
    (h4 : MemLp (fun x => B x - F.gaugeTransform v A x) 4 (T.volume.restrict Kᶜ))
    (hEA : F.HasBoundedEnergy τ A) (hEB : F.HasBoundedEnergy τ B)
    (hiA : Integrable (F.chargeDensity A) T.volume)
    (hiB : Integrable (F.chargeDensity B) T.volume) :
    ∃ k : ℤ, F.charge B = F.charge A + k := by
  obtain ⟨w, L, hw, hL, hwL, hr, hfin⟩ := F.exists_isRegularAt hE hv hK fun x hx =>
    norm_ne_zero_iff.1 ((hvK x hx).trans_ne one_ne_zero)
  have hS := hL.union hK
  have hwv : ∀ x ∉ L ∪ K, w x = v x := fun x hx => (hwL x fun h => hx (.inl h)).1
  have hm : ∀ p, MemLp (fun x => B x - F.gaugeTransform v A x) p (T.volume.restrict Kᶜ) →
      MemLp (fun x => B x - F.gaugeTransform w A x) p (T.volume.restrict (L ∪ K)ᶜ) :=
        fun p hp => by
    refine (hp.mono_measure (Measure.restrict_mono_set _
      (compl_subset_compl.2 subset_union_right))).ae_eq ?_
    filter_upwards [ae_restrict_mem hS.measurableSet.compl] with x hx
    have h1 : w =ᶠ[𝓝 x] v := by
      filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hx] with y hy using hwv y hy
    rw [gaugeTransform_congr h1]
  have h := integral_chargeDensity_sub_eq_sum hE hτ hA hB hw hr hfin hS
    (fun x hx => by rw [hwv x hx, hvK x fun h => hx (.inr h)]) (hm 2 h2) (hm 4 h4) hEA hEB
    (hiB.sub hiA)
  refine ⟨∑ p ∈ hfin.toFinset, SignType.sign (PropertyP.quaternionBasis.det fun l => F.deriv l w p),
    ?_⟩
  rw [integral_sub hiB hiA] at h
  rw [charge, charge, sub_eq_iff_eq_add'.1 h]
  push_cast
  field_simp

end FurtherProofs.InstantonKnot.QuaternionBundle
