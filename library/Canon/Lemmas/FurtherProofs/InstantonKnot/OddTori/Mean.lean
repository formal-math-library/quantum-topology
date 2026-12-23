/-
The covariant derivative bounds test sections if it does so for a measure below the volume.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.FarGap

/-!
# A gap for a measure is a gap

On a closed connected manifold a function differs from a constant by at most its derivative in `L²`.
So if the covariant derivative of a connection bounds test sections in `L²` for a measure which is
at most a multiple of the volume, then it does so for the volume.  The constant does not depend on
the connection or on the measure.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.exists_eLpNorm_sub_const_le`: functions.
* `FurtherProofs.InstantonKnot.MetricFrame.exists_hasGap_of_measure`: the bound.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [ConnectedSpace M] {n : ℕ}

/-- **Functions on closed connected manifolds** differ from constants by at most their
derivatives. -/
theorem exists_eLpNorm_sub_const_le (T : MetricFrame I M n) :
    ∃ C : ℝ≥0, ∀ u : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ u → ∃ c : ℝ, eLpNorm (fun x => u x - c) 2 T.volume ≤
      C * eLpNorm ((MetricBundle.trivial T ℝ).gradient u) 2 T.volume := by
  set F := MetricBundle.trivial T ℝ
  have hc {u : M → ℝ} (hu : F.IsSmooth u) (c : ℝ) :
      F.IsSmooth (fun x => u x - c) ∧ F.gradient (fun x => u x - c) = F.gradient u := by
    have h1 : F.IsSmooth fun _ => c := MetricBundle.isSmooth_trivial.2 contMDiff_const
    refine ⟨hu.sub h1, funext fun x => PiLp.ext fun i => ?_⟩
    refine (MetricBundle.deriv_sub (hu.isDiffAt x) (h1.isDiffAt x)).trans ?_
    rw [MetricBundle.deriv_trivial i fun _ => c, frameDeriv, mfderiv_const]
    exact sub_zero _
  have hfin : T.volume univ ≠ (∞ : ℝ≥0∞) := isCompact_univ.measure_lt_top.ne
  have h0 : T.volume.real univ ≠ 0 :=
    (ENNReal.toReal_pos (isOpen_univ.measure_pos _ univ_nonempty).ne' hfin).ne'
  have : IsFiniteMeasure T.volume := ⟨hfin.lt_top⟩
  have h1 := MetricBundle.isBoundedCutoff_of_hasCompactSupport T (θ := fun _ => 1) contMDiff_const
    (HasCompactSupport.of_compactSpace _)
  set B : F.jets →L[ℝ] ℝ :=
    innerSL ℝ (indicatorConstLp 2 MeasurableSet.univ hfin (1 : ℝ)) ∘L F.jetValue
  have hB (J : F.jets) (w : M → ℝ) (hJ : F.IsJet J.1 w) : B J = ∫ x, w x ∂T.volume := by
    refine (L2.inner_indicatorConstLp_one (𝕜 := ℝ) MeasurableSet.univ hfin (F.jetValue J)).trans ?_
    rw [setIntegral_univ]
    exact integral_congr_ae hJ.fst_ae_eq
  obtain ⟨C, hC⟩ := F.exists_norm_le h1 (HasCompactSupport.of_compactSpace _) B (fun J => by
    rw [MetricBundle.jetSmul_eq_self h1 (S := univ) (fun _ _ => Eventually.of_forall fun _ => rfl)
      (MetricBundle.mem_supportedJets.2 (ae_of_all _ fun x hx => absurd (mem_univ x) hx))]
    exact le_add_of_nonneg_right (norm_nonneg _)) fun J w hw hw0 hJ => by
      obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
      have h2 (x : M) : w x = w x₀ := by
        have h3 := hc hw.isSmooth (w x₀)
        have h4 := (h3.1.isClopen_norm_sq_eq (h3.2.trans hw0) 0).eq_univ ⟨x₀, by simp⟩
        have h5 : x ∈ {x | ‖w x - w x₀‖ ^ 2 = 0} := h4 ▸ mem_univ x
        simpa [sub_eq_zero] using h5
      rw [hB J w hw, integral_congr_ae (ae_of_all _ h2), integral_const, smul_eq_mul] at hJ
      exact funext fun x => (h2 x).trans ((mul_eq_zero.1 hJ).resolve_left h0)
  refine ⟨C, fun u hu => ⟨(T.volume.real univ)⁻¹ * ∫ x, u x ∂T.volume, ?_⟩⟩
  have hu' := hc (MetricBundle.isSmooth_trivial.2 hu) ((T.volume.real univ)⁻¹ * ∫ x, u x ∂T.volume)
  obtain ⟨J, hJ⟩ := hu'.1.exists_isJet (HasCompactSupport.of_compactSpace _)
  have h2 : B J = 0 := by
    rw [hB J _ hJ, integral_sub (hu.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const _), integral_const, smul_eq_mul,
      mul_inv_cancel_left₀ h0, sub_self]
  have h3 := hC J
  rw [h2, norm_zero, add_zero] at h3
  rw [← hu'.2, ← eLpNorm_congr_ae hJ.fst_ae_eq, ← eLpNorm_congr_ae hJ.snd_ae_eq, ← Lp.enorm_def,
    ← Lp.enorm_def, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal h3

/-- **A gap for a measure** which is at most a multiple of the volume is a gap. -/
theorem exists_hasGap_of_measure (T : MetricFrame I M n) (C₀ : ℝ≥0) {κ : ℝ≥0} (hκ : κ ≠ 0) :
    ∃ D : ℝ≥0, ∀ (F : QuaternionBundle T) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (μ : Measure M)
      (C : ℝ≥0), (∀ x i, (A x i).re = 0) → μ ≤ (C₀ : ℝ≥0∞) • T.volume → κ ≤ μ univ →
      (∀ φ, F.IsTest φ → eLpNorm φ 2 μ ≤ C * eLpNorm (F.covForm A φ) 2 T.volume) →
        F.HasGap A (D * (1 + C)) := by
  obtain ⟨D, hD⟩ := T.exists_eLpNorm_sub_const_le
  have hfin : T.volume univ ≠ (∞ : ℝ≥0∞) := isCompact_univ.measure_lt_top.ne
  -- constants in the two norms
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, T.volume univ ^ (1 / 2 : ℝ) ≤ K * (κ : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
    have h1 : (κ : ℝ≥0∞) ^ (1 / 2 : ℝ) ≠ 0 := by simp [hκ]
    refine ⟨(T.volume univ ^ (1 / 2 : ℝ) / (κ : ℝ≥0∞) ^ (1 / 2 : ℝ)).toNNReal, le_of_eq ?_⟩
    rw [ENNReal.coe_toNNReal, ENNReal.div_mul_cancel h1 (by simp)]
    exact ENNReal.div_ne_top (by simp [hfin]) h1
  have hc {μ : Measure M} (hμ : κ ≤ μ univ) (c : ℝ) :
      eLpNorm (fun _ : M => c) 2 T.volume ≤ K * eLpNorm (fun _ : M => c) 2 μ := by
    rw [eLpNorm_const' _ two_ne_zero ENNReal.ofNat_ne_top,
      eLpNorm_const' _ two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat, mul_left_comm]
    gcongr
    exact hK.trans (by gcongr)
  have hS {μ : Measure M} (hμ : μ ≤ (C₀ : ℝ≥0∞) • T.volume) (u : M → ℝ) :
      eLpNorm u 2 μ ≤ (C₀ ^ (1 / 2 : ℝ) : ℝ≥0) * eLpNorm u 2 T.volume := by
    refine (eLpNorm_mono_measure _ hμ).trans ((eLpNorm_smul_measure_le _ _ _ _).trans ?_)
    rw [ENNReal.coe_rpow_of_nonneg _ (by norm_num), smul_eq_mul]
    simp
  refine ⟨D + K * (C₀ ^ (1 / 2 : ℝ) * D + 1), fun F A μ C hA hμ hμκ hC φ hφ => ?_⟩
  obtain ⟨f, hf, hfφ, hfd, hlim⟩ := hφ.isSmooth.exists_seq_tendsto_norm
    fun i x => F.abs_inner_deriv_le φ (hA x i)
  set X := eLpNorm (F.covForm A φ) 2 T.volume
  have h1 (m : ℕ) : eLpNorm ((MetricBundle.trivial T ℝ).gradient (f m)) 2 T.volume ≤ X := by
    refine eLpNorm_mono fun x => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have h3 := hfd m i x
    rw [abs_norm] at h3
    rw [MetricBundle.gradient_apply, MetricBundle.deriv_trivial]
    exact h3
  have h2 (m : ℕ) : eLpNorm (f m) 2 T.volume ≤
      ((D + K * (C₀ ^ (1 / 2 : ℝ) * D + 1)) * (1 + C) : ℝ≥0) * X := by
    obtain ⟨c, hc'⟩ := hD (f m) (hf m)
    have h3 := hc'.trans (mul_le_mul' le_rfl (h1 m))
    have hm (ν : Measure M) : AEStronglyMeasurable (f m) ν := (hf m).continuous.aestronglyMeasurable
    have h4 : eLpNorm (fun _ : M => c) 2 μ ≤
        C * X + (C₀ ^ (1 / 2 : ℝ) : ℝ≥0) * (D * X) := by
      have h5 := eLpNorm_sub_le (hm μ) ((hm μ).sub (aestronglyMeasurable_const (b := c)))
        (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      refine le_trans (le_of_eq ?_) (h5.trans (add_le_add ((eLpNorm_mono fun x => hfφ m x).trans
        (hC φ hφ)) ((hS hμ _).trans (mul_le_mul' le_rfl h3))))
      congr 1
      ext x
      simp
    have h6 := eLpNorm_add_le ((hm T.volume).sub (aestronglyMeasurable_const (b := c)))
      (aestronglyMeasurable_const (b := c)) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    rw [sub_add_cancel] at h6
    refine (h6.trans (add_le_add h3 ((hc hμκ c).trans (mul_le_mul' le_rfl h4)))).trans ?_
    set S := C₀ ^ (1 / 2 : ℝ)
    refine (le_self_add (b := D * C * X + K * S * D * C * X + K * X)).trans_eq ?_
    push_cast
    ring
  rw [← eLpNorm_norm]
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun m => (hf m).continuous.aestronglyMeasurable) _
    (ae_of_all _ hlim)).trans ?_
  exact liminf_le_of_le (by isBoundedDefault) fun b hb => hb.exists.elim fun m hm => hm.trans (h2 m)

end FurtherProofs.InstantonKnot.MetricFrame
