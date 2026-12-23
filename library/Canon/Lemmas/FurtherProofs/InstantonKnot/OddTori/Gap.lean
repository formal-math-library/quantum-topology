/-
A gap for connections with little curvature along odd tori.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.GaugeDirection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.EndIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.FrameCoordinates
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Mean
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.Speed

/-!
# A gap from odd tori

Let tori sweep out an open set of a closed connected manifold, and let a bundle be odd over them.
If a connection has little curvature along most of the tori, then its covariant derivative bounds
test sections in `L²`.  The constant does not depend on the connection or on the bundle.

## Main results

* `FurtherProofs.InstantonKnot.exists_hasGap_of_weight`: with a weight for the tori.
* `FurtherProofs.InstantonKnot.exists_hasGap_of_isOddTorus`.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {n : ℕ}

/-- Covariant derivatives along a compact part of a map. -/
private theorem exists_norm_covAlong_le (T : MetricFrame I M n) {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {φ : P → M} (hφ : ContMDiff 𝓘(ℝ, P) I ∞ φ) {L : Set P} (hL : IsCompact L)
    (v : P) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : QuaternionBundle T) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ])
      (f : M → ℍ[ℝ]), ∀ z ∈ L, ‖F.covAlong A f φ z v‖ ≤ C * ‖F.covForm A f (φ z)‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_mfderiv_eq_sum T hφ hL
  refine ⟨n * (C * ‖v‖), by positivity, fun F A f z hz => ?_⟩
  obtain ⟨c, hc, hcC⟩ := hC z hz v
  rw [QuaternionBundle.covAlong, hc, T.value_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
    (C * ‖v‖ * ‖F.covForm A f (φ z)‖) fun i _ => ?_).trans_eq (by simp [mul_assoc]))
  rw [T.coeff_sum_smul, norm_smul]
  exact mul_le_mul (hcC i) (PiLp.norm_apply_le _ i) (norm_nonneg _) (by positivity)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [MeasureSpace W]
  [BorelSpace W] [Measure.IsAddHaarMeasure (volume : Measure W)] {Φ : W × (ℝ × ℝ) → M}

/-- Most of the tori have little curvature. -/
private theorem exists_small {K : W × (ℝ × ℝ) → ℝ} (hK : Continuous K) (hK0 : ∀ p, 0 ≤ K p)
    {D : Set W} (hD : IsCompact D) {ρ : W → ℝ} (hρ : Continuous ρ) (hρ0 : ∀ w, 0 ≤ ρ w) {κ : ℝ}
    (h : ∫ p in D ×ˢ Icc 0 1, ρ p.1 * K p ≤ κ) :
    ∃ G ⊆ D, MeasurableSet G ∧ (∫ w in D, ρ w) - κ ≤ ∫ w in G, ρ w ∧
      ∀ w ∈ G, ∫ z in Icc 0 1, K (w, z) ≤ 1 := by
  set J : W → ℝ := fun w => ∫ z in Icc 0 1, K (w, z)
  have hJ : Continuous J :=
    continuous_parametric_integral_of_continuous (f := fun w z => K (w, z)) hK isCompact_Icc
  have hJ0 (w : W) : 0 ≤ J w := integral_nonneg fun z => hK0 (w, z)
  have hJm : MeasurableSet {w | J w ≤ 1} := measurableSet_le hJ.measurable measurable_const
  have hi {f : W → ℝ} (hf : Continuous f) : IntegrableOn f D :=
    hf.continuousOn.integrableOn_compact hD
  refine ⟨D ∩ {w | J w ≤ 1}, inter_subset_left, hD.measurableSet.inter hJm, ?_, fun w hw => hw.2⟩
  have h1 : ∫ p in D ×ˢ Icc 0 1, ρ p.1 * K p = ∫ w in D, ρ w * J w := by
    have hc : Continuous fun p : W × (ℝ × ℝ) => ρ p.1 * K p := by fun_prop
    refine (setIntegral_prod _ (hc.continuousOn.integrableOn_compact
      (hD.prod isCompact_Icc))).trans ?_
    simp only [J, integral_const_mul]
  rw [h1] at h
  have h2 : ∫ w in D \ {w | J w ≤ 1}, ρ w ≤ ∫ w in D, ρ w * J w :=
    (setIntegral_mono_on ((hi hρ).mono_set sdiff_subset) ((hi (hρ.mul hJ)).mono_set sdiff_subset)
      (hD.measurableSet.diff hJm) fun w hw =>
        le_mul_of_one_le_right (hρ0 w) (not_le.1 hw.2).le).trans
      (setIntegral_mono_set (hi (hρ.mul hJ)) (ae_of_all _ fun w => mul_nonneg (hρ0 w) (hJ0 w))
        sdiff_subset.eventuallyLE)
  rw [← integral_inter_add_sdiff hJm (hi hρ)]
  linarith

omit [T2Space M] in
/-- Integrals over a family of tori. -/
private theorem lintegral_map_eq (hΦ : Continuous Φ) {u : M → ℝ} (hu : Continuous u) {G : Set W} :
    ∫⁻ x, ‖u x‖ₑ ^ 2 ∂(volume.restrict (G ×ˢ Icc 0 1)).map Φ =
      ∫⁻ w in G, ENNReal.ofReal (∫ z in Icc 0 1, u (Φ (w, z)) ^ 2) := by
  have h1 : Measurable fun x => ‖u x‖ₑ ^ 2 := (hu.measurable.enorm).pow_const 2
  rw [lintegral_map h1 hΦ.measurable]
  refine (setLIntegral_prod _ (h1.comp hΦ.measurable).aemeasurable).trans ?_
  refine lintegral_congr fun w => ?_
  rw [ofReal_integral_eq_lintegral_ofReal]
  · refine lintegral_congr fun z => ?_
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← Real.norm_eq_abs, ofReal_norm]
    rfl
  · exact (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc
  · exact ae_of_all _ fun z => sq_nonneg _

/-- **A gap from odd tori** with a weight `ρ`: the constant does not depend on the connection or on
the bundle. -/
theorem exists_hasGap_of_weight [CompactSpace M] [ConnectedSpace M]
    (T : MetricFrame I M n) (hΦ : ContMDiff 𝓘(ℝ, W × (ℝ × ℝ)) I ∞ Φ)
    (hd : finrank ℝ W + 2 = finrank ℝ E) {D : Set W} (hD : IsCompact D)
    (hΦD : ∀ p ∈ D ×ˢ Icc 0 1, Function.Injective (mfderiv 𝓘(ℝ, W × (ℝ × ℝ)) I Φ p)) {ρ : W → ℝ}
    (hρ : Continuous ρ) (hρ0 : ∀ w, 0 ≤ ρ w) {κ : ℝ} (hκ : κ < ∫ w in D, ρ w) :
    ∃ C : ℝ≥0, ∀ (F : QuaternionBundle T) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]),
      F.IsConnection A → (∀ w ∈ D, F.IsOddTorus fun z => Φ (w, z)) →
      ∫ p in D ×ˢ Icc 0 1, ρ p.1 * ‖F.curvatureAlong A Φ p (0, (1, 0)) (0, (0, 1))‖ ≤ κ →
        F.HasGap A C := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod _ _).IsAddHaarMeasure
  have : (volume : Measure (W × (ℝ × ℝ))).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod _ _).IsAddHaarMeasure
  have hDQ : IsCompact (D ×ˢ Icc (0 : ℝ × ℝ) 1) := hD.prod isCompact_Icc
  obtain ⟨C₀, -, hC₀⟩ := exists_map_restrict_le T hΦ (by simp [hd]) hDQ hΦD
  obtain ⟨B, hB0, hB⟩ := exists_norm_covAlong_le T hΦ hDQ (0, (1, 0))
  obtain ⟨B', hB'0, hB'⟩ := exists_norm_covAlong_le T hΦ hDQ (0, (0, 1))
  obtain ⟨S, hS, hSD⟩ : ∃ S > 0, ∀ w ∈ D, ρ w ≤ S := by
    obtain ⟨S, hS⟩ := hD.exists_bound_of_continuousOn hρ.continuousOn
    exact ⟨max S 1, by positivity, fun w hw =>
      ((le_abs_self _).trans (hS w hw)).trans (le_max_left _ _)⟩
  obtain ⟨C, hC⟩ := T.exists_hasGap_of_measure C₀ (κ := (((∫ w in D, ρ w) - κ) / S).toNNReal)
    (by simpa using div_pos (sub_pos.2 hκ) hS)
  let R : ℝ≥0 := NNReal.sqrt ((2 * (B ^ 2 + B' ^ 2)).toNNReal * C₀)
  refine ⟨C * (1 + R), fun F A hA hF hFκ => ?_⟩
  obtain ⟨G, hGD, hGm, hG, hG1⟩ := exists_small (F.continuous_norm_curvatureAlong hA hΦ _ _)
    (fun _ => norm_nonneg _) hD hρ hρ0 hFκ
  replace hG : ((∫ w in D, ρ w) - κ) / S ≤ volume.real G := by
    have hGt : volume G ≠ ⊤ := ((measure_mono hGD).trans_lt hD.measure_lt_top).ne
    refine (div_le_iff₀ hS).2 (hG.trans ((setIntegral_mono_on
      ((hρ.continuousOn.integrableOn_compact hD).mono_set hGD) (integrableOn_const hGt) hGm
        fun w hw => hSD w (hGD hw)).trans_eq ?_))
    rw [setIntegral_const, smul_eq_mul]
  have hμ : (volume.restrict (G ×ˢ Icc 0 1)).map Φ ≤ (C₀ : ℝ≥0∞) • T.volume :=
    (Measure.map_mono (Measure.restrict_mono (prod_mono hGD le_rfl) le_rfl)
      hΦ.continuous.measurable).trans hC₀
  refine hC F A ((volume.restrict (G ×ˢ Icc 0 1)).map Φ) R hA.2 hμ ?_ fun φ hφ => ?_
  · rw [Measure.map_apply hΦ.continuous.measurable MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, volume_unitSquare,
      mul_one]
    exact ENNReal.ofReal_le_of_le_toReal hG
  have hu : Continuous fun x => ‖φ x‖ := hφ.isSmooth.continuous_norm
  have hv : Continuous fun x => ‖F.covForm A φ x‖ :=
    (hA.covForm hφ.isSmooth hφ.re_eq_zero).1.continuous_norm
  have h1 (w : W) (hw : w ∈ G) : ∫ z in Icc 0 1, ‖φ (Φ (w, z))‖ ^ 2 ≤
      2 * (B ^ 2 + B' ^ 2) * ∫ z in Icc 0 1, ‖F.covForm A φ (Φ (w, z))‖ ^ 2 := by
    have hg (z : ℝ × ℝ) : HasFDerivAt (fun z => (w, z)) (.inr ℝ W (ℝ × ℝ)) z :=
      hasFDerivAt_prodMk_right w z
    have hd (z : ℝ × ℝ) : MDifferentiableAt 𝓘(ℝ, W × (ℝ × ℝ)) I Φ (w, z) :=
      hΦ.mdifferentiableAt (by simp)
    have h2 (z v v' : ℝ × ℝ) : F.curvatureAlong A (fun z => Φ (w, z)) z v v' =
        F.curvatureAlong A Φ (w, z) (0, v) (0, v') := by
      refine (F.curvatureAlong_comp (hd z) (hg z).differentiableAt v v').trans ?_
      rw [(hg z).fderiv]
      rfl
    have h3 (z v : ℝ × ℝ) : F.covAlong A φ (fun z => Φ (w, z)) z v =
        F.covAlong A φ Φ (w, z) (0, v) := by
      refine (F.covAlong_comp (hd z) (hg z).differentiableAt v).trans ?_
      rw [(hg z).fderiv]
      rfl
    have h4 := (hF w (hGD hw)).integral_norm_sq_le hA (by simpa only [h2] using hG1 w hw)
      hφ.isSmooth hφ.re_eq_zero
    simp only [h3] at h4
    have hi {g : ℝ × ℝ → ℝ} (hg : Continuous g) : IntegrableOn g (Icc 0 1) :=
      hg.continuousOn.integrableOn_compact isCompact_Icc
    have hc (v : W × (ℝ × ℝ)) : Continuous fun z => ‖F.covAlong A φ Φ (w, z) v‖ ^ 2 :=
      ((F.continuous_norm_covAlong hA hΦ hφ.isSmooth v).comp (Continuous.prodMk_right w)).pow 2
    have hc' : Continuous fun z => ‖F.covForm A φ (Φ (w, z))‖ ^ 2 :=
      (hv.comp (hΦ.continuous.comp (Continuous.prodMk_right w))).pow 2
    refine h4.trans ?_
    rw [mul_assoc, ← integral_const_mul (B ^ 2 + B' ^ 2)]
    refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (hi ((hc _).add (hc _)))
      (hi (continuous_const.mul hc')) measurableSet_Icc fun z hz => ?_) zero_le_two
    have h5 := pow_le_pow_left₀ (norm_nonneg _) (hB F A φ (w, z) ⟨hGD hw, hz⟩) 2
    have h6 := pow_le_pow_left₀ (norm_nonneg _) (hB' F A φ (w, z) ⟨hGD hw, hz⟩) 2
    rw [mul_pow] at h5 h6
    exact (add_le_add h5 h6).trans_eq (add_mul _ _ _).symm
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [mul_pow, eLpNorm_two_sq, eLpNorm_two_sq, ← ENNReal.coe_pow, NNReal.sq_sqrt, ENNReal.coe_mul,
    mul_assoc]
  have h2 := lintegral_map_eq hΦ.continuous hu (G := G)
  have h3 := lintegral_map_eq hΦ.continuous hv (G := G)
  simp only [enorm_norm] at h2 h3
  rw [h2]
  calc ∫⁻ w in G, ENNReal.ofReal (∫ z in Icc 0 1, ‖φ (Φ (w, z))‖ ^ 2)
      ≤ ∫⁻ w in G, ENNReal.ofReal (2 * (B ^ 2 + B' ^ 2)) *
          ENNReal.ofReal (∫ z in Icc 0 1, ‖F.covForm A φ (Φ (w, z))‖ ^ 2) :=
        setLIntegral_mono' hGm fun w hw => by
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (h1 w hw)
    _ = ENNReal.ofReal (2 * (B ^ 2 + B' ^ 2)) *
          ∫⁻ x, ‖F.covForm A φ x‖ₑ ^ 2 ∂(volume.restrict (G ×ˢ Icc 0 1)).map Φ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h3]
    _ ≤ _ := by
        refine mul_le_mul' le_rfl ((lintegral_mono' hμ le_rfl).trans_eq ?_)
        rw [lintegral_smul_measure, smul_eq_mul]

/-- **A gap from odd tori**: the constant does not depend on the connection or on the bundle. -/
theorem exists_hasGap_of_isOddTorus [CompactSpace M] [ConnectedSpace M]
    (T : MetricFrame I M n) (hΦ : ContMDiff 𝓘(ℝ, W × (ℝ × ℝ)) I ∞ Φ)
    (hd : finrank ℝ W + 2 = finrank ℝ E) {D : Set W} (hD : IsCompact D)
    (hΦD : ∀ p ∈ D ×ˢ Icc 0 1, Function.Injective (mfderiv 𝓘(ℝ, W × (ℝ × ℝ)) I Φ p)) {κ : ℝ}
    (hκ : κ < volume.real D) : ∃ C : ℝ≥0, ∀ (F : QuaternionBundle T)
      (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]), F.IsConnection A →
      (∀ w ∈ D, F.IsOddTorus fun z => Φ (w, z)) →
      ∫ p in D ×ˢ Icc 0 1, ‖F.curvatureAlong A Φ p (0, (1, 0)) (0, (0, 1))‖ ≤ κ → F.HasGap A C := by
  simpa only [one_mul] using exists_hasGap_of_weight T hΦ hd hD hΦD (ρ := fun _ => 1)
    continuous_const (fun _ => zero_le_one) (by simpa using hκ)

end FurtherProofs.InstantonKnot
