/-
Gauge transformations on a long neck which nearly preserve a connection of the slices.
-/
import Canon.Lemmas.Analysis.ShortArc
import Canon.Lemmas.FloerAnalysis.LP.PlaneDensity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Morrey
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NeckSign
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SliceSeparation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Gauge transformations on a neck

Let a connection on a closed manifold have no parallel functions, and let a gauge transformation of
a cylinder over the manifold, of any length, nearly preserve it in square mean.  Then each slice of
the gauge transformation is near a locally constant function with the values `1` and `-1`, and this
is the same one for all slices.

## Main results

* `FurtherProofs.PropertyP.exists_norm_le_of_eLpNorm_le`: functions with bounded derivatives which
  are small in square mean are small.
* `FurtherProofs.PropertyP.exists_sign_eLpNorm_sub_le`: gauge transformations of a slice.
* `FurtherProofs.PropertyP.exists_eLpNorm_sub_le_of_defect`: gauge transformations of a neck.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [CompactSpace N]
  {ι : Type*} [Fintype ι] {f : ι → (x : N) → TangentSpace I x}

/-- **Functions with bounded derivatives** on a closed manifold are small if they are small in
square mean. -/
theorem exists_norm_le_of_eLpNorm_le (hf : IsLocalFrameOn I E ∞ f univ) (K : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ g : N → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g →
      (∀ i y, ‖frameDeriv f i g y‖ ≤ K) → eLpNorm g 2 (frameVolume f) ≤ δ → ∀ y, ‖g y‖ ≤ ε := by
  have := isLocallyFiniteMeasure_frameVolume hf
  have := isOpenPosMeasure_frameVolume hf
  set μ := frameVolume f
  have : IsFiniteMeasure μ := ⟨isCompact_univ.measure_lt_top⟩
  set p : ℝ≥0∞ := ((finrank ℝ E + 2 : ℕ) : ℝ≥0∞)
  have hε8 : 0 < ENNReal.ofReal (ε / 4) := ENNReal.ofReal_pos.2 (by positivity)
  choose W hW hWg using fun x => InstantonKnot.exists_nhds_enorm_sub_le (V := ℍ[ℝ]) hf x (p := p)
    (Nat.one_lt_cast.2 (by omega)) (Nat.cast_lt.2 (by omega)) (ENNReal.natCast_ne_top _)
    univ_mem (memLp_const (μ := μ) (p := p) (∑ _ : ι, K)).eLpNorm_ne_top hε8
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover W hW
  set v := t.inf fun x => μ (W x)
  have hv : 0 < v := (Finset.lt_inf_iff ENNReal.zero_lt_top).2 fun x _ =>
    Measure.measure_pos_of_mem_nhds μ (hW x)
  set c := (ENNReal.ofReal (ε / 2) ^ (2 : ℝ) * v) ^ (2 : ℝ)⁻¹
  have hc : 0 < c := ENNReal.rpow_pos_of_nonneg (ENNReal.mul_pos (ENNReal.rpow_pos_of_nonneg
    (ENNReal.ofReal_pos.2 (by positivity)) zero_le_two).ne' hv.ne') (by positivity)
  obtain ⟨δ, hδ, hδc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
  refine ⟨δ, ENNReal.coe_pos.1 hδ, fun g hg hK hgδ y => ?_⟩
  by_contra! hy
  refine (hgδ.trans_lt hδc).not_ge ?_
  obtain ⟨x, hx, hyx⟩ : ∃ x ∈ t, y ∈ W x := by
    have h1 : y ∈ ⋃ x ∈ t, W x := ht ▸ mem_univ y
    simpa using h1
  have h1 : ∀ z ∈ W x, ‖g z - g x‖ ≤ ε / 4 := fun z hz => by
    have h2 := hWg x g (fun z _ => hg z) ?_ z hz
    · rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    · rw [Measure.restrict_univ]
      refine eLpNorm_mono fun z => ?_
      have h3 : ‖WithLp.toLp 2 fun i => frameDeriv f i g z‖ ≤ ∑ i, ‖frameDeriv f i g z‖ := by
        refine abs_le_of_sq_le_sq' ?_ (Finset.sum_nonneg fun _ _ => norm_nonneg _) |>.2
        rw [PiLp.norm_sq_eq_of_L2]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _
      exact (h3.trans (Finset.sum_le_sum fun i _ => hK i z)).trans (le_abs_self _)
  have h2 : ∀ z ∈ W x, ENNReal.ofReal (ε / 2) ≤ ‖g z‖ₑ := fun z hz => by
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 := norm_sub_norm_le (g y) (g z)
    have h4 := norm_sub_le_norm_sub_add_norm_sub (g y) (g x) (g z)
    rw [norm_sub_rev (g x)] at h4
    linarith [h1 z hz, h1 y hyx]
  have h3 := mul_meas_ge_le_pow_eLpNorm' μ two_ne_zero ENNReal.ofNat_ne_top
    hg.continuous.aestronglyMeasurable (ENNReal.ofReal (ε / 2))
  rw [ENNReal.toReal_ofNat] at h3
  exact (ENNReal.rpow_inv_le_iff two_pos).2
    ((mul_le_mul' le_rfl ((Finset.inf_le hx).trans (measure_mono h2))).trans h3)

variable [T2Space N] {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]} {x : ι → N → ℍ[ℝ]}

/-- **Gauge transformations which nearly preserve a connection** without parallel functions are
close to a locally constant function with the values `1` and `-1`. -/
theorem exists_sign_eLpNorm_sub_le (hf : IsLocalFrameOn I E ∞ f univ) (ht : IsTwist f q)
    (hx : IsConnection I q x)
    (h0 : ∀ h : N → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ h → (∀ y, (h y).re = 0) → IsTwisted q h →
      (∀ i y, covDeriv f x h i y = 0) → h = 0) {η : ℝ≥0} (hη : 0 < η) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ v ∈ gaugeGroup I q,
      (∀ i, eLpNorm (defect f x x v i) 2 (frameVolume f) ≤ ε) →
        ∃ s : N → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s ∧ (∀ i y, frameDeriv f i s y = 0) ∧
          (∀ y, s y = 1 ∨ s y = -1) ∧ eLpNorm (v - s) 2 (frameVolume f) ≤ η := by
  have := isLocallyFiniteMeasure_frameVolume hf
  have := isOpenPosMeasure_frameVolume hf
  set μ := frameVolume f with hμ
  have : IsFiniteMeasure μ := ⟨isCompact_univ.measure_lt_top⟩
  by_contra! h
  choose v hv hvd hvs using fun n : ℕ => h (1 / ((n : ℝ≥0) + 1)) (by positivity)
  set L : ι → N → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun i y => (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (x i y) -
    ContinuousLinearMap.mul ℝ ℍ[ℝ] (x i y) with hLdef
  have hL : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ (L i) := fun i =>
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.contDiff.contMDiff.comp (hx i).1).sub
      ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contDiff.contMDiff.comp (hx i).1)
  have hdef : ∀ (g : N → ℍ[ℝ]) i y, defect f x x g i y = frameDeriv f i g y - L i y (g y) :=
    fun g i y => by
      simp only [defect, hLdef, sub_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.mul_apply']
      abel
  obtain ⟨φ, w, hφ, hw, hwd, hlim⟩ := exists_subseq_tendsto_of_frameDeriv hf hL
    (fun n => (hv n).1) (fun n y => ((hv n).2.1 y).le) fun i => by
      have h1 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) :=
        ENNReal.tendsto_coe.2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
        fun n => (eLpNorm_congr_ae (ae_of_all _ fun y => ?_)).trans_le (hvd n i)
      exact (hdef _ _ _).symm
  have hwx : ∀ i y, defect f x x w i y = 0 := fun i y => by rw [hdef, hwd, sub_self]
  have hw1 : ∀ y, ‖w y‖ = 1 := congrFun ((Continuous.ae_eq_iff_eq μ
    hw.continuous.norm continuous_const).1 <| hlim.mono fun y hy =>
      tendsto_nhds_unique hy.norm (tendsto_const_nhds.congr fun n => ((hv (φ n)).2.1 y).symm))
  have hwq : ∀ γ y, w (γ • y) * q γ = q γ * w y := fun γ => congrFun
    ((Continuous.ae_eq_iff_eq μ ((hw.continuous.comp (ht.contMDiff_smul γ).continuous).mul
      continuous_const) (continuous_const.mul hw.continuous)).1 <| by
        filter_upwards [hlim, (ht.measurePreserving γ).quasiMeasurePreserving.ae hlim] with y hy hγ
        exact tendsto_nhds_unique (hγ.mul_const _) ((hy.const_mul _).congr fun n =>
          ((hv (φ n)).2.2 γ y).symm))
  have him : (fun y => (w y).im) = 0 := by
    refine h0 _ (imaginaryPart.contDiff.comp_contMDiff hw) (fun y => re_im _)
      (IsTwisted.im ht.ne_zero fun γ y => ?_) fun i y => ?_
    · rw [← hwq, mul_assoc, mul_inv_cancel₀ (ht.ne_zero γ), mul_one]
    · rw [covDeriv_im_eq (hw.mdifferentiableAt (by simp)), hwx]
      rfl
  have hre : ∀ y, w y = ((w y).re : ℍ[ℝ]) := fun y => by
    have h1 : (w y).im = 0 := congrFun him y
    conv_lhs => rw [← Quaternion.re_add_im (w y), h1, add_zero]
  have hws : ∀ y, w y = 1 ∨ w y = -1 := fun y => by
    have h1 := hw1 y
    rw [hre, Quaternion.norm_coe] at h1
    refine (eq_or_eq_neg_of_abs_eq h1).imp (fun h => ?_) fun h => ?_ <;> rw [hre, h] <;> simp
  have hw0 : ∀ i y, frameDeriv f i w y = 0 := fun i y => by
    have h1 := hwx i y
    rwa [defect, hre y, ← Quaternion.coe_commutes, add_sub_cancel_right] at h1
  have hto : Tendsto (fun n => eLpNorm (v (φ n) - w) 2 μ) atTop (𝓝 0) := by
    refine FloerAnalysis.LP.tendsto_eLpNorm_zero_of_dominated two_ne_zero ENNReal.ofNat_ne_top
      (g := fun _ : N => (2 : ℝ)) (fun n => ((hv _).1.continuous.sub
        hw.continuous).aestronglyMeasurable) (memLp_const _) (fun n => ae_of_all _ fun y => ?_) ?_
    · refine (norm_sub_le _ _).trans ?_
      rw [(hv _).2.1, hw1, Real.norm_eq_abs, abs_two]
      norm_num
    · filter_upwards [hlim] with y hy
      simpa using hy.sub_const (w y)
  obtain ⟨n, hn⟩ := (hto.eventually_lt_const (ENNReal.coe_pos.2 hη)).exists
  exact (hvs (φ n) w hw hw0 hws).not_gt hn


/-- The square of the norm in the mean. -/
private theorem eLpNorm_two_sq {α W : Type*} [MeasurableSpace α] [NormedAddCommGroup W]
    {μ : Measure α} (g : α → W) : eLpNorm g 2 μ ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := g) (μ := μ) (p := 2) two_ne_zero

/-- **Some slice of a function** is at most as large as the function. -/
theorem exists_eLpNorm_slice_le {α W : Type*} [MeasurableSpace α] [NormedAddCommGroup W]
    {μ : Measure α} [SFinite μ] {F : ℝ × α → W} {c : ℝ}
    (hF : AEStronglyMeasurable F ((volume.restrict (Icc c (c + 1))).prod μ)) :
    ∃ t ∈ Icc c (c + 1), eLpNorm (fun y => F (t, y)) 2 μ ≤
      eLpNorm F 2 ((volume.restrict (Icc c (c + 1))).prod μ) := by
  obtain ⟨t, ht, h⟩ := exists_le_setLAverage (μ := volume) (s := Icc c (c + 1)) (by simp) (by simp)
    (hF.enorm.pow_const 2).lintegral_prod_right'
  refine ⟨t, ht, ?_⟩
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, eLpNorm_two_sq, eLpNorm_two_sq,
    lintegral_prod _ (hF.enorm.pow_const 2)]
  rwa [setLAverage_eq, Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one, div_one] at h

/-- **The change in time** in square mean. -/
theorem eLpNorm_sub_le_of_deriv {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {v : ℝ × α → ℍ[ℝ]} {F : ℝ × α → ℝ} {a b s t : ℝ}
    (hv : ∀ r ∈ Icc a b, ∀ y, ContDiffAt ℝ 1 (fun r => v (r, y)) r)
    (hF : ∀ r ∈ Icc a b, ∀ y, ‖deriv (fun r => v (r, y)) r‖ ≤ F (r, y))
    (hFm : AEStronglyMeasurable F ((volume.restrict (Icc a b)).prod μ)) (has : a ≤ s) (hst : s ≤ t)
    (htb : t ≤ b) (hst1 : t ≤ s + 1) :
    eLpNorm (fun y => v (t, y) - v (s, y)) 2 μ ≤
      eLpNorm F 2 ((volume.restrict (Icc a b)).prod μ) := by
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, eLpNorm_two_sq, eLpNorm_two_sq,
    lintegral_prod_symm _ (hFm.enorm.pow_const 2)]
  refine lintegral_mono fun y => ?_
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc has htb
  have h1 := enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc (f := fun r => v (r, y))
    (fun r hr => (hv r (hsub hr) y).contDiffWithinAt) hst
  refine (pow_le_pow_left' h1 2).trans ((Analysis.ShortArc.sq_lintegral_le _
    (stronglyMeasurable_deriv _).enorm.aemeasurable).trans ?_)
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  refine (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (by linarith))).trans ?_
  refine (lintegral_mono_set hsub).trans (setLIntegral_mono' measurableSet_Icc fun r hr => ?_)
  gcongr
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((hF r hr y).trans (le_abs_self _))

/-- **Gauge transformations of a neck which nearly preserve a connection** without parallel
functions hardly depend on the time. -/
theorem exists_eLpNorm_sub_le_of_defect (hf : IsLocalFrameOn I E ∞ f univ) (ht : IsTwist f q)
    (hx : IsConnection I q x)
    (h0 : ∀ h : N → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ h → (∀ y, (h y).re = 0) → IsTwisted q h →
      (∀ i y, covDeriv f x h i y = 0) → h = 0) {η : ℝ≥0} (hη : 0 < η) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ (v : ℝ × N → ℍ[ℝ]) (F : ℝ × N → ℝ) (a b : ℝ), a + 1 ≤ b →
      (∀ t ∈ Icc a b, (fun y => v (t, y)) ∈ gaugeGroup I q ∧ ∀ y,
        ContDiffAt ℝ 1 (fun r => v (r, y)) t ∧ ‖deriv (fun r => v (r, y)) t‖ ≤ F (t, y) ∧
          ∀ i, ‖defect f x x (fun y => v (t, y)) i y‖ ≤ F (t, y)) →
      AEStronglyMeasurable F ((volume.restrict (Icc a b)).prod (frameVolume f)) →
      eLpNorm F 2 ((volume.restrict (Icc a b)).prod (frameVolume f)) ≤ ε →
        ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
          eLpNorm (fun y => v (t, y) - v (s, y)) 2 (frameVolume f) ≤ η := by
  have := isLocallyFiniteMeasure_frameVolume hf
  set μ := frameVolume f with hμ
  have : IsFiniteMeasure μ := ⟨isCompact_univ.measure_lt_top⟩
  obtain ⟨δ, hδ, hδs⟩ := exists_norm_le_of_eLpNorm_le hf 0 one_pos
  set ρ : ℝ≥0 := min η δ / 5
  have hρ : 0 < ρ := by positivity
  have h5 : 5 * ρ = min η δ := mul_div_cancel₀ _ (by norm_num)
  obtain ⟨ε, hε, hεs⟩ := exists_sign_eLpNorm_sub_le hf ht hx h0 hρ
  refine ⟨min ε ρ, lt_min hε hρ, fun v F a b hab hv hFm hF => ?_⟩
  set w : ℝ → N → ℍ[ℝ] := fun t y => v (t, y) with hw
  have hc : ∀ t ∈ Icc a b, Continuous (w t) := fun t ht => (hv t ht).1.1.continuous
  have htri : ∀ {g h k : N → ℍ[ℝ]}, Continuous g → Continuous h → Continuous k →
      eLpNorm (g - k) 2 μ ≤ eLpNorm (g - h) 2 μ + eLpNorm (h - k) 2 μ := fun hg hh hk => by
    rw [← sub_add_sub_cancel]
    exact eLpNorm_add_le (hg.sub hh).aestronglyMeasurable (hh.sub hk).aestronglyMeasurable
      one_le_two
  -- changes in short times are small
  have h1 : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |t - s| ≤ 1 → eLpNorm (w t - w s) 2 μ ≤ ρ :=
    fun s hs t ht hst => by
      wlog h : s ≤ t generalizing s t
      · rw [eLpNorm_sub_comm]
        exact this t ht s hs (by rwa [abs_sub_comm]) (le_of_not_ge h)
      refine (eLpNorm_sub_le_of_deriv (fun r hr y => ((hv r hr).2 y).1)
        (fun r hr y => ((hv r hr).2 y).2.1) hFm hs.1 h ht.2 ?_).trans
          (hF.trans (ENNReal.coe_le_coe.2 (min_le_right _ _)))
      linarith [(abs_le.1 hst).2]
  -- each slice is near a function with the values `1` and `-1`
  have h2 : ∀ t ∈ Icc a b, ∃ s : N → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s ∧
      (∀ i y, frameDeriv f i s y = 0) ∧ (∀ y, s y = 1 ∨ s y = -1) ∧
        eLpNorm (w t - s) 2 μ ≤ ρ + ρ := fun t ht => by
    set c := max a (t - 1)
    have hcb : c ≤ b - 1 := max_le (by linarith) (by linarith [ht.2])
    have hcs : Icc c (c + 1) ⊆ Icc a b := Icc_subset_Icc (le_max_left _ _) (by linarith)
    have hm := Measure.prod_mono (Measure.restrict_mono hcs (le_refl volume)) (le_refl μ)
    obtain ⟨r, hr, hrF⟩ := exists_eLpNorm_slice_le (hFm.mono_measure hm)
    have hrF' : eLpNorm (fun y => F (r, y)) 2 μ ≤ min ε ρ :=
      hrF.trans ((eLpNorm_mono_measure _ hm).trans hF)
    obtain ⟨σ, hσ, hσd, hσ1, hσv⟩ := hεs _ (hv r (hcs hr)).1 fun i =>
      ((eLpNorm_mono fun y => (((hv r (hcs hr)).2 y).2.2 i).trans (le_abs_self _)).trans hrF').trans
        (ENNReal.coe_le_coe.2 (min_le_left _ _))
    refine ⟨σ, hσ, hσd, hσ1, (htri (hc t ht) (hc r (hcs hr)) hσ.continuous).trans
      (add_le_add (h1 r (hcs hr) t ht (abs_le.2 ?_)) hσv)⟩
    have h6 : t - 1 ≤ c := le_max_right _ _
    have h7 : c ≤ t := max_le ht.1 (by linarith)
    constructor <;> linarith [hr.1, hr.2]
  choose! σ hσs hσd hσ hσv using h2
  have hσc : ∀ t ∈ Icc a b, Continuous (σ t) := fun t ht => (hσs t ht).continuous
  have hσw : ∀ t ∈ Icc a b, eLpNorm (σ t - w t) 2 μ ≤ ρ + ρ := fun t ht =>
    (eLpNorm_sub_comm _ _ _ _).trans_le (hσv t ht)
  -- which does not depend on the time
  have h3 : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |t - s| ≤ 1 → σ t = σ s := fun s hs t ht hst => by
    have h6 := hδs (σ t - σ s) ((hσs t ht).sub (hσs s hs)) (fun i y => ?_) ?_
    · funext y
      have h7 := h6 y
      have h2 : ‖(2 : ℍ[ℝ])‖ = 2 := (Quaternion.norm_coe (2 : ℝ)).trans (by norm_num)
      rcases hσ t ht y with h8 | h8 <;> rcases hσ s hs y with h9 | h9 <;>
        simp only [Pi.sub_apply, h8, h9] at h7 ⊢ <;> norm_num [h2] at h7
    · have h7 := congrArg (fun L : TangentSpace I y →L[ℝ] ℍ[ℝ] => L (f i y))
        (mfderiv_sub ((hσs t ht).mdifferentiableAt (x := y) (by simp))
          ((hσs s hs).mdifferentiableAt (by simp)))
      refine (congrArg norm (h7.trans (congrArg₂ (· - ·) (hσd t ht i y)
        (hσd s hs i y)))).trans_le ?_
      simp
    · refine (htri (hσc t ht) (hc t ht) (hσc s hs)).trans ((add_le_add
        (hσw t ht) ((htri (hc t ht) (hc s hs) (hσc s hs)).trans
          (add_le_add (h1 s hs t ht hst) (hσv s hs)))).trans ?_)
      refine le_trans (le_of_eq ?_) (ENNReal.coe_le_coe.2 (h5.trans_le (min_le_right _ _)))
      push_cast
      ring
  have h4 : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, σ t = σ s := by
    have : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
    have h6 : IsLocallyConstant fun t : Icc a b => σ t := (IsLocallyConstant.iff_eventually_eq _).2
      fun t => by
        filter_upwards [Metric.ball_mem_nhds t one_pos] with s hs
        refine h3 t t.2 s s.2 ?_
        have h7 : dist (s : ℝ) t < 1 := hs
        exact (Real.dist_eq _ _ ▸ h7).le
    exact fun s hs t ht => h6.apply_eq_of_preconnectedSpace ⟨t, ht⟩ ⟨s, hs⟩
  intro s hs t ht
  refine (htri (hc t ht) (hσc t ht) (hc s hs)).trans ((add_le_add (hσv t ht)
    (h4 s hs t ht ▸ hσw s hs)).trans ?_)
  refine le_trans ?_ (ENNReal.coe_le_coe.2 (h5.trans_le (min_le_left _ _)))
  rw [← ENNReal.coe_add, ← ENNReal.coe_add, ENNReal.coe_le_coe, ← two_mul, ← two_mul, ← mul_assoc]
  gcongr
  norm_num

end FurtherProofs.PropertyP
