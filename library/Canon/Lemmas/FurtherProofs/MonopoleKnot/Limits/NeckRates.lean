/-
The mass of the spinor and its rate on the necks of a four-manifold.
-/
import Canon.Lemmas.MonopoleFloer.Limits.RadiusDecay
import Canon.Lemmas.MonopoleFloer.Limits.WeightedRates
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.NeckSpeed
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.NeckTrajectory

/-!
# Rates on necks

The squared norm of the spinor on a part of a neck is the integral of the squared radii of the
slices.  So the rates of the slices compare it with that on the next part.  Bounds for the rates
spread along necks of any length while the perturbation has a weight.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.SolvesOn.setIntegral_le_of_rate_le`,
  `FurtherProofs.MonopoleKnot.SpincBundle.Neck.SolvesOn.setIntegral_le_of_le_rate`: **the mass of
  the spinor** for small and for large rates.
* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.exists_rate_le_add_of_weight`: **bounds for the
  rates spread along necks**.
-/

open scoped ContDiff Manifold Quaternion Topology
open Filter Manifold MeasureTheory MonopoleFloer Set

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Neck

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {N : S.Neck}
  {c : N.datum.Slice → Fin 3 → ℝ}

/-- One-forms do not change the rate. -/
private theorem rate_form {D : SliceDatum} (c : D.Slice → Fin 3 → ℝ) (x : BlownUp D.Slice) :
    rate D.isLocalFrameOn D.field (fun _ => (c, 0)) x = rate D.isLocalFrameOn D.field 0 x := by
  rw [← rate_add_form _ _ c 0, add_zero]

/-- Gauge transformations do not change the rate of a slice. -/
private theorem rate_eq (hc : IsTame N.datum.isLocalFrameOn N.datum.field fun _ => (c, 0))
    {v : M → PairSpace} (hv : S.pairs.IsSmooth v) {t : ℝ} (ht : t ∈ N.times)
    (h0 : (N.slice v t).2 ≠ 0) {g : N.datum.Slice → ℂ} (hg : g ∈ gaugeGroup N.datum.Slice) :
    rate N.datum.isLocalFrameOn N.datum.field 0 ((blowUp N.datum.frame (N.slice v t)).gauge
      N.datum.isLocalFrameOn N.datum.field g) =
    rate N.datum.isLocalFrameOn N.datum.field 0 (blowUp N.datum.frame (N.slice v t)) := by
  rw [← rate_form c, ← rate_form c, rate_gauge N.datum.contMDiff_field N.datum.field_ne_zero hc hg
    (isConfiguration_blowUp N.datum.isLocalFrameOn (isSmoothField_slice hv ht) h0).1.1]

variable [BoundarylessManifold I M]
  (hc : IsTame N.datum.isLocalFrameOn N.datum.field fun _ => (c, 0))
include hc

/-- **The norm of the spinor on a neck decays with the rate.** -/
theorem SolvesOn.hasDerivAt_radius {a b δ : ℝ} (hδ : 0 < δ)
    (hN : Icc (a - δ) (b + δ) ⊆ N.times) {v : M → PairSpace} (hv : S.pairs.IsSmooth v)
    (h : N.SolvesOn (fun _ _ => (c, 0)) (Icc (a - δ) (b + δ)) v) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (h0 : (N.slice v t₀).2 ≠ 0) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivAt (fun t => (blowUp N.datum.frame (N.slice v t)).radius)
      (-(rate N.datum.isLocalFrameOn N.datum.field 0 (blowUp N.datum.frame (N.slice v t)) *
        (blowUp N.datum.frame (N.slice v t)).radius)) t := by
  obtain ⟨γ, hγ, h1⟩ := SolvesOn.exists_isTrajectoryOn hc hc (β := fun _ => 0) contDiff_const
    (a := a - δ / 2) (b := b + δ / 2) (δ := δ / 2) (by positivity)
    (by convert hN using 2 <;> ring) hv (by
      simp only [zero_smul, add_zero]
      convert h using 2 <;> ring)
    (t₀ := t₀) ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩ h0
  have h2 (s : ℝ) (hs : s ∈ Icc (a - δ / 2) (b + δ / 2)) :
      (γ s).radius = (blowUp N.datum.frame (N.slice v s)).radius := by
    obtain ⟨-, g, -, h3⟩ := h1 s hs
    rw [h3]
    rfl
  have ht' : t ∈ Icc (a - δ / 2) (b + δ / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨h3, g, hg, h4⟩ := h1 t ht'
  have h5 := hγ.hasDerivAt_radius ht'
  simp only [zero_smul, add_zero] at h5
  rw [rate_form, h2 t ht', h4, rate_eq hc hv (hN ⟨by linarith [ht.1], by linarith [ht.2]⟩) h3 hg]
    at h5
  refine h5.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds (show a - δ / 2 < t by linarith [ht.1])
    (show t < b + δ / 2 by linarith [ht.2])] with s hs using (h2 s hs).symm

/-- **Rates on a neck with a weight.** -/
theorem exists_rate_le_add_of_weight
    {q : MonopoleFloer.Field N.datum.Slice → MonopoleFloer.Field N.datum.Slice}
    (hq : IsTame N.datum.isLocalFrameOn N.datum.field q)
    (ha : ∀ x, IsCriticalPoint N.datum.isLocalFrameOn N.datum.field ((fun _ => (c, 0)) + q) x →
      MonopoleFloer.IsNondegenerate N.datum.isLocalFrameOn N.datum.field ((fun _ => (c, 0)) + q) x)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {Z : Set Λ} (hZ : IsCompact Z)
    {β : Λ × ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (hβ1 : ∀ p, β p ∈ Icc 0 1)
    (T₀ A : ℝ) : ∃ M₀, ∀ L, ∀ᶠ p in nearHills N.datum.isLocalFrameOn N.datum.field q, ∀ l ∈ Z,
      ∀ (v : M → PairSpace) (a b δ : ℝ), 0 < δ → Icc (a - δ) (b + δ) ⊆ N.times →
        S.pairs.IsSmooth v →
        N.SolvesOn (fun t => (fun _ => (c, 0)) + β (l, t) • p) (Icc (a - δ) (b + δ)) v →
        (∀ t ∈ Icc a b, T₀ ≤ |t| → β (l, t) = 1) →
        ∫ t in a..b, fieldNorm N.datum.frame 0 (MonopoleFloer.gradient N.datum.isLocalFrameOn
          N.datum.field ((fun _ => (c, 0)) + β (l, t) • p) (N.slice v t)) ^ 2 ≤ A →
        ∀ s t, a + 4 ≤ s → s ≤ t → t + 4 ≤ b → (N.slice v s).2 ≠ 0 →
          rate N.datum.isLocalFrameOn N.datum.field 0 (blowUp N.datum.frame (N.slice v s)) ≤ L →
          (N.slice v t).2 ≠ 0 ∧ rate N.datum.isLocalFrameOn N.datum.field 0
            (blowUp N.datum.frame (N.slice v t)) ≤ L + M₀ := by
  obtain ⟨M₀, hM⟩ := MonopoleFloer.exists_rate_le_add_of_weight N.datum.contMDiff_field
    N.datum.field_ne_zero hq hc hZ hβ hβ1 T₀ A ha
  refine ⟨M₀, fun L => ?_⟩
  have h1 : ∀ᶠ p in nearHills N.datum.isLocalFrameOn N.datum.field q,
      IsTame N.datum.isLocalFrameOn N.datum.field p := eventually_nearHills_iff.2
    fun Q κ ε δ q' h => .of_forall (h.isTameFamily N.datum.contMDiff_field
      N.datum.field_ne_zero hq).2
  filter_upwards [hM L, h1] with p hp hpt l hl v a b δ hδ hN hv hsol hβT hA s t hs hst ht h0 hr
  obtain ⟨γ, hγ, h2⟩ := SolvesOn.exists_isTrajectoryOn hc hpt (β := fun t => β (l, t))
    (hβ.comp (contDiff_const.prodMk contDiff_id)) hδ hN hv hsol
    (t₀ := s) ⟨by linarith, by linarith⟩ h0
  have h3 (τ : ℝ) (hτ : τ ∈ Icc a b) : (N.slice v τ).2 ≠ 0 ∧
      rate N.datum.isLocalFrameOn N.datum.field 0 (γ τ) =
        rate N.datum.isLocalFrameOn N.datum.field 0 (blowUp N.datum.frame (N.slice v τ)) := by
    obtain ⟨h3, g, hg, h4⟩ := h2 τ hτ
    exact ⟨h3, by rw [h4, rate_eq hc hv (hN ⟨by linarith [hτ.1], by linarith [hτ.2]⟩) h3 hg]⟩
  have h4 := h3 s ⟨by linarith, by linarith⟩
  have h5 := h3 t ⟨by linarith, by linarith⟩
  refine ⟨h5.1, h5.2 ▸ hp l hl γ a b hγ hβT ?_ s t hs hst ht (h4.2.trans_le hr)⟩
  refine (intervalIntegral.integral_congr fun τ hτ => ?_).trans_le hA
  rw [uIcc_of_le (by linarith)] at hτ
  obtain ⟨h6, g, hg, h7⟩ := h2 τ hτ
  have h8 := isSmoothField_slice hv (hN (show τ ∈ Icc (a - δ) (b + δ) from
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩))
  rw [h7, blowDown_gauge, blowDown_blowUp N.datum.isLocalFrameOn h8 h6, gradient_gaugeField
    (isTame_add N.datum.contMDiff_field N.datum.field_ne_zero hc (hpt.smul _))
      N.datum.field_ne_zero (SeibergWitten.contMDiff_direction _ _ N.datum.contMDiff_field
          N.datum.field_ne_zero)
        hg h8, fieldNorm_zero_turnField N.datum.field_ne_zero hg]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]

omit hc in
/-- **The mass of the spinor** on a part of a neck. -/
theorem setIntegral_norm_spinor (N : S.Neck) {v : M → PairSpace} (hv : S.pairs.IsSmooth v)
    {s t : ℝ} (hst : s ≤ t) (hN : Icc s t ⊆ N.times) :
    ∫ x in N.map '' (Icc s t ×ˢ univ), ‖(v x).snd‖ ^ 2 ∂T.volume =
      ∫ τ in s..t, (blowUp N.datum.frame (N.slice v τ)).radius ^ 2 := by
  have h2 (τ : ℝ) : (blowUp N.datum.frame (N.slice v τ)).radius ^ 2 =
      ∫ y, ‖(v (N.map (τ, y))).snd‖ ^ 2 ∂frameVolume N.datum.frame := by
    refine (Real.sq_sqrt (integral_nonneg fun y => sq_nonneg _)).trans ?_
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    exact congrArg (· ^ 2) ((congrArg (fun p : PairSpace => ‖p.snd‖)
      (N.toPath_time_slice v (τ, y)).symm).trans (norm_toSpinor N.datum.isLocalFrameOn
        N.datum.contMDiff_field N.datum.field_ne_zero)).symm
  simp only [h2]
  rw [intervalIntegral.integral_of_le hst, ← integral_Icc_eq_integral_Ioc]
  exact ((N.setIntegral_image isCompact_Icc hN (f := fun x => ‖(v x).snd‖ ^ 2)
    ((MetricBundle.isSmooth_prod.1 hv).2.continuous_norm.pow 2).continuousOn).2).symm

section Mass

variable {a δ L : ℝ} (hδ : 0 < δ) (hN : Icc (a - δ) (a + 2 + δ) ⊆ N.times) {v : M → PairSpace}
  (hv : S.pairs.IsSmooth v) (h : N.SolvesOn (fun _ _ => (c, 0)) (Icc (a - δ) (a + 2 + δ)) v)
  {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a (a + 2)) (h0 : (N.slice v t₀).2 ≠ 0)
include hδ hN hv h ht₀ h0

/-- **The mass of the spinor** during one second and the next one, for small rates. -/
theorem SolvesOn.setIntegral_le_of_rate_le (hr : ∀ t ∈ Icc a (a + 2),
      rate N.datum.isLocalFrameOn N.datum.field 0 (blowUp N.datum.frame (N.slice v t)) ≤ L) :
    ∫ x in N.map '' (Icc a (a + 1) ×ˢ univ), ‖(v x).snd‖ ^ 2 ∂T.volume ≤
      Real.exp (2 * L) *
        ∫ x in N.map '' (Icc (a + 1) (a + 2) ×ˢ univ), ‖(v x).snd‖ ^ 2 ∂T.volume := by
  rw [N.setIntegral_norm_spinor hv (by linarith) ((Icc_subset_Icc (by linarith)
    (by linarith)).trans hN), N.setIntegral_norm_spinor hv (by linarith)
      ((Icc_subset_Icc (by linarith) (by linarith)).trans hN)]
  exact integral_sq_le_of_rate_le (fun t ht => h.hasDerivAt_radius hc hδ hN hv ht₀ h0 ht)
    (fun t _ => Real.sqrt_nonneg _) hr

/-- **The mass of the spinor** during one second and the next one, for large rates. -/
theorem SolvesOn.setIntegral_le_of_le_rate (hr : ∀ t ∈ Icc a (a + 2),
      L ≤ rate N.datum.isLocalFrameOn N.datum.field 0 (blowUp N.datum.frame (N.slice v t))) :
    ∫ x in N.map '' (Icc (a + 1) (a + 2) ×ˢ univ), ‖(v x).snd‖ ^ 2 ∂T.volume ≤
      Real.exp (-(2 * L)) *
        ∫ x in N.map '' (Icc a (a + 1) ×ˢ univ), ‖(v x).snd‖ ^ 2 ∂T.volume := by
  rw [N.setIntegral_norm_spinor hv (by linarith) ((Icc_subset_Icc (by linarith)
    (by linarith)).trans hN), N.setIntegral_norm_spinor hv (by linarith)
      ((Icc_subset_Icc (by linarith) (by linarith)).trans hN)]
  exact integral_sq_le_of_le_rate (fun t ht => h.hasDerivAt_radius hc hδ hN hv ht₀ h0 ht)
    (fun t _ => Real.sqrt_nonneg _) hr

end Mass

end FurtherProofs.MonopoleKnot.SpincBundle.Neck
