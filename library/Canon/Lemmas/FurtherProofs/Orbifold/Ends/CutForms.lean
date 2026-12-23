/-
Sections which decay on the ends of a four-orbifold are limits of sections with compact support.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SobolevSizes
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.Leibniz

/-!
# Cutting off sections which decay

On a four-orbifold with cylindrical ends a section which decays exponentially on the ends is cut off
at late times.  The derivatives of the cut-off functions have common bounds, so the sections with
compact support that result tend to the section in the Sobolev norms.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.tendsto_eLpNorm_stepCutoff`: sections.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.tendsto_orderSize_stepCutoff`: one-forms.
-/

open scoped Topology ENNReal NNReal
open Filter Set MeasureTheory
open FurtherProofs.InstantonKnot (translate)
open FurtherProofs.PropertyP (FormSpace contDiff_stepCutoff stepCutoff stepCutoff_eq_one
  stepCutoff_eq_zero)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ]
  {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- The cut-offs of the time have bounded derivatives where they fall. -/
private theorem exists_orderSize_step_le (W : F.Ends N ε) (m : ℕ) : ∃ D : ℝ≥0, ∀ (r : ℝ) (x : M),
    0 < W.time x → r ≤ W.time x → W.time x ≤ r + 1 →
      (MetricBundle.trivial T ℝ).orderSize m (fun x => stepCutoff r (W.time x)) x ≤ D := by
  have hs (k : κ) : (MetricBundle.trivial (N k).frame.cylinder ℝ).IsSmooth
      fun q : ℝ × (N k).Slice => stepCutoff 0 (ε k * q.1) :=
    MetricBundle.isSmooth_trivial.2 (((contDiff_stepCutoff 0).comp
      (contDiff_const.mul contDiff_id)).contMDiff.comp contMDiff_fst)
  choose D hD using fun k => (hs k).exists_orderSize_le_of_isCompact
    ((isCompact_Icc (a := -1) (b := 1)).prod isCompact_univ) m
  obtain ⟨D₀, hD₀⟩ := (finite_range D).bddAbove
  have key (r : ℝ) (k : κ) (p : ℝ × (N k).Slice) (hp : p ∈ (W.endAt k).map.source)
      (h1 : r ≤ ε k * p.1) (h2 : ε k * p.1 ≤ r + 1) : (MetricBundle.trivial T ℝ).orderSize m
        (fun x => stepCutoff r (W.time x)) ((W.endAt k).map p) ≤ D₀ := by
    have hθ : IsSmoothFunction I fun x => stepCutoff r (W.time x) :=
      (contDiff_stepCutoff r).contMDiff.comp W.isEndSystem.contMDiff
    have h3 (q : ℝ × (N k).Slice) : ε k * (q.1 + -ε k * r) = ε k * q.1 - r := by
      linear_combination -r * W.sign_mul_self k
    have h4 : (fun x => stepCutoff r (W.time x)) ∘ (W.endAt k).map =ᶠ[𝓝 p]
        (fun q : ℝ × (N k).Slice => stepCutoff 0 (ε k * q.1)) ∘ translate _ (-ε k * r) := by
      filter_upwards [(W.endAt k).map.open_source.mem_nhds hp] with q hq
      have h5 : W.time ((W.endAt k).map q) = ε k * q.1 := W.isEndSystem.apply_map k q hq
      refine (congrArg (stepCutoff r) h5).trans (Eq.trans ?_ (congrArg (stepCutoff 0) (h3 q).symm))
      simp only [stepCutoff]
      ring_nf
    have h5 := (W.endAt k).isIdentification.toIsIdentification.trivial (V := ℝ)
    have h6 := ((N k).frame.isIdentification_translate (-ε k * r)).trivial (V := ℝ)
    rw [← h5.orderSize_comp m hp ((MetricBundle.isSmooth_trivial.2 hθ).isSmoothAt _),
      MetricBundle.orderSize_congr_of_eventuallyEq m h4,
      h6.orderSize_comp m (mem_univ p) ((hs k).isSmoothAt _)]
    refine (hD k _ ⟨abs_le.1 ?_, mem_univ _⟩).trans (ENNReal.coe_le_coe.2 (hD₀ ⟨k, rfl⟩))
    have h7 : |ε k * (p.1 + -ε k * r)| = |p.1 + -ε k * r| :=
      (abs_mul _ _).trans ((congrArg (· * _) (W.toEnd k).toEnd.abs_sign).trans (one_mul _))
    refine h7.symm.trans_le ?_
    rw [h3, abs_le]
    constructor <;> linarith
  refine ⟨D₀, fun r x h0 h1 h2 => ?_⟩
  obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq h0
  rw [W.isEndSystem.apply_map k p hp] at h1 h2
  exact key r k p hp h1 h2

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {δ : ℝ}

/-- **Sections which decay are limits of sections with compact support**: when they are cut off at
late times, the remainder tends to zero in the Sobolev norm. -/
theorem tendsto_eLpNorm_stepCutoff (W : F.Ends N ε) {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {G : MetricBundle T V} {w : M → V}
    (hw : G.IsSmooth w) (hδ : 0 < δ) {m : ℕ} (h : ∃ C : ℝ≥0, ∀ x, G.orderSize m w x ≤
      C * ENNReal.ofReal (Real.exp (-δ * W.time x))) : Tendsto (fun n : ℕ =>
    eLpNorm (G.orderSize m fun x => stepCutoff n (W.time x) • w x - w x) 2 T.volume) atTop
      (𝓝 0) := by
  have hθ (r : ℝ) : IsSmoothFunction I fun x => stepCutoff r (W.time x) :=
    (contDiff_stepCutoff r).contMDiff.comp W.isEndSystem.contMDiff
  obtain ⟨C, h⟩ := h
  obtain ⟨D, hD⟩ := exists_orderSize_step_le W m
  obtain ⟨B, hB⟩ := G.isParallelPairing_smul.exists_orderSize_le m
  have hc : Continuous W.time := W.isEndSystem.contMDiff.continuous
  -- the size at a point
  have h1 (r : ℝ) (hr : 0 < r) (x : M) :
      G.orderSize m (fun x => stepCutoff r (W.time x) • w x - w x) x ≤
        ((B * D + 1) * C * (Real.exp (-(δ / 2) * r)).toNNReal : ℝ≥0) *
          ‖Real.exp (-(δ / 2) * W.time x)‖ₑ := by
    rcases lt_or_ge (W.time x) r with hx | hx
    · refine (MetricBundle.orderSize_eq_zero_of_notMem_tsupport m
        (notMem_tsupport_iff_eventuallyEq.2 ?_)).trans_le zero_le
      filter_upwards [(isOpen_Iio.preimage hc).mem_nhds hx] with y hy
      rw [stepCutoff_eq_one (le_of_lt hy), one_smul, sub_self]
      rfl
    have h2 : G.orderSize m (fun x => stepCutoff r (W.time x) • w x) x ≤
        (B * D : ℝ≥0) * G.orderSize m w x := by
      rcases le_or_gt (W.time x) (r + 1) with hx' | hx'
      · have h3 := hB _ w (MetricBundle.isSmooth_trivial.2 (hθ r)) hw x 1 D
          (G.orderSize m w x) le_rfl (fun i hi => ?_) fun i hi => ?_
        · simpa using h3
        · simpa using (MetricBundle.orderSize_le_orderSize hi).trans
            (hD _ x (hr.trans_le hx) hx hx')
        · simpa using MetricBundle.orderSize_le_orderSize hi
      · refine (MetricBundle.orderSize_eq_zero_of_notMem_tsupport m
          (notMem_tsupport_iff_eventuallyEq.2 ?_)).trans_le zero_le
        filter_upwards [(isOpen_Ioi.preimage hc).mem_nhds hx'] with y hy
        rw [stepCutoff_eq_zero (le_of_lt hy), zero_smul]
        rfl
    have h3 := MetricBundle.orderSize_add_le m (hw.smul (hθ r)) (hw.const_smul (-1)) x
    rw [MetricBundle.orderSize_const_smul m hw, enorm_neg, enorm_one, one_mul] at h3
    refine (le_of_eq (congrArg (G.orderSize m · x) (funext fun y => ?_))).trans (h3.trans
      ((add_le_add_left h2 _).trans ?_))
    · rw [neg_one_smul, sub_eq_add_neg]
    · rw [← add_one_mul, Real.enorm_of_nonneg (Real.exp_pos _).le]
      refine (mul_le_mul' le_rfl (h x)).trans ?_
      have h4 : Real.exp (-δ * W.time x) ≤
          Real.exp (-(δ / 2) * r) * Real.exp (-(δ / 2) * W.time x) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith)
      refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal h4))).trans_eq ?_
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal]
      push_cast
      ring
  have h2 := W.memLp_exp (half_pos hδ)
  have h3 : Tendsto (fun n : ℕ => -(δ / 2) * (n : ℝ)) atTop atBot :=
    tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith)
  have h4 := (ENNReal.continuous_coe.tendsto _).comp
    (((continuous_real_toNNReal.tendsto _).comp (Real.tendsto_exp_atBot.comp h3)).const_mul
      ((B * D + 1) * C))
  have h5 := ENNReal.Tendsto.mul_const h4 (.inr h2.2.ne)
  rw [Real.toNNReal_zero, mul_zero, ENNReal.coe_zero, zero_mul] at h5
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h5
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (.of_forall (h1 n (Nat.cast_pos.2 hn))) 2

/-- **One-forms which decay are limits of one-forms with compact support** in the Sobolev
norms. -/
theorem tendsto_orderSize_stepCutoff (W : F.Ends N ε) {b : M → FormSpace} (hb : F.IsConnection b)
    (hδ : 0 < δ) {k : ℕ} (h : ∃ C : ℝ≥0, ∀ x, F.forms.orderSize k b x ≤
      C * ENNReal.ofReal (Real.exp (-δ * W.time x))) : Tendsto (fun n : ℕ =>
    ∫⁻ x, F.forms.orderSize k (fun x => b x - stepCutoff n (W.time x) • b x) x ^ 2 ∂T.volume) atTop
      (𝓝 0) := by
  have h1 := ((ENNReal.continuous_pow 2).tendsto 0).comp (W.tendsto_eLpNorm_stepCutoff hb.1 hδ h)
  rw [zero_pow two_ne_zero] at h1
  refine h1.congr fun n => ?_
  have hθ : IsSmoothFunction I fun x => stepCutoff n (W.time x) :=
    (contDiff_stepCutoff n).contMDiff.comp W.isEndSystem.contMDiff
  have hf : F.forms.IsSmooth fun x => stepCutoff n (W.time x) • b x - b x :=
    (hb.1.smul hθ).sub hb.1
  have h2 (x : M) : F.forms.orderSize k (fun x => b x - stepCutoff n (W.time x) • b x) x =
      F.forms.orderSize k (fun x => stepCutoff n (W.time x) • b x - b x) x := by
    have h3 := MetricBundle.orderSize_const_smul k hf (-1) x
    simp only [neg_one_smul, neg_sub, enorm_neg, enorm_one, one_mul] at h3
    exact h3
  have h3 := eLpNorm_nnreal_pow_eq_lintegral (μ := T.volume) (two_ne_zero (α := ℝ≥0))
    (f := F.forms.orderSize k fun x => stepCutoff n (W.time x) • b x - b x)
  simpa [h2] using h3

end FurtherProofs.Orbifold.QuaternionBundle.Ends
