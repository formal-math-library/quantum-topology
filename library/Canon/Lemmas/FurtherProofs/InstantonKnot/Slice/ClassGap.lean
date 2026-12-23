/-
Connections near one with a gap have a gap.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.End
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Recentre
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Restrict
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.SobolevGap
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Tail

/-!
# The gap in a class of connections

Let the covariant derivative of a connection bound test sections in `L²`, on a manifold all of whose
components have infinite volume.  Then so do those of all connections which differ from it by a form
in `L⁴`.  In particular connections with given limits at the ends have a gap if the limits have no
parallel sections.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_eLpNorm_le_of_far`: covariant derivatives which
  bound sections far out.
* `FurtherProofs.InstantonKnot.IsEndSystem.volume_eq_top`: components with an end have infinite
  volume.
* `FurtherProofs.InstantonKnot.QuaternionBundle.HasGap.exists_hasGap`: the gap.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (IsExhaustion stepCutoff)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {τ : M → ℝ}

private theorem enorm_le_mul_enorm {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {x : X} {y : Y} {b : ℝ≥0} (h : ‖x‖ ≤ b * ‖y‖) : ‖x‖ₑ ≤ b * ‖y‖ₑ := by
  rw [enorm_eq_nnnorm, enorm_eq_nnnorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  exact h

section MetricBundle

variable {T : MetricFrame I M n} [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- Estimates for smooth sections with compact support hold for the cut-offs of sections. -/
private theorem norm_jetSmul_le {F : MetricBundle T V} {θ : M → ℝ}
    (hθ : Manifold.IsBoundedCutoff T.frame θ) {t : ℝ} (ht : ∀ x, τ x ≤ t → θ x = 0) {C : ℝ≥0}
    (hC : ∀ w, F.IsSmooth w → HasCompactSupport w → (∀ x, τ x ≤ t → w x = 0) →
      eLpNorm w 2 T.volume ≤ C * eLpNorm (F.gradient w) 2 T.volume) (J : F.jets) :
    ‖F.jetValue (F.jetSmul hθ J)‖ ≤ C * ‖F.jetGradient (F.jetSmul hθ J)‖ := by
  refine MetricBundle.jets_induction
    (P := fun J => ‖F.jetValue (F.jetSmul hθ J)‖ ≤ C * ‖F.jetGradient (F.jetSmul hθ J)‖)
    (isClosed_le (by fun_prop) (by fun_prop)) (fun J w hc hJ => ?_) J
  have h1 : F.IsJet (F.jetSmul hθ J).1 fun x => θ x • w x := hJ.smulJet hθ
  have h2 := hC _ h1.isSmooth (hc.smul_left (f := θ)) fun x hx => by rw [ht x hx, zero_smul]
  rw [← eLpNorm_congr_ae h1.fst_ae_eq, ← eLpNorm_congr_ae h1.snd_ae_eq, ← Lp.enorm_def,
    ← Lp.enorm_def] at h2
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top enorm_ne_top) h2
  rwa [ENNReal.toReal_mul, toReal_enorm, toReal_enorm] at h3

/-- Let the covariant derivative bound sections far out, and let all components have infinite
volume.  Then it bounds all sections. -/
theorem MetricBundle.exists_eLpNorm_le_of_far (F : MetricBundle T V) (hτ : IsExhaustion T.frame τ)
    (hv : ∀ U : Set M, IsClopen U → U.Nonempty → T.volume U = ⊤) {t : ℝ} {C : ℝ≥0}
    (hC : ∀ w, F.IsSmooth w → HasCompactSupport w → (∀ x, τ x ≤ t → w x = 0) →
      eLpNorm w 2 T.volume ≤ C * eLpNorm (F.gradient w) 2 T.volume) :
    ∃ C' : ℝ≥0, ∀ w, F.IsSmooth w → HasCompactSupport w →
      eLpNorm w 2 T.volume ≤ C' * eLpNorm (F.gradient w) 2 T.volume := by
  have hθ := hτ.isBoundedCutoff_step t
  have hθ' := hτ.isBoundedCutoff_one_sub_step t
  obtain ⟨c, hc⟩ := hθ'.exists_bound
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 + C * (√n * |c|) := ⟨_, rfl⟩
  have hψc : HasCompactSupport fun x => a * stepCutoff (t + 1) (τ x) :=
    hτ.hasCompactSupport_comp (ψ := fun s => a * stepCutoff (t + 1) s) (r := t + 1 + 1)
      fun _ h => by rw [PropertyP.stepCutoff_eq_zero h, mul_zero]
  have hψm : ContMDiff I 𝓘(ℝ) ∞ fun x => a * stepCutoff (t + 1) (τ x) :=
    contMDiff_const.mul ((PropertyP.contDiff_stepCutoff (t + 1)).contMDiff.comp hτ.contMDiff)
  have hψ := MetricBundle.isBoundedCutoff_of_hasCompactSupport T hψm hψc
  have ha0 : 0 < a := ha ▸ by positivity
  have hs (x : M) : stepCutoff t (τ x) ≤ stepCutoff (t + 1) (τ x) := by
    rcases le_total (τ x) (t + 1) with h | h
    · exact (PropertyP.stepCutoff_le_one t _).trans_eq (PropertyP.stepCutoff_eq_one h).symm
    · exact (PropertyP.stepCutoff_eq_zero h).trans_le (PropertyP.stepCutoff_nonneg _ _)
  have hd (x : M) : ‖T.tensorDeriv V (fun y => 1 - stepCutoff t (τ y)) x‖ ≤
      √n * |c| * stepCutoff (t + 1) (τ x) := by
    rcases le_or_gt (τ x) (t + 1) with h | h
    · rw [PropertyP.stepCutoff_eq_one h, mul_one]
      exact T.norm_tensorDeriv_le (abs_nonneg c) fun i => ((hc x).2 i).trans (le_abs_self c)
    · have h1 : (fun y => 1 - stepCutoff t (τ y)) =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [(isOpen_lt continuous_const hτ.contMDiff.continuous).mem_nhds h] with y hy
        rw [PropertyP.stepCutoff_eq_zero (le_of_lt hy), sub_zero]
      refine ((congrArg norm (T.tensorDeriv_eq_zero h1)).trans
        ContinuousLinearMap.opNorm_zero).trans_le ?_
      exact mul_nonneg (by positivity) (PropertyP.stepCutoff_nonneg _ _)
  have h0 (x : M) (v : V) : a⁻¹ * ‖(a * stepCutoff (t + 1) (τ x)) • v‖ =
      stepCutoff (t + 1) (τ x) * ‖v‖ := by
    rw [mul_smul, norm_smul, Real.norm_of_nonneg ha0.le, inv_mul_cancel_left₀ ha0.ne', norm_smul,
      Real.norm_of_nonneg (PropertyP.stepCutoff_nonneg _ _)]
  have h1 (J : F.jets) : ‖F.jetValue J‖ ≤ ‖F.jetValue (F.jetSmul hψ J)‖ +
      ‖((C : ℝ) • PropertyP.lpSmul (PiLp 2 fun _ : Fin n => V) hθ' ∘L F.jetGradient) J‖ := by
    have h2 : ‖F.jetValue (F.jetSmul hθ J)‖ ≤ a⁻¹ * ‖F.jetValue (F.jetSmul hψ J)‖ := by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [MetricBundle.coeFn_jetValue_jetSmul hθ J,
        MetricBundle.coeFn_jetValue_jetSmul hψ J] with x h3 h4
      rw [h3, h4, h0, norm_smul, Real.norm_of_nonneg (PropertyP.stepCutoff_nonneg _ _)]
      exact mul_le_mul_of_nonneg_right (hs x) (norm_nonneg _)
    have h3 : ‖F.jetGradient (F.jetSmul hθ' J) - PropertyP.lpSmul _ hθ' (F.jetGradient J)‖ ≤
        √n * |c| * a⁻¹ * ‖F.jetValue (F.jetSmul hψ J)‖ := by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [MetricBundle.coeFn_jetGradient_jetSmul hθ' J,
        MetricBundle.coeFn_jetValue_jetSmul hψ J, PropertyP.coeFn_lpSmul hθ' (F.jetGradient J),
        Lp.coeFn_sub (F.jetGradient (F.jetSmul hθ' J)) (PropertyP.lpSmul _ hθ' (F.jetGradient J))]
        with x h4 h5 h6 h7
      refine (congrArg norm (h7.trans ((congrArg₂ _ h4 h6).trans
        (add_sub_cancel_left _ _)))).trans_le ?_
      rw [h5, mul_assoc, h0, ← mul_assoc]
      exact (ContinuousLinearMap.le_of_opNorm_le _ (hd x) _)
    have h4 : F.jetValue J = F.jetValue (F.jetSmul hθ J) + F.jetValue (F.jetSmul hθ' J) := by
      refine Lp.ext ?_
      filter_upwards [MetricBundle.coeFn_jetValue_jetSmul hθ J,
        MetricBundle.coeFn_jetValue_jetSmul hθ' J, Lp.coeFn_add (F.jetValue (F.jetSmul hθ J))
          (F.jetValue (F.jetSmul hθ' J))] with x h5 h6 h7
      rw [h7, Pi.add_apply, h5, h6, ← add_smul, add_sub_cancel, one_smul]
    have h5 := norm_jetSmul_le hθ' (fun x hx => by
      rw [PropertyP.stepCutoff_eq_one hx, sub_self]) hC J
    have h6 := norm_le_norm_add_norm_sub' (F.jetGradient (F.jetSmul hθ' J))
      (PropertyP.lpSmul _ hθ' (F.jetGradient J))
    have h7 : ‖((C : ℝ) • PropertyP.lpSmul (PiLp 2 fun _ : Fin n => V) hθ' ∘L F.jetGradient) J‖ =
        C * ‖PropertyP.lpSmul _ hθ' (F.jetGradient J)‖ := norm_smul_of_nonneg C.coe_nonneg _
    rw [h7]
    have h8 : ‖F.jetValue (F.jetSmul hψ J)‖ = (1 + C * (√n * |c|)) * (a⁻¹ *
        ‖F.jetValue (F.jetSmul hψ J)‖) := by rw [← ha, mul_inv_cancel_left₀ ha0.ne']
    have h9 := norm_add_le (F.jetValue (F.jetSmul hθ J)) (F.jetValue (F.jetSmul hθ' J))
    rw [← h4] at h9
    have h10 := mul_le_mul_of_nonneg_left (h6.trans (add_le_add_right h3 _)) C.coe_nonneg
    linarith
  obtain ⟨D, hD⟩ := F.exists_norm_le hψ hψc _ h1 fun J w hw hw0 _ => funext fun y => by
    by_contra hy
    have h2 : MemLp w 2 T.volume := (memLp_congr_ae hw.fst_ae_eq).1 (Lp.memLp _)
    refine (h2.meas_ge_lt_top two_ne_zero ENNReal.ofNat_ne_top (nnnorm_ne_zero_iff.2 hy)).ne ?_
    rw [← top_le_iff, ← hv _ (hw.isSmooth.isClopen_norm_sq_eq hw0 (‖w y‖ ^ 2)) ⟨y, rfl⟩]
    exact measure_mono fun x hx => NNReal.coe_le_coe.1 (abs_le_of_sq_le_sq' (le_of_eq
      (Eq.symm hx)) (norm_nonneg _)).2
  obtain ⟨b, hb⟩ : ∃ b : ℝ≥0, ∀ f, ‖PropertyP.lpSmul (PiLp 2 fun _ : Fin n => V) hθ' f‖ ≤ b * ‖f‖ :=
    ⟨_, fun f => ContinuousLinearMap.le_opNNNorm _ f⟩
  refine ⟨D * (1 + C * b), fun w hw hwc => ?_⟩
  obtain ⟨J, hJ⟩ := hw.exists_isJet hwc
  rw [← eLpNorm_congr_ae hJ.fst_ae_eq, ← eLpNorm_congr_ae hJ.snd_ae_eq, ← Lp.enorm_def,
    ← Lp.enorm_def]
  have h3 : ‖((C : ℝ) • PropertyP.lpSmul (PiLp 2 fun _ : Fin n => V) hθ' ∘L F.jetGradient) J‖ ≤
      C * (b * ‖F.jetGradient J‖) := (norm_smul_of_nonneg C.coe_nonneg _).trans_le
    (mul_le_mul_of_nonneg_left (hb _) C.coe_nonneg)
  refine enorm_le_mul_enorm (x := F.jetValue J) (y := F.jetGradient J) ((hD J).trans ?_)
  rw [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, NNReal.coe_mul, mul_assoc, one_add_mul,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (add_le_add_right h3 _) D.coe_nonneg

end MetricBundle

namespace IsEndSystem

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {T : MetricFrame I M (n + 1)} {κ : Type*} {Φ : κ → T.End J}
  (h : IsEndSystem τ Φ) {U : Set M} (hU : IsClopen U) (hne : ∃ x ∈ U, 0 < τ x)
include h hU hne

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] in
/-- Components with an end contain half a cylinder. -/
theorem exists_map_mem : ∃ (k : κ) (V : Set (Φ k).Slice), IsOpen V ∧ V.Nonempty ∧
    ∀ s, 0 < (Φ k).sign * s → ∀ y ∈ V, (Φ k).map (s, y) ∈ U := by
  obtain ⟨x, hx, hx0⟩ := hne
  obtain ⟨k, ⟨s, y⟩, hp, rfl⟩ := h.exists_map_eq hx0
  have hL : IsPreconnected {s | 0 < (Φ k).sign * s} := by
    rcases mul_self_eq_one_iff.1 (Φ k).sign_mul_self with h1 | h1
    · rw [show {s | 0 < (Φ k).sign * s} = Ioi 0 by ext; simp [h1]]
      exact isPreconnected_Ioi
    · rw [show {s | 0 < (Φ k).sign * s} = Iio 0 by ext; simp [h1]]
      exact isPreconnected_Iio
  have hs := ((Φ k).mem_source_map _).1 hp
  have hc : Continuous fun y => (Φ k).map (s, y) := (Φ k).map.continuousOn.comp_continuous
    (by fun_prop) fun y => ((Φ k).mem_source_map _).2 hs
  refine ⟨k, {y | (Φ k).map (s, y) ∈ U}, hU.isOpen.preimage hc, ⟨y, hx⟩, fun s' hs' y hy => ?_⟩
  exact (hL.image (fun s => (Φ k).map (s, y)) ((Φ k).map.continuousOn.comp (by fun_prop)
    fun s hs => ((Φ k).mem_source_map _).2 hs)).subset_isClopen hU ⟨_, ⟨s, hs, rfl⟩, hy⟩
      ⟨s', hs', rfl⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] in
/-- They have points far out. -/
theorem exists_lt (t : ℝ) : ∃ x ∈ U, t < τ x := by
  obtain ⟨k, V, -, ⟨y, hy⟩, hV⟩ := h.exists_map_mem hU hne
  have h1 : (Φ k).sign * ((Φ k).sign * (max t 0 + 1)) = max t 0 + 1 := by
    rw [← mul_assoc, (Φ k).sign_mul_self, one_mul]
  have h2 : 0 < (Φ k).sign * ((Φ k).sign * (max t 0 + 1)) := by
    rw [h1]
    positivity
  refine ⟨_, hV _ h2 y hy, ?_⟩
  rw [h.apply_map k _ (((Φ k).mem_source_map _).2 h2), h1]
  linarith [le_max_left t 0]

/-- **Components with an end have infinite volume.** -/
theorem volume_eq_top [J.Boundaryless] : T.volume U = ⊤ := by
  obtain ⟨k, V, hV, hV0, hVU⟩ := h.exists_map_mem hU hne
  set L : Set ℝ := {s | 0 < (Φ k).sign * s}
  have hL : volume L = ⊤ := by
    rcases mul_self_eq_one_iff.1 (Φ k).sign_mul_self with h1 | h1
    · rw [show L = Ioi 0 by ext; simp [L, h1], Real.volume_Ioi]
    · rw [show L = Iio 0 by ext; simp [L, h1], Real.volume_Iio]
  have h1 : L ×ˢ V ⊆ (Φ k).map ⁻¹' U ∩ (Φ k).map.source := fun p hp =>
    ⟨hVU _ hp.1 _ hp.2, ((Φ k).mem_source_map _).2 hp.1⟩
  rw [← top_le_iff]
  refine le_trans ?_ (measure_mono (inter_subset_left (s := U) (t := (Φ k).map.target)))
  rw [← Measure.restrict_apply hU.isOpen.measurableSet, ← (Φ k).isIdentification.map_restrict,
    Measure.map_apply_of_aemeasurable (Φ k).isIdentification.aemeasurable hU.isOpen.measurableSet,
    Measure.restrict_apply' (Φ k).map.open_source.measurableSet]
  refine le_trans ?_ (measure_mono h1)
  rw [MetricFrame.volume_cylinder, Measure.prod_prod, hL,
    ENNReal.top_mul (hV.measure_pos _ hV0).ne']

end IsEndSystem

namespace QuaternionBundle

variable {T : MetricFrame I M n} {F : QuaternionBundle T} {A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  {C S : ℝ≥0} [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- **Connections near one with a gap have a gap**, if all components have infinite volume. -/
theorem HasGap.exists_hasGap (h : F.HasGap A C) (hS : PropertyP.IsSobolevPiece I T.frame univ S)
    (hτ : IsExhaustion T.frame τ) (hv : ∀ U : Set M, IsClopen U → U.Nonempty → T.volume U = ⊤)
    (hA : F.IsConnection A) (hB : F.IsConnection B) (hAB : MemLp (fun x => B x - A x) 4 T.volume) :
    ∃ C', F.HasGap B C' := by
  set δ : ℝ≥0 := (4 * ((S + 1) * (C ^ 2 + 1)))⁻¹
  have hδ : 0 < δ := by positivity
  obtain ⟨t, ht⟩ := ((PropertyP.tendsto_eLpNorm_indicator_le hτ.contMDiff.continuous.measurable
    four_ne_zero ENNReal.ofNat_ne_top hAB).eventually_le_const (ENNReal.coe_pos.2 hδ)).exists
  set Ω : Set M := {x | t ≤ τ x}
  have hΩ : MeasurableSet Ω := measurableSet_le measurable_const hτ.contMDiff.continuous.measurable
  set A' := A + Ω.indicator fun x => B x - A x
  have h1 : F.HasGap A' (2 * C) := by
    refine h.of_near hS (fun K hK => hA.1.memLp_restrict ∞ hK) (fun K hK => ?_) ?_ hA.2
      (δ := δ) ?_ ?_
    · exact (hA.1.memLp_restrict ∞ hK).add ((hB.1.memLp_restrict ∞ hK).sub
        (hA.1.memLp_restrict ∞ hK) |>.indicator hΩ)
    · rw [add_sub_cancel_left]
      exact hAB.1.indicator hΩ
    · rwa [add_sub_cancel_left]
    · rw [mul_left_comm, inv_mul_cancel₀ (by positivity)]
  have hF := (F.recentre hB.1).isInvariant_imaginary
  have h2 (w : M → imaginary) (x : M) : ‖(MetricBundle.restrict hF).gradient w x‖ =
      ‖F.covForm B (fun x => (w x : ℍ[ℝ])) x‖ := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
    exact congrArg (fun p : ℍ[ℝ] => ‖p‖ ^ 2) ((MetricBundle.coe_deriv_restrict hF i w x).trans
      (deriv_recentre hB.1 i _ x))
  obtain ⟨D, hD⟩ := (MetricBundle.restrict hF).exists_eLpNorm_le_of_far hτ hv (C := 2 * C) (t := t)
      fun w hw hc hw0 => by
        have h3 := h1 (fun x => (w x : ℍ[ℝ])) ⟨(MetricBundle.isSmooth_restrict hF).1 hw,
          hc.comp_left (g := ((↑) : imaginary → ℍ[ℝ])) rfl, fun x => (w x).2⟩
        refine h3.trans_eq (congrArg _ (eLpNorm_congr_norm_ae (ae_of_all _ fun x => ?_)))
        rw [h2]
        refine congrArg norm (PiLp.ext fun i => ?_)
        rw [covForm_apply, covForm_apply]
        by_cases hx : x ∈ Ω
        · have h4 : A' x = B x := (congrArg (A x + ·) (indicator_of_mem hx _)).trans
            (add_sub_cancel _ _)
          rw [h4]
        · simp [hw0 x (le_of_lt (not_le.1 hx)), Ring.lie_def]
  refine ⟨D, fun φ hφ => ?_⟩
  have h3 := hD (fun x => ⟨φ x, hφ.re_eq_zero x⟩)
    ((MetricBundle.isSmooth_restrict hF).2 hφ.isSmooth)
      (hφ.hasCompactSupport.mono fun x hx h0 => hx (Subtype.ext h0))
  exact h3.trans_eq (congrArg _ (eLpNorm_congr_norm_ae (ae_of_all _ fun x => h2 _ x)))

end QuaternionBundle

end FurtherProofs.InstantonKnot
