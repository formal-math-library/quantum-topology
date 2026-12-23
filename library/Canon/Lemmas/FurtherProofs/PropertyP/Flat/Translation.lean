/-
Functions are bounded by their derivatives along a field whose flow leads to an odd translation.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.PathMajorant
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-!
# Translations along the fields of a frame

If the flow of a field of a frame preserves the volume and leads after some time to the action of
an element of a group, a function differs from its translate by at most the norm of its derivative
along the field.

## Main definition

* `FurtherProofs.PropertyP.IsTranslation e p ℓ g Θ`: the motion `Θ` along the field `p` leads to
  the action of `g`.

## Main result

* `FurtherProofs.PropertyP.IsTranslation.eLpNorm_sub_le`: the estimate.
-/

open scoped Manifold ContDiff ENNReal Quaternion
open Set Manifold MeasureTheory
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] {G : Type*} [Group G] [MulAction G M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- The maps `Θ s` preserve the volume and move every point along the field `p` with speed `ℓ`,
and `Θ 1` is the action of `g`. -/
structure IsTranslation (e : ι → (x : M) → TangentSpace I x) (p : ι) (ℓ : ℝ) (g : G)
    (Θ : ℝ → M → M) : Prop where
  continuous : Continuous fun z : ℝ × M => Θ z.1 z.2
  isMIntegralCurve (x : M) : IsMIntegralCurve (fun s => Θ s x) fun y => ℓ • e p y
  zero (x : M) : Θ 0 x = x
  one (x : M) : Θ 1 x = g • x
  measurePreserving (s : ℝ) : MeasurePreserving (Θ s) (frameVolume e) (frameVolume e)

variable {p : ι} {ℓ : ℝ} {g : G} {Θ : ℝ → M → M} (h : IsTranslation e p ℓ g Θ)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

namespace IsTranslation

include h

omit [CompleteSpace V] in
/-- The derivative of a function along the motion. -/
theorem hasDerivAt_comp {w : M → V} (hw : MDifferentiable I 𝓘(ℝ, V) w) (x : M) (s : ℝ) :
    HasDerivAt (fun s => w (Θ s x)) (ℓ • frameDeriv e p w (Θ s x)) s := by
  have h1 := (hw (Θ s x)).hasMFDerivAt.comp s (h.isMIntegralCurve x s)
  let L : ℝ →L[ℝ] V := (mfderiv I 𝓘(ℝ, V) w (Θ s x) : E →L[ℝ] V).comp
    ((1 : ℝ →L[ℝ] ℝ).smulRight (ℓ • e p (Θ s x) : E))
  have h2 : HasFDerivAt (fun s => w (Θ s x)) L s := hasMFDerivAt_iff_hasFDerivAt.1 h1
  have h3 : L 1 = ℓ • frameDeriv e p w (Θ s x) := by
    show (mfderiv I 𝓘(ℝ, V) w (Θ s x) : E →L[ℝ] V) ((1 : ℝ) • (ℓ • e p (Θ s x) : E)) = _
    rw [one_smul]
    exact (mfderiv I 𝓘(ℝ, V) w (Θ s x)).map_smul ℓ _
  exact h3 ▸ h2.hasDerivAt

/-- The difference of a function and its translate at a point. -/
theorem enorm_sub_le {w : M → V} (hw : ContMDiff I 𝓘(ℝ, V) 1 w)
    (he : Continuous fun x => (⟨x, e p x⟩ : TangentBundle I M)) (x : M) :
    ‖w (g • x) - w x‖ₑ ≤ ∫⁻ s in Icc (0 : ℝ) 1, ‖ℓ • frameDeriv e p w (Θ s x)‖ₑ := by
  have hd : Continuous (frameDeriv e p w) := continuous_frameDeriv he hw (by simp)
  have hc : Continuous fun s => ℓ • frameDeriv e p w (Θ s x) :=
    (hd.comp (h.continuous.comp (Continuous.prodMk_left x))).const_smul ℓ
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun s _ => h.hasDerivAt_comp (hw.mdifferentiable (by simp)) x s) (hc.intervalIntegrable 0 1)
  rw [h.one, h.zero] at h1
  rw [← h1, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact enorm_integral_le_lintegral_enorm _

/-- **A function differs from its translate by at most its derivative along the field.** -/
theorem eLpNorm_sub_le [T2Space M] [SigmaCompactSpace M] (he : IsLocalFrameOn I E ∞ e univ)
    {w : M → V} (hw : ContMDiff I 𝓘(ℝ, V) 1 w) {r : ℝ≥0∞} (hr : 1 ≤ r) (hr' : r ≠ ⊤) :
    eLpNorm (fun x => w (g • x) - w x) r (frameVolume e) ≤
      ‖ℓ‖ₑ * eLpNorm (frameDeriv e p w) r (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hep := (contMDiff_totalSpace_of_isLocalFrameOn he p).continuous
  have hd : Continuous (frameDeriv e p w) := continuous_frameDeriv hep hw (by simp)
  have hU : Measurable fun z : ℝ × M => ‖ℓ • frameDeriv e p w (Θ z.1 z.2)‖ₑ :=
    ((hd.comp h.continuous).const_smul ℓ).enorm.measurable
  have hν : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  refine (eLpNorm_mono_enorm (g := fun x => ∫⁻ s in Icc (0 : ℝ) 1,
    ‖ℓ • frameDeriv e p w (Θ s x)‖ₑ) fun x => by simpa using h.enorm_sub_le hw hep x).trans
      ((eLpNorm_lintegral_le hU hr).trans_eq ?_)
  have h0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  rw [← eLpNorm_const_smul, eLpNorm_eq_lintegral_rpow_enorm_toReal h0 hr',
    eLpNorm_eq_lintegral_rpow_enorm_toReal h0 hr', lintegral_prod _ (by fun_prop)]
  have h1 : ∀ s, ∫⁻ x, ‖‖ℓ • frameDeriv e p w (Θ s x)‖ₑ‖ₑ ^ r.toReal ∂frameVolume e =
      ∫⁻ x, ‖(ℓ • frameDeriv e p w) x‖ₑ ^ r.toReal ∂frameVolume e := fun s =>
    (h.measurePreserving s).lintegral_comp (f := fun x => ‖ℓ • frameDeriv e p w x‖ₑ ^ r.toReal)
      ((hd.const_smul ℓ).enorm.measurable.pow_const _)
  simp only [h1, lintegral_const, measure_univ, mul_one]

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {he : IsLocalFrameOn I E ∞ e univ} {q : G → ℍ[ℝ]} {τ : M → ℝ}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The estimate for functions of class `L²_1`. -/
theorem norm_compMeasurePreserving_sub_le (hτ : IsExhaustion e τ) (ht : IsTwist e q)
    (J : ↥(frameSobolevJets W he)) :
    ‖Lp.compMeasurePreserving _ (ht.measurePreserving g) (jetValue he W J) - jetValue he W J‖ ≤
      |ℓ| * ‖jetDeriv he W p J‖ := by
  refine hτ.induction_on_smooth (isClosed_le (((Lp.isometry_compMeasurePreserving
    (ht.measurePreserving g)).continuous.comp (jetValue he W).continuous).sub
      (jetValue he W).continuous).norm ((jetDeriv he W p).continuous.norm.const_mul _))
    (fun J w hw hwc hJ => ?_) J
  have h1 : jetValue he W J =ᵐ[frameVolume e] w := by
    filter_upwards [coeFn_jetValue he J, hJ] with x hx hx'
    rw [hx, hx']
  have h2 : jetDeriv he W p J =ᵐ[frameVolume e] frameDeriv e p w := by
    filter_upwards [coeFn_jetDeriv (he := he) p J, hJ] with x hx hx'
    rw [hx, hx']
  have h3 : Lp.compMeasurePreserving _ (ht.measurePreserving g) (jetValue he W J) -
      jetValue he W J =ᵐ[frameVolume e] fun x => w (g • x) - w x := by
    filter_upwards [Lp.coeFn_sub (Lp.compMeasurePreserving _ (ht.measurePreserving g)
        (jetValue he W J)) (jetValue he W J), h1,
      Lp.coeFn_compMeasurePreserving (jetValue he W J) (ht.measurePreserving g),
      (ht.measurePreserving g).quasiMeasurePreserving.ae_eq_comp h1] with x a1 a2 a3 a4
    rw [a1, Pi.sub_apply, a3, a4, a2]
    rfl
  have h4 : eLpNorm (frameDeriv e p w) 2 (frameVolume e) ≠ ⊤ :=
    (eLpNorm_congr_ae h2).symm.trans_ne (Lp.memLp _).2.ne
  show ‖Lp.compMeasurePreserving _ (ht.measurePreserving g) (jetValue he W J) - jetValue he W J‖ ≤
    |ℓ| * ‖jetDeriv he W p J‖
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae h3, eLpNorm_congr_ae h2]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top enorm_ne_top h4)
    (h.eLpNorm_sub_le he (hw.of_le (by simp)) one_le_two ENNReal.ofNat_ne_top)).trans_eq ?_
  rw [ENNReal.toReal_mul, toReal_enorm, Real.norm_eq_abs]

end IsTranslation

end FurtherProofs.PropertyP
