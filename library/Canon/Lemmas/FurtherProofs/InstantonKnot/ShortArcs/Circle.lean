/-
Connections with little curvature on a family of discs.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SegmentCurvature
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Connections on a family of discs

The holonomy around a disc differs from 1 by at most the integral of the curvature over the disc.
So in a family of discs with little curvature one of the holonomies is near 1.

## Main result

* `FurtherProofs.InstantonKnot.exists_norm_transport_circleMap_sub_one_sq_le`: the circle.
-/

open scoped Quaternion Real ContDiff
open Set Metric MeasureTheory
open FurtherProofs.PropertyP FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- An integral over the disc in polar coordinates. -/
private theorem integral_disc {f : ℂ → ℝ} (hf : Continuous f) :
    ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, 2 * π * t * f (circleMap 0 t (2 * π * s)) =
      ∫ z in closedBall (0 : ℂ) 1, f z := by
  have hc : Continuous fun p : ℝ × ℝ => p.2 * f (circleMap 0 p.2 p.1) := by
    unfold circleMap
    fun_prop
  let G : ℝ → ℝ := fun θ => ∫ t in (0 : ℝ)..1, t * f (circleMap 0 t θ)
  have hG : Function.Periodic G (2 * π) := fun θ => by
    simp only [G, periodic_circleMap 0 _ θ]
  have h1 : ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, 2 * π * t * f (circleMap 0 t (2 * π * s)) =
      ∫ θ in (-π)..π, G θ := by
    have h2 := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1) (f := G) (2 * π)
    have h3 := hG.intervalIntegral_add_eq 0 (-π)
    rw [mul_zero, mul_one] at h2
    rw [zero_add, show -π + 2 * π = π by ring, ← h2] at h3
    rw [← h3, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [G, ← intervalIntegral.integral_const_mul, mul_assoc]
  rw [h1, ← integral_indicator isClosed_closedBall.measurableSet,
    ← Complex.integral_comp_polarCoord_symm]
  have h2 : ∀ p ∈ polarCoord.target,
      p.1 • indicator (closedBall 0 1) f (Complex.polarCoord.symm p) = indicator (Iic 1 ×ˢ univ)
        (fun p : ℝ × ℝ => p.1 * f (circleMap 0 p.1 p.2)) p := fun p hp => by
    have h3 : Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
      rw [Complex.polarCoord_symm_apply, circleMap_zero, Complex.exp_mul_I]
      push_cast
      ring
    have h4 : 0 < p.1 := hp.1
    by_cases h5 : p.1 ≤ 1
    · rw [indicator_of_mem, indicator_of_mem, h3, smul_eq_mul]
      · exact ⟨h5, mem_univ _⟩
      · rw [mem_closedBall_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos h4]
        exact h5
    · rw [indicator_of_notMem, indicator_of_notMem, smul_zero]
      · exact fun h => h5 h.1
      · rw [mem_closedBall_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos h4]
        exact h5
  have h3 : polarCoord.target ∩ Iic 1 ×ˢ univ = Ioc 0 1 ×ˢ Ioo (-π) π := by
    rw [polarCoord_target, prod_inter_prod, Ioi_inter_Iic, inter_univ]
  have h4 : IntegrableOn (fun p : ℝ × ℝ => p.2 * f (circleMap 0 p.2 p.1)) (Ioo (-π) π ×ˢ Ioc 0 1) :=
    (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioc_subset_Icc_self)
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet h2,
    setIntegral_indicator (measurableSet_Iic.prod .univ), h3, Measure.volume_eq_prod,
    ← setIntegral_prod_swap, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo]
  refine Eq.trans ?_ (setIntegral_prod _ h4).symm
  simp only [G, intervalIntegral.integral_of_le zero_le_one]

variable {α : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℍ[ℝ]}

/-- The curvature along the discs is continuous. -/
private theorem continuous_norm_formCurvature (hα : IsConnectionOn α univ) :
    Continuous fun p => ‖formCurvature α p (1, 0) (Complex.I, 0)‖ := by
  have h := contDiffOn_univ.1 hα.contDiffOn
  have h' := h.continuous_fderiv (by simp)
  have h'' := h.continuous
  unfold formCurvature
  simp only [Ring.lie_def]
  fun_prop

/-- The curvature in polar coordinates. -/
private theorem norm_formCurvature_circleMap (p : ℂ × ℂ) (t θ : ℝ) :
    ‖formCurvature α p (2 * π * (circleMap 0 t θ * Complex.I), 0) (circleMap 0 1 θ, 0)‖ =
      2 * π * |t| * ‖formCurvature α p (1, 0) (Complex.I, 0)‖ := by
  have h1 : ((2 * π * (circleMap 0 t θ * Complex.I), 0) : ℂ × ℂ) =
      (2 * π * t) • ((-Real.sin θ) • ((1, 0) : ℂ × ℂ) + Real.cos θ • (Complex.I, 0)) := by
    ext1
    · simp [circleMap_zero, Complex.exp_mul_I]
      linear_combination 2 * π * t * Complex.sin θ * Complex.I_sq
    · simp
  have h2 : ((circleMap 0 1 θ, 0) : ℂ × ℂ) =
      Real.cos θ • ((1, 0) : ℂ × ℂ) + Real.sin θ • (Complex.I, 0) := by
    ext1
    · simp [circleMap_zero, Complex.exp_mul_I]
    · simp
  have h3 : formCurvature α p (2 * π * (circleMap 0 t θ * Complex.I), 0) (circleMap 0 1 θ, 0) =
      (-(2 * π * t)) • formCurvature α p (1, 0) (Complex.I, 0) := by
    have h4 (v : ℂ × ℂ) : formCurvature α p v (Real.cos θ • ((1, 0) : ℂ × ℂ) +
        Real.sin θ • (Complex.I, 0)) = Real.cos θ • formCurvature α p v (1, 0) +
          Real.sin θ • formCurvature α p v (Complex.I, 0) := by
      rw [formCurvature_swap, formCurvature_add_left, formCurvature_smul_left,
        formCurvature_smul_left, formCurvature_swap α p v, formCurvature_swap α p v]
      module
    have h5 (v : ℂ × ℂ) : formCurvature α p v v = 0 := by
      simpa using formCurvature_smul_smul α p v 1 1
    rw [h1, h2, formCurvature_smul_left, formCurvature_add_left, formCurvature_smul_left,
      formCurvature_smul_left, h4, h4, h5, h5, formCurvature_swap α p (1, 0) (Complex.I, 0)]
    linear_combination (norm := module) (-(2 * π * t)) • Real.sin_sq_add_cos_sq θ •
      formCurvature α p (1, 0) (Complex.I, 0)
  rw [h3, norm_smul, norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]

/-- **The holonomy around a disc** is near 1 if there is little curvature on the disc. -/
private theorem norm_transport_circleMap_sub_one_le (hα : IsConnectionOn α univ) (w : ℂ) :
    ‖transport (fun t => α (circleMap 0 1 (2 * π * t), w)
        (2 * π * (circleMap 0 1 (2 * π * t) * Complex.I), 0)) 1 - 1‖ ≤
      ∫ z in closedBall (0 : ℂ) 1, ‖formCurvature α (z, w) (1, 0) (Complex.I, 0)‖ := by
  let σ : ℝ × ℝ → ℂ × ℂ := fun x => (circleMap 0 x.2 (2 * π * x.1), w)
  have hσ : ContDiff ℝ ∞ σ := by
    have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ => (x.2 : ℂ) :=
      Complex.ofRealCLM.contDiff.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ => ((2 * π * x.1 : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)
    exact (contDiff_const.add (h1.mul (h2.mul contDiff_const).cexp)).prodMk contDiff_const
  let β : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℍ[ℝ] := fun x => (α (σ x)).comp (fderiv ℝ σ x)
  have hαc : ContDiff ℝ ∞ α := contDiffOn_univ.1 hα.contDiffOn
  have hβ : IsConnectionOn β univ := ⟨contDiffOn_univ.2 ((hαc.comp hσ).clm_comp
    (hσ.fderiv_right (by simp))), fun x v _ => hα.re _ _ (mem_univ _)⟩
  have hd {c : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ} (hc : HasDerivAt c v t) :
      HasDerivAt (σ ∘ c) (fderiv ℝ σ (c t) v) t :=
    (hσ.differentiable (by simp) (c t)).hasFDerivAt.comp_hasDerivAt t hc
  have h1 (s t : ℝ) : fderiv ℝ σ (s, t) (1, 0) =
      (2 * π * (circleMap 0 t (2 * π * s) * Complex.I), 0) := by
    have h := (hasDerivAt_circleMap 0 t (2 * π * s)).scomp s ((hasDerivAt_id s).const_mul (2 * π))
    refine (hd (c := fun s => (s, t)) ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))).unique
      ((h.prodMk (hasDerivAt_const s w)).congr_deriv ?_)
    simp
  have h2 (s t : ℝ) : fderiv ℝ σ (s, t) (0, 1) = (circleMap 0 1 (2 * π * s), 0) := by
    have h : HasDerivAt (fun t => circleMap 0 t (2 * π * s)) (circleMap 0 1 (2 * π * s)) t := by
      simpa [circleMap] using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const
        (Complex.exp ((2 * π * s : ℝ) * Complex.I))
    exact (hd (c := fun t => (s, t)) ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))).unique
      (h.prodMk (hasDerivAt_const t w))
  have h3 : (fun s => β (s, 0) (1, 0)) = 0 := funext fun s => by
    show α (σ (s, 0)) (fderiv ℝ σ (s, 0) (1, 0)) = 0
    rw [h1, circleMap_zero_radius]
    simp
    exact map_zero _
  have h4 : (fun s => β (s, 1) (1, 0)) = fun t => α (circleMap 0 1 (2 * π * t), w)
      (2 * π * (circleMap 0 1 (2 * π * t) * Complex.I), 0) := funext fun s =>
    congrArg (α (σ (s, 1))) (h1 s 1)
  have h5 : (fun t => β (1, t) (0, 1)) = fun t => β (0, t) (0, 1) := funext fun t => by
    show α (σ (1, t)) (fderiv ℝ σ (1, t) (0, 1)) = α (σ (0, t)) (fderiv ℝ σ (0, t) (0, 1))
    rw [h2, h2]
    have h (r : ℝ) : circleMap 0 r (2 * π * 1) = circleMap 0 r (2 * π * 0) := by
      simpa using periodic_circleMap 0 r 0
    simp only [σ, h]
  have h6 := norm_transport_mul_sub_le hβ
  set R := transport (fun t => β (0, t) (0, 1)) 1 with hR
  have h7 : ‖R‖ = 1 :=
    (hβ.isImaginaryPath (c := fun t => (0, t)) (by fun_prop) (0, 1)).norm_transport 1
  rw [h3, h4, h5, transport_const_zero, mul_one, ← one_sub_mul, norm_mul, h7, mul_one,
    norm_sub_rev] at h6
  refine h6.trans_eq (Eq.trans ?_ (integral_disc ((continuous_norm_formCurvature hα).comp
    (by fun_prop : Continuous fun z : ℂ => (z, w)))))
  refine intervalIntegral.integral_congr fun s _ => intervalIntegral.integral_congr fun t ht => ?_
  have h9 : 0 ≤ t := by
    rw [uIcc_of_le zero_le_one] at ht
    exact ht.1
  rw [formCurvature_comp (φ := σ) (hαc.differentiable (by simp) _)
    (hσ.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) (.of_forall fun _ => rfl), h1, h2,
    norm_formCurvature_circleMap, abs_of_nonneg h9]

private theorem measureReal_disc : volume.real (closedBall (0 : ℂ) 1) = π := by
  simp [Measure.real, Complex.volume_closedBall]

/-- The inequality of Cauchy and Schwarz on the disc. -/
private theorem sq_integral_disc_le {f : ℂ → ℝ} (hf : Continuous f) :
    (∫ z in closedBall (0 : ℂ) 1, f z) ^ 2 ≤ π * ∫ z in closedBall (0 : ℂ) 1, f z ^ 2 := by
  set a := ∫ z in closedBall (0 : ℂ) 1, f z with ha
  have hi {g : ℂ → ℝ} (hg : Continuous g) : IntegrableOn g (closedBall (0 : ℂ) 1) :=
    hg.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)
  have h1 : 0 ≤ ∫ z in closedBall (0 : ℂ) 1, (π * f z - a) ^ 2 :=
    integral_nonneg fun z => sq_nonneg _
  have h2 : ∫ z in closedBall (0 : ℂ) 1, (π * f z - a) ^ 2 =
      π ^ 2 * (∫ z in closedBall (0 : ℂ) 1, f z ^ 2) - 2 * π * a * a + a ^ 2 * π := by
    have h3 (z : ℂ) : (π * f z - a) ^ 2 = π ^ 2 * f z ^ 2 - 2 * π * a * f z + a ^ 2 := by ring
    have i1 : IntegrableOn (fun z => π ^ 2 * f z ^ 2) (closedBall (0 : ℂ) 1) := hi (by fun_prop)
    have i2 : IntegrableOn (fun z => 2 * π * a * f z) (closedBall (0 : ℂ) 1) := hi (by fun_prop)
    simp only [h3]
    refine (integral_add (i1.sub i2) (hi continuous_const)).trans ?_
    rw [integral_sub' i1 i2, integral_const_mul, integral_const_mul, setIntegral_const,
      measureReal_disc, smul_eq_mul, mul_comm π (a ^ 2)]
  rw [h2] at h1
  have h3 : 0 ≤ π * (π * (∫ z in closedBall (0 : ℂ) 1, f z ^ 2) - a ^ 2) := by linarith
  linarith [nonneg_of_mul_nonneg_right h3 Real.pi_pos]

/-- **A family of discs.**  A connection has a small holonomy around one of the circles, if it has
little curvature on the discs. -/
theorem exists_norm_transport_circleMap_sub_one_sq_le (hα : IsConnectionOn α univ) :
    ∃ w ∈ closedBall (0 : ℂ) 1, ‖transport (fun t => α (circleMap 0 1 (2 * π * t), w)
        (2 * π * (circleMap 0 1 (2 * π * t) * Complex.I), 0)) 1 - 1‖ ^ 2 ≤
      ∫ p in closedBall (0 : ℂ × ℂ) 1, ‖formCurvature α p (1, 0) (Complex.I, 0)‖ ^ 2 := by
  have hF := continuous_norm_formCurvature hα
  have hD := isCompact_closedBall (0 : ℂ) 1
  have hc : Continuous fun w => ∫ z in closedBall (0 : ℂ) 1,
      ‖formCurvature α (z, w) (1, 0) (Complex.I, 0)‖ ^ 2 :=
    continuous_parametric_integral_of_continuous ((hF.comp continuous_swap).pow 2) hD
  obtain ⟨w, hw, h⟩ := exists_le_setAverage (μ := volume) (s := closedBall (0 : ℂ) 1)
    (f := fun w => π * ∫ z in closedBall (0 : ℂ) 1,
      ‖formCurvature α (z, w) (1, 0) (Complex.I, 0)‖ ^ 2)
    (measure_closedBall_pos volume 0 one_pos).ne' measure_closedBall_lt_top.ne
    ((continuous_const.mul hc).continuousOn.integrableOn_compact hD)
  refine ⟨w, hw, (pow_le_pow_left₀ (norm_nonneg _) (norm_transport_circleMap_sub_one_le hα w)
    2).trans ((sq_integral_disc_le (hF.comp (by fun_prop : Continuous fun z => (z, w)))).trans
      (h.trans_eq ?_))⟩
  rw [setAverage_eq, measureReal_disc, integral_const_mul, smul_eq_mul, inv_mul_cancel_left₀
    Real.pi_ne_zero, ← Prod.mk_zero_zero, ← closedBall_prod_same, Measure.volume_eq_prod,
    ← setIntegral_prod_swap]
  exact (setIntegral_prod _ (((hF.comp continuous_swap).pow 2).continuousOn.integrableOn_compact
    (hD.prod hD))).symm

end FurtherProofs.InstantonKnot
