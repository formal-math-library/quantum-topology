/-
The curvature of connections on a sphere that is glued from two discs.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SegmentCurvature
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The curvature of a connection without flat rivals

A bundle on the sphere is glued from two discs by a path of unit quaternions which changes its sign
on the way round the equator.  It has no flat connection: the integral of the norm of the curvature
is at least `π`.

## Main results

* `FurtherProofs.InstantonKnot.pi_le_integral_norm_deriv`: paths on the unit sphere between
  opposite points.
* `FurtherProofs.InstantonKnot.pi_le_integral_norm_planeCurvature`: the estimate.
-/

open scoped Quaternion ContDiff RealInnerProductSpace Topology
open Set MeasureTheory Metric Real Filter
open Complex (I exp)

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP PropertyP.Local

/-- A path on the unit sphere between opposite points is at least as long as half a circle. -/
theorem pi_le_integral_norm_deriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f f' : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Icc a b)) (h1 : ∀ t ∈ Icc a b, ‖f t‖ = 1) (h : f b = -f a) :
    π ≤ ∫ t in a..b, ‖f' t‖ := by
  have ha : ‖f a‖ = 1 := h1 a (left_mem_Icc.2 hab)
  have h2 : ∀ t ∈ Icc a b, |⟪f a, f t⟫| ≤ 1 := fun t ht =>
    (abs_real_inner_le_norm _ _).trans_eq (by rw [ha, h1 t ht, one_mul])
  -- the angle, flattened at the poles
  have h3 : ∀ c ∈ Ioo (0 : ℝ) 1, 2 * arcsin c ≤ ∫ t in a..b, ‖f' t‖ := fun c hc => by
    have h4 : ∀ t ∈ Icc a b, |c * ⟪f a, f t⟫| < 1 := fun t ht => by
      rw [abs_mul, abs_of_pos hc.1]
      exact (mul_le_of_le_one_right hc.1.le (h2 t ht)).trans_lt hc.2
    have h5 : ∀ t ∈ Icc a b, HasDerivAt (fun t => arcsin (c * ⟪f a, f t⟫))
        (1 / √(1 - (c * ⟪f a, f t⟫) ^ 2) * (c * ⟪f a, f' t⟫)) t := fun t ht => by
      have h6 := abs_lt.1 (h4 t ht)
      have h7 : HasDerivAt (fun t => c * ⟪f a, f t⟫) (c * ⟪f a, f' t⟫) t := by
        simpa using ((hasDerivAt_const t (f a)).inner ℝ (hf t ht)).const_mul c
      exact (hasDerivAt_arcsin h6.1.ne' h6.2.ne).comp t h7
    have h8 := norm_sub_le_integral_of_norm_deriv_le_of_le (B := fun t => ‖f' t‖) hab
      (fun t ht => (h5 t ht).continuousAt.continuousWithinAt)
      (fun t ht => (h5 t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
      (.of_forall fun t ht => by
        have ht' := Ioo_subset_Icc_self ht
        -- the velocity is orthogonal to the path
        have h9 : ⟪f t, f' t⟫ = 0 := by
          have h10 := (hf t ht').inner ℝ (hf t ht')
          have h11 : (fun s => ⟪f s, f s⟫) =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
            filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
            rw [real_inner_self_eq_norm_sq, h1 s hs, one_pow]
          have h12 := (h10.congr_of_eventuallyEq h11.symm).unique (hasDerivAt_const t 1)
          rw [real_inner_comm (f t) (f' t)] at h12
          linarith
        have h13 : ⟪f a, f' t⟫ ^ 2 ≤ (1 - ⟪f a, f t⟫ ^ 2) * ‖f' t‖ ^ 2 := by
          have h14 : ⟪f a, f' t⟫ = ⟪f a - ⟪f a, f t⟫ • f t, f' t⟫ := by
            rw [inner_sub_left, real_inner_smul_left, h9, mul_zero, sub_zero]
          have h15 : ‖f a - ⟪f a, f t⟫ • f t‖ ^ 2 = 1 - ⟪f a, f t⟫ ^ 2 := by
            rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, ha, h1 t ht', mul_one,
              Real.norm_eq_abs, sq_abs]
            ring
          rw [h14, ← h15, ← mul_pow]
          exact sq_le_sq' (neg_le_of_abs_le (abs_real_inner_le_norm _ _)) (real_inner_le_norm _ _)
        have h16 := h4 t ht'
        have h17 : 0 < 1 - (c * ⟪f a, f t⟫) ^ 2 := by
          rw [sub_pos, sq_lt_one_iff_abs_lt_one]
          exact h16
        rw [(h5 t ht').deriv, one_div, norm_mul, norm_inv, Real.norm_of_nonneg (sqrt_nonneg _),
          inv_mul_le_iff₀ (sqrt_pos.2 h17), Real.norm_eq_abs]
        refine abs_le_of_sq_le_sq ?_ (mul_nonneg (sqrt_nonneg _) (norm_nonneg _))
        rw [mul_pow, mul_pow, sq_sqrt h17.le]
        have h18 : c ^ 2 * ⟪f a, f' t⟫ ^ 2 ≤ c ^ 2 * ((1 - ⟪f a, f t⟫ ^ 2) * ‖f' t‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h13 (sq_nonneg c)
        have h19 : c ^ 2 ≤ 1 := pow_le_one₀ hc.1.le hc.2.le
        nlinarith [sq_nonneg ‖f' t‖])
      (by
        rw [← uIcc_of_le hab] at hf'
        exact hf'.norm.intervalIntegrable)
    rw [h, inner_neg_right, real_inner_self_eq_norm_sq, ha, one_pow, mul_neg, mul_one, arcsin_neg,
      Real.norm_eq_abs, abs_sub_comm] at h8
    exact (by linarith [le_abs_self (arcsin c - -arcsin c)] : _ ≤ _).trans h8
  -- the flattening tends to zero
  have h4 : Tendsto (fun c => 2 * arcsin c) (𝓝[<] 1) (𝓝 (2 * arcsin 1)) :=
    (continuous_arcsin.continuousAt.tendsto.const_mul 2).mono_left nhdsWithin_le_nhds
  rw [arcsin_one, mul_div_cancel₀ _ two_ne_zero] at h4
  exact le_of_tendsto h4 (eventually_of_mem (Ioo_mem_nhdsLT one_pos) h3)

/-- The curvature of the connection `d + a` on the plane. -/
def planeCurvature (a : ℂ → ℂ →L[ℝ] ℍ[ℝ]) (z : ℂ) : ℍ[ℝ] :=
  fderiv ℝ a z 1 I - fderiv ℝ a z I 1 + ⁅a z 1, a z I⁆

theorem planeCurvature_eq (a : ℂ → ℂ →L[ℝ] ℍ[ℝ]) (z : ℂ) :
    planeCurvature a z = formCurvature a z 1 I := rfl

/-- The curvature in two directions is that in the directions `1` and `I` times their area. -/
theorem formCurvature_eq_smul (a : ℂ → ℂ →L[ℝ] ℍ[ℝ]) (z v w : ℂ) :
    formCurvature a z v w = (v.re * w.im - v.im * w.re) • planeCurvature a z := by
  have h : ∀ v : ℂ, v = v.re • 1 + v.im • I := fun v => by
    simp [Complex.real_smul]
  conv_lhs => rw [h v, h w]
  simp only [formCurvature, planeCurvature, map_add, map_smul, Ring.lie_def, add_apply, smul_apply]
  simp only [smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, smul_smul,
    sub_smul]
  module

theorem continuous_planeCurvature {a : ℂ → ℂ →L[ℝ] ℍ[ℝ]} (ha : ContDiff ℝ ∞ a) :
    Continuous (planeCurvature a) := by
  have h1 := ha.continuous_fderiv (by simp)
  have h2 := ha.continuous
  unfold planeCurvature
  simp only [Ring.lie_def]
  fun_prop

/-- **Polar coordinates** for the closed unit disc. -/
theorem setIntegral_closedBall_eq {f : ℂ → ℝ} (hf : Continuous f) :
    ∫ z in closedBall 0 1, f z = ∫ t in -π..π, ∫ r in (0 : ℝ)..1, r * f (r * exp (t * I)) := by
  have hg : Continuous fun p : ℝ × ℝ => p.1 * f (p.1 * exp (p.2 * I)) := by fun_prop
  have h1 : ∫ z in closedBall 0 1, f z =
      ∫ p in Ioc (0 : ℝ) 1 ×ˢ Ioo (-π) π, p.1 * f (p.1 * exp (p.2 * I)) := by
    rw [← integral_indicator measurableSet_closedBall, ← Complex.integral_comp_polarCoord_symm,
      polarCoord_target, setIntegral_congr_fun
        (g := (Ioc (0 : ℝ) 1 ×ˢ univ).indicator fun p : ℝ × ℝ => p.1 * f (p.1 * exp (p.2 * I)))
        (measurableSet_Ioi.prod measurableSet_Ioo) ?_,
      setIntegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ), prod_inter_prod,
      inter_univ, inter_eq_right.2 (show Ioc (0 : ℝ) 1 ⊆ Ioi 0 from fun r hr => hr.1)]
    intro p hp
    have h2 : Complex.polarCoord.symm p = p.1 * exp (p.2 * I) := by
      simp [Complex.exp_mul_I]
    have h3 : (p.1 * exp (p.2 * I) : ℂ) ∈ closedBall 0 1 ↔ p ∈ Ioc (0 : ℝ) 1 ×ˢ univ := by
      simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos (mem_Ioi.1 hp.1), mem_Ioi.1 hp.1]
    simp only [h2, indicator, h3, smul_eq_mul, mul_ite, mul_zero]
  have h2 : IntegrableOn (fun p : ℝ × ℝ => p.1 * f (p.1 * exp (p.2 * I)))
      (Ioc (0 : ℝ) 1 ×ˢ Ioo (-π) π) :=
    (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  rw [h1, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ (by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]),
    intervalIntegral.integral_of_le (neg_le_self pi_pos.le), restrict_Ioo_eq_restrict_Ioc]
  simp only [intervalIntegral.integral_of_le zero_le_one]

/-- **Radial gauge.**  A frame along the unit circle, parallel along the rays, in which the
connection is bounded by the curvature. -/
theorem exists_radial_frame {a : ℂ → ℂ →L[ℝ] ℍ[ℝ]} (ha : ContDiff ℝ ∞ a)
    (ha0 : ∀ z v, (a z v).re = 0) :
    ∃ g g' : ℝ → ℍ[ℝ], Continuous g' ∧ (∀ t, HasDerivAt g (g' t) t) ∧ (∀ t, ‖g t‖ = 1) ∧
      (∀ t, g (t + 2 * π) = g t) ∧ ∀ t : ℝ, ‖a (exp (t * I)) (I * exp (t * I)) * g t + g' t‖ ≤
        ∫ r in (0 : ℝ)..1, r * ‖planeCurvature a (r * exp (t * I))‖ := by
  let σ : ℝ × ℝ → ℂ := fun x => x.2 * exp (x.1 * I)
  have hσ : ContDiff ℝ ∞ σ :=
    (Complex.ofRealCLM.contDiff.comp contDiff_snd).mul
      (((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp)
  let β : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℍ[ℝ] := fun x => (a (σ x)).comp (fderiv ℝ σ x)
  have hβ : IsConnectionOn β univ :=
    ⟨((ha.comp hσ).clm_comp (hσ.fderiv_right (by simp))).contDiffOn, fun x v _ => ha0 _ _⟩
  have hd : ∀ x, HasFDerivAt σ (fderiv ℝ σ x) x := fun x =>
    (hσ.differentiable (by simp) x).hasFDerivAt
  have hl : ∀ t r : ℝ, HasDerivAt (fun t : ℝ => (t, r)) ((1 : ℝ), (0 : ℝ)) t := fun t r =>
    (hasDerivAt_id t).prodMk (hasDerivAt_const t r)
  have h1 : ∀ t r : ℝ, fderiv ℝ σ (t, r) (1, 0) = r * (I * exp (t * I)) := fun t r => by
    refine ((hd (t, r)).comp_hasDerivAt t (hl t r)).unique (?_ : HasDerivAt _ _ _)
    have h := ((((hasDerivAt_id t).ofReal_comp).mul_const I).cexp).const_mul (r : ℂ)
    refine h.congr_deriv ?_
    simp [mul_comm]
  have h2 : ∀ t r : ℝ, fderiv ℝ σ (t, r) (0, 1) = exp (t * I) := fun t r => by
    refine ((hd (t, r)).comp_hasDerivAt r ((hasDerivAt_const r t).prodMk (hasDerivAt_id r))).unique
      (?_ : HasDerivAt _ _ _)
    refine (((hasDerivAt_id r).ofReal_comp).mul_const (exp (t * I))).congr_deriv ?_
    simp
  obtain ⟨g, hg, hg0⟩ := exists_isFrameAlong (j := ContinuousLinearMap.inr ℝ ℝ ℝ) hβ isOpen_univ
    (fun x _ s s' => by
      have h := formCurvature_smul_smul β x (ContinuousLinearMap.inr ℝ ℝ ℝ 1) s s'
      rwa [← map_smul, ← map_smul, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h)
    (σ := Prod.snd) (fun x s => by simp) contDiff_snd (fun _ _ _ _ => mem_univ _)
    (h := fun _ => 1) contDiffOn_const (fun _ _ => norm_one)
  have hgc : ContDiff ℝ ∞ g := contDiffOn_univ.1 hg.contDiffOn
  have hgd : ∀ x, HasFDerivAt g (fderiv ℝ g x) x := fun x =>
    (hgc.differentiable (by simp) _).hasFDerivAt
  have hgn : ∀ x, ‖g x‖ = 1 := fun x => hg.norm_eq_one x (mem_univ _)
  have hv : ∀ t, IsImaginaryPath fun r => β (t, r) (0, 1) := fun t =>
    hβ.isImaginaryPath (c := fun r => (t, r)) (by fun_prop) (0, 1)
  have hgt : ∀ t r, g (t, r) = transport (fun r => β (t, r) (0, 1)) r := fun t r => by
    have h := (hv t).eq_transport_mul (u := fun r => g (t, r)) (fun r => by
      have h3 : HasDerivAt (fun r : ℝ => (t, r)) ((0 : ℝ), (1 : ℝ)) r :=
        (hasDerivAt_const r t).prodMk (hasDerivAt_id r)
      have h4 := (hgd _).comp_hasDerivAt r h3
      rwa [show ((0 : ℝ), (1 : ℝ)) = ContinuousLinearMap.inr ℝ ℝ ℝ 1 by simp,
        hg.fderiv_eq _ _ (mem_univ _)] at h4) r
    rw [h, hg0 _ (mem_univ _) rfl, mul_one]
  refine ⟨fun t => g (t, 1), fun t => fderiv ℝ g (t, 1) (1, 0),
    ((hgc.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const,
    fun t => (hgd (t, 1)).comp_hasDerivAt t (hl t 1), fun t => hgn _, fun t => ?_, fun t => ?_⟩
  · -- the frame is periodic, as the rays are
    have h : ∀ t : ℝ, exp ((t + 2 * π : ℝ) * I) = exp (t * I) := fun t => by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp only [hgt, β, ContinuousLinearMap.comp_apply, h2, σ, h]
  · have h3 : gaugeForm g β (t, 0) (1, 0) = 0 := by
      have h4 : fderiv ℝ g (t, 0) (1, 0) = 0 := by
        refine ((hgd (t, 0)).comp_hasDerivAt t (hl t 0)).unique (?_ : HasDerivAt _ _ _)
        rw [show g ∘ (fun t : ℝ => (t, (0 : ℝ))) = fun _ => 1 from
          funext fun t => hg0 _ (mem_univ _) rfl]
        exact hasDerivAt_const _ _
      rw [gaugeForm_apply, h4, ContinuousLinearMap.comp_apply, h1]
      simp
    have h4 : ∀ r : ℝ, HasDerivAt (fun r : ℝ => gaugeForm g β (t, r) (1, 0))
        ((g (t, r))⁻¹ * formCurvature β (t, r) (0, 1) (1, 0) * g (t, r)) r := fun r => by
      have h := hg.hasDerivAt_gaugeForm hβ isOpen_univ (x := (t, 0)) (s := (1 : ℝ)) (τ := r)
        (mem_univ _) (1, 0)
      simpa using h
    have h5 : ∀ r : ℝ, ‖formCurvature β (t, r) (0, 1) (1, 0)‖ =
        |r| * ‖planeCurvature a (r * exp (t * I))‖ := fun r => by
      rw [formCurvature_comp (ha.differentiable (by simp) _) (hσ.contDiffAt.of_le
        (WithTop.coe_le_coe.2 le_top)) (.of_forall fun _ => rfl), h1, h2, formCurvature_eq_smul,
        norm_smul, Real.norm_eq_abs]
      congr 2
      simp
      linear_combination r * Real.cos_sq_add_sin_sq t
    have h6 : Continuous fun r : ℝ => r * ‖planeCurvature a (r * exp (t * I))‖ :=
      continuous_id.mul ((continuous_planeCurvature ha).comp (by fun_prop)).norm
    have h7 := norm_sub_le_integral_of_norm_deriv_le_of_le zero_le_one
      (fun r _ => (h4 r).continuousAt.continuousWithinAt)
      (fun r _ => (h4 r).differentiableAt.differentiableWithinAt) (.of_forall fun r hr => by
        rw [(h4 r).deriv, norm_mul, norm_mul, norm_inv, hgn, inv_one, one_mul, mul_one, h5,
          abs_of_pos hr.1]) (h6.intervalIntegrable 0 1)
    rw [h3, sub_zero] at h7
    refine le_trans (le_of_eq ?_) h7
    have h8 : g (t, 1) ≠ 0 := norm_ne_zero_iff.1 (by simp [hgn])
    rw [gaugeForm_apply, mul_assoc, ← mul_add, norm_mul, norm_inv, hgn, inv_one, one_mul,
      ContinuousLinearMap.comp_apply, h1]
    simp [σ]

/-- **The curvature of connections on two discs** which are glued along the circle by unit
quaternions `q t` with `q (t + 2 π) = -q t`. -/
theorem pi_le_integral_norm_planeCurvature {a b : ℂ → ℂ →L[ℝ] ℍ[ℝ]} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (ha0 : ∀ z v, (a z v).re = 0) (hb0 : ∀ z v, (b z v).re = 0)
    {q : ℝ → ℍ[ℝ]} (hq : ContDiff ℝ ∞ q) (hq1 : ∀ t, ‖q t‖ = 1) (hq2 : ∀ t, q (t + 2 * π) = -q t)
    (h : ∀ t : ℝ, q t * a (exp (t * I)) (I * exp (t * I)) =
      b (exp (t * I)) (I * exp (t * I)) * q t + deriv q t) :
    π ≤ (∫ z in closedBall 0 1, ‖planeCurvature a z‖) +
      ∫ z in closedBall 0 1, ‖planeCurvature b z‖ := by
  obtain ⟨g, g', hgc, hg, hg1, hg2, hga⟩ := exists_radial_frame ha ha0
  obtain ⟨k, k', hkc, hk, hk1, hk2, hkb⟩ := exists_radial_frame hb hb0
  have hI : ∀ {a : ℂ → ℂ →L[ℝ] ℍ[ℝ]}, ContDiff ℝ ∞ a →
      Continuous fun t : ℝ => ∫ r in (0 : ℝ)..1, r * ‖planeCurvature a (r * exp (t * I))‖ :=
    fun {a} ha => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by exact continuous_snd.mul ((continuous_planeCurvature ha).comp (by fun_prop)).norm) _ _
  have hq' : ∀ t, HasDerivAt q (deriv q t) t := fun t =>
    (hq.differentiable (by simp) t).hasDerivAt
  have hc : Continuous fun t =>
      (star (k' t) * q t + star (k t) * deriv q t) * g t + star (k t) * q t * g' t := by
    have h1 := hq.continuous
    have h2 := hq.continuous_deriv (by simp)
    have h3 : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
    have h4 : Continuous k := continuous_iff_continuousAt.2 fun t => (hk t).continuousAt
    fun_prop
  -- the path in the two frames
  have hp : ∀ t, HasDerivAt (fun t => star (k t) * q t * g t)
      ((star (k' t) * q t + star (k t) * deriv q t) * g t + star (k t) * q t * g' t) t := fun t =>
    (((conjugation.hasFDerivAt.comp_hasDerivAt t (hk t)).mul (hq' t)).mul (hg t))
  have hn : ∀ t, ‖(star (k' t) * q t + star (k t) * deriv q t) * g t + star (k t) * q t * g' t‖ ≤
      (∫ r in (0 : ℝ)..1, r * ‖planeCurvature a (r * exp (t * I))‖) +
        ∫ r in (0 : ℝ)..1, r * ‖planeCurvature b (r * exp (t * I))‖ := fun t => by
    have h1 : star (b (exp (t * I)) (I * exp (t * I))) = -b (exp (t * I)) (I * exp (t * I)) :=
      Quaternion.star_eq_neg.2 (hb0 _ _)
    have h2 : (star (k' t) * q t + star (k t) * deriv q t) * g t + star (k t) * q t * g' t =
        star (k t) * q t * (a (exp (t * I)) (I * exp (t * I)) * g t + g' t) +
          star (b (exp (t * I)) (I * exp (t * I)) * k t + k' t) * q t * g t := by
      rw [star_add, star_mul, h1, eq_sub_of_add_eq' (h t).symm]
      noncomm_ring
    rw [h2]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_mul, norm_star, hk1, hq1, one_mul, one_mul]
      exact hga t
    · rw [norm_mul, norm_mul, norm_star, hg1, hq1, mul_one, mul_one]
      exact hkb t
  have hpi : -π + 2 * π = π := by ring
  refine (pi_le_integral_norm_deriv (neg_le_self pi_pos.le) (fun t _ => hp t)
    hc.continuousOn (fun t _ => by
      rw [norm_mul, norm_mul, norm_star, hk1, hq1, hg1, one_mul, one_mul]) ?_).trans ?_
  · have h1 := hg2 (-π)
    have h2 := hk2 (-π)
    have h3 := hq2 (-π)
    rw [hpi] at h1 h2 h3
    rw [h1, h2, h3, mul_neg, neg_mul]
  · rw [setIntegral_closedBall_eq (continuous_planeCurvature ha).norm,
      setIntegral_closedBall_eq (continuous_planeCurvature hb).norm,
      ← intervalIntegral.integral_add ((hI ha).intervalIntegrable _ _)
        ((hI hb).intervalIntegrable _ _)]
    exact intervalIntegral.integral_mono (neg_le_self pi_pos.le) (hc.norm.intervalIntegrable _ _)
      (((hI ha).add (hI hb)).intervalIntegrable _ _) hn

end FurtherProofs.InstantonKnot
