/-
Maps of a punctured disc that tend exponentially to a cylinder over a closed curve.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Composition
import Canon.Lemmas.EmbeddedContact.WeightedCurve.PolarPoint
import Canon.Lemmas.FloerApplications.Taubes.Regularity.SingularGerms
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Cylinders as singularities

In logarithmic coordinates a punctured disc is a half-cylinder.  The cylinder over a closed curve is
a singularity with a pole of the derivative, and the maps that tend to it exponentially, with their
derivatives, have a singularity of its type.

## Main definitions

* `FarFloer.Taubes.cylinderGerm T β`: the cylinder over the closed curve `β`, on the punctured
  plane.

## Main results

* `FarFloer.Taubes.hasGermType_cylinderGerm`: maps that tend to a cylinder.
-/

open Complex EmbeddedContact EmbeddedContact.Ends Filter Function Set
open scoped ContDiff Real Topology

noncomputable section

namespace FarFloer.Taubes

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} {β : ℝ → F}

/-- The cylinder over the curve `β` of period one: the point with the norm `exp (-2 π s)` and the
argument `-2 π t` goes to `(T s, β t)`. -/
def cylinderGerm (T : ℝ) (β : ℝ → F) (ζ : ℂ) : ℝ × F :=
  (T * (-Real.log ‖ζ‖ / (2 * π)), β (-ζ.arg / (2 * π)))

/-- Every point but zero has logarithmic coordinates. -/
theorem discPoint_log {ζ : ℂ} (hζ : ζ ≠ 0) :
    discPoint (-Real.log ‖ζ‖ / (2 * π), -ζ.arg / (2 * π)) = ζ := by
  have h1 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2 : -(2 * π * (((-Real.log ‖ζ‖ / (2 * π) : ℝ) : ℂ) + ((-ζ.arg / (2 * π) : ℝ) : ℂ) * I)) =
      log ζ := by
    push_cast [log]
    field_simp
    ring
  rw [discPoint, h2, exp_log hζ]

/-- A property holds near zero if it holds far out in logarithmic coordinates. -/
theorem nhdsNE_zero_le_map_discPoint :
    𝓝[≠] (0 : ℂ) ≤ map discPoint (comap Prod.fst atTop) := by
  intro s hs
  obtain ⟨s₀, h⟩ := (eventually_comap_fst (P := fun z => discPoint z ∈ s)).1 hs
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0 : ℂ) (Real.exp_pos (-(2 * π * s₀))))] with ζ h1 h2
  rw [← discPoint_log h1]
  refine h _ ?_
  rw [lt_div_iff₀ Real.two_pi_pos]
  have h3 := (Real.log_lt_iff_lt_exp (norm_pos_iff.2 h1)).2 (mem_ball_zero_iff.1 h2)
  linarith

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- The cylinder in logarithmic coordinates. -/
theorem cylinderGerm_discPoint (hβ : Periodic β 1) (z : ℝ × ℝ) :
    cylinderGerm T β (discPoint z) = (T * z.1, β z.2) := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = discPoint z := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1
    ((discPoint_log (hζ ▸ exp_ne_zero _ : ζ ≠ 0)).trans hζ)
  rw [← hζ]
  have h1 : ((-Real.log ‖ζ‖ / (2 * π) : ℝ) : ℂ) + ((-ζ.arg / (2 * π) : ℝ) : ℂ) * I =
      z.1 + (z.2 - n : ℝ) * I := by
    refine mul_left_cancel₀ (show (2 * π : ℂ) ≠ 0 from by exact_mod_cast Real.two_pi_pos.ne') ?_
    push_cast at hn ⊢
    linear_combination -hn
  have h2 := congrArg re h1
  have h3 := congrArg im h1
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add] at h2 h3
  rw [cylinderGerm, h2, h3]
  simpa using hβ.sub_zsmul_eq (x := z.2) n

/-- The cylinder is smooth. -/
theorem contDiffOn_cylinderGerm (hβ : Periodic β 1) (hβ' : ContDiff ℝ ∞ β) :
    ContDiffOn ℝ ∞ (cylinderGerm T β) {0}ᶜ := by
  intro ζ₀ hζ₀
  let L (ζ : ℂ) : ℂ := -(log (ζ / ζ₀) + log ζ₀) / (2 * π)
  have h0 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 (ζ : ℂ) (hζ : ζ ≠ 0) : discPoint ((L ζ).re, (L ζ).im) = ζ := by
    rw [discPoint, re_add_im, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero h0), neg_neg, exp_add,
      exp_log (div_ne_zero hζ hζ₀), exp_log hζ₀, div_mul_cancel₀ _ hζ₀]
  have h2 : ContDiffAt ℝ ∞ L ζ₀ := by
    have h3 : ζ₀ / ζ₀ ∈ slitPlane := by simp [div_self hζ₀]
    have h4 : ContDiffAt ℂ ∞ (fun ζ => log (ζ / ζ₀)) ζ₀ :=
      ContDiffAt.comp (g := log) ζ₀ (contDiffAt_log h3) (contDiffAt_id.div_const ζ₀)
    exact ((h4.add contDiffAt_const).neg.div_const _).restrict_scalars ℝ
  refine ContDiffAt.contDiffWithinAt ?_
  have h4 : ContDiffAt ℝ ∞ (fun ζ => (T * (L ζ).re, β (L ζ).im)) ζ₀ :=
    (contDiffAt_const.mul (reCLM.contDiff.contDiffAt.comp ζ₀ h2)).prodMk
      (hβ'.contDiffAt.comp ζ₀ (imCLM.contDiff.contDiffAt.comp ζ₀ h2))
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hζ₀] with ζ hζ
  exact (congrArg (cylinderGerm T β) (h1 ζ hζ)).symm.trans (cylinderGerm_discPoint hβ _)

/-- The derivative of a map in logarithmic coordinates. -/
theorem comp_mul_discPoint {f : ℂ → F} {z : ℝ × ℝ} (hf : DifferentiableAt ℝ f (discPoint z)) :
    (fderiv ℝ f (discPoint z)).comp (ContinuousLinearMap.mul ℝ ℂ (discPoint z)) =
      (-(2 * π)⁻¹ : ℝ) • (fderiv ℝ (fun z => f (discPoint z)) z).comp
        (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) := by
  have h1 := (hf.hasFDerivAt.comp z (hasFDerivAt_discPoint z)).fderiv
  have h2 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine ContinuousLinearMap.ext fun b => ?_
  have h3 := congrArg (fun A : ℝ × ℝ →L[ℝ] F => A (equivRealProdCLM b)) h1
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearEquiv.coe_coe] at h3 ⊢
  rw [show (fun z => f (discPoint z)) = f ∘ discPoint from rfl, h3, ← map_smul,
    equivRealProdCLM.symm_apply_apply]
  congr 1
  simp
  field_simp

/-- Points far out in logarithmic coordinates are near zero. -/
theorem tendsto_discPoint : Tendsto discPoint (comap Prod.fst atTop) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_zero_iff_norm_tendsto_zero.2 ?_,
    .of_forall fun z => exp_ne_zero _⟩
  simp only [norm_discPoint]
  exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop Real.two_pi_pos)).comp tendsto_comap

/-- The derivative of the cylinder is bounded below. -/
theorem exists_norm_le_fderiv_cylinder (hT : T ≠ 0) (hβ : Periodic β 1) (hβ' : ContDiff ℝ ∞ β)
    (hβ0 : ∀ t, deriv β t ≠ 0) :
    ∃ C > 0, ∀ (z : ℝ × ℝ) (b : ℂ), ‖b‖ ≤ C * ‖fderiv ℝ (fun z : ℝ × ℝ => (T * z.1, β z.2)) z
      (equivRealProdCLM b)‖ := by
  have h1 : Periodic (deriv β) 1 := fun t => by
    rw [← deriv_comp_add_const, funext hβ]
  obtain ⟨t₀, -, h2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn (by simp)
    (hβ'.continuous_deriv (by simp)).norm.continuousOn
  have h3 (t : ℝ) : ‖deriv β t₀‖ ≤ ‖deriv β t‖ := by
    obtain ⟨s, hs, h4⟩ := h1.exists_mem_Ico₀ one_pos t
    exact h4 ▸ h2 (Ico_subset_Icc_self hs)
  have h4 : 0 < ‖deriv β t₀‖ := norm_pos_iff.2 (hβ0 t₀)
  refine ⟨|T|⁻¹ + ‖deriv β t₀‖⁻¹, by positivity, fun z b => ?_⟩
  have h5 : HasFDerivAt (fun z : ℝ × ℝ => (T * z.1, β z.2)) _ z :=
    (hasFDerivAt_fst.const_mul T).prodMk
      ((hβ'.differentiable (by simp) z.2).hasDerivAt.hasFDerivAt.comp z hasFDerivAt_snd)
  have h6 : fderiv ℝ (fun z : ℝ × ℝ => (T * z.1, β z.2)) z (equivRealProdCLM b) =
      (T * b.re, b.im • deriv β z.2) := by
    rw [h5.fderiv]
    simp
  have h7 := norm_fst_le (T * b.re, b.im • deriv β z.2)
  have h8 := norm_snd_le (T * b.re, b.im • deriv β z.2)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs] at h7
  rw [norm_smul, Real.norm_eq_abs] at h8
  rw [h6, add_mul]
  refine (norm_le_abs_re_add_abs_im b).trans (add_le_add ?_ ?_)
  · exact (le_inv_mul_iff₀ (by positivity)).2 h7
  · refine (le_inv_mul_iff₀ h4).2 (le_trans ?_ h8)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (h3 _) (abs_nonneg _)

/-- **Maps that tend to a cylinder** have a singularity of its type. -/
theorem hasGermType_cylinderGerm (hT : T ≠ 0) (hβ : Periodic β 1) (hβ' : ContDiff ℝ ∞ β)
    (hβ0 : ∀ t, deriv β t ≠ 0) {g : ℂ → ℝ × F} (hg : ∀ᶠ ζ in 𝓝[≠] 0, DifferentiableAt ℝ g ζ)
    {δ r : ℝ} (hr : 0 < r) (hδ : 2 * π * r < δ)
    (h : HasDecay δ fun z => g (discPoint z) - cylinderGerm T β (discPoint z)) :
    HasGermType (cylinderGerm T β) (-1) r g := by
  set R : ℝ × ℝ → ℝ × F := fun z => g (discPoint z) - cylinderGerm T β (discPoint z)
  have hδ0 : 0 < δ := (by positivity : 0 < 2 * π * r).trans hδ
  have hμ (ζ : ℂ) (hζ : ζ ≠ 0) : DifferentiableAt ℝ (cylinderGerm T β) ζ :=
    ((contDiffOn_cylinderGerm hβ hβ').contDiffAt (isOpen_ne.mem_nhds hζ)).differentiableAt (by simp)
  have hg' := tendsto_discPoint.eventually hg
  let L : (ℝ × ℝ →L[ℝ] ℝ × F) →L[ℝ] ℂ →L[ℝ] ℝ × F := (-(2 * π)⁻¹ : ℝ) •
    (ContinuousLinearMap.compL ℝ ℂ (ℝ × ℝ) (ℝ × F)).flip equivRealProdCLM
  have hL (A : ℝ × ℝ →L[ℝ] ℝ × F) :
      L A = (-(2 * π)⁻¹ : ℝ) • A.comp (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) := rfl
  refine ⟨⟨0, (tendsto_map'_iff.2 ?_).mono_left nhdsNE_zero_le_map_discPoint⟩, ?_⟩
  · have h1 := (hasDecay_exp (2 * π * r)).bilin (h.prodMk (h.fderiv.clm L)) (.lsmul ℝ ℝ)
    refine (h1.tendsto (by linarith)).congr' ?_
    filter_upwards [hg'] with z hz
    have h2 : ‖discPoint z‖ ^ (-r) = Real.exp (2 * π * r * z.1) := by
      rw [norm_discPoint, ← Real.exp_mul]
      congr 1
      ring
    have h3 := comp_mul_discPoint (hz.sub (hμ _ (exp_ne_zero _)))
    rw [comp_apply, germJet, h2, neg_neg, zpow_one]
    exact congrArg (fun A => Real.exp (2 * π * r * z.1) • (R z, A)) h3.symm
  · obtain ⟨C, hC, hCb⟩ := exists_norm_le_fderiv_cylinder hT hβ hβ' hβ0
    have h1 : Tendsto (fun z => L (fderiv ℝ (fun z => g (discPoint z)) z) -
        L (fderiv ℝ (fun z : ℝ × ℝ => (T * z.1, β z.2)) z)) (comap Prod.fst atTop) (𝓝 0) := by
      refine ((h.fderiv.clm L).tendsto hδ0).congr' ?_
      filter_upwards [hg'] with z hz
      have h2 := hz.comp z (hasFDerivAt_discPoint z).differentiableAt
      have h3 := (hμ _ (exp_ne_zero _)).comp z (hasFDerivAt_discPoint z).differentiableAt
      have h4 : cylinderGerm T β ∘ discPoint = fun z => (T * z.1, β z.2) :=
        funext (cylinderGerm_discPoint hβ)
      rw [← map_sub, ← h4]
      exact congrArg L (fderiv_sub h2 h3)
    have h2 := eventually_norm_le_of_tendsto_sub (C := 2 * π * C) (by positivity)
      (fun z b => by
        rw [hL, smul_apply, norm_smul, norm_neg, norm_inv, Real.norm_of_nonneg Real.two_pi_pos.le]
        refine (hCb z b).trans_eq ?_
        rw [ContinuousLinearMap.comp_apply]
        field_simp
        rfl) h1
    refine ⟨2 * π * r / |T|, by positivity, max (2 * (2 * π * C)) (Real.exp (2 * π * r / |T|)),
      nhdsNE_zero_le_map_discPoint (Filter.eventually_map.2 ?_)⟩
    filter_upwards [h2, hg', eventually_lt_fst 0, (h.tendsto hδ0).norm.eventually_le_const
      (show ‖(0 : ℝ × F)‖ < 1 by simp)] with z h3 h4 h5 h6
    refine ⟨?_, fun b => ?_⟩
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
      rw [norm_discPoint, ← Real.exp_mul, ← Real.exp_add, Real.exp_le_exp]
      have h7 : |(g (discPoint z)).1| ≤ 1 + |T| * z.1 := by
        have h8 : |(g (discPoint z)).1 - T * z.1| ≤ 1 := by
          have h9 := (norm_fst_le (R z)).trans h6
          rwa [show (R z).1 = (g (discPoint z)).1 - T * z.1 by
            simp only [R, cylinderGerm_discPoint hβ, Prod.fst_sub]] at h9
        have h9 := abs_sub_abs_le_abs_sub (g (discPoint z)).1 (T * z.1)
        rw [abs_mul, abs_of_pos h5] at h9
        linarith
      have h8 : 2 * π * r / |T| * |(g (discPoint z)).1| ≤ 2 * π * r / |T| + 2 * π * r * z.1 := by
        refine (mul_le_mul_of_nonneg_left h7 (by positivity)).trans_eq ?_
        field_simp
      linarith
    · have h7 := h3 (discPoint z ^ (-1 : ℤ) * b)
      rw [hL, ← comp_mul_discPoint h4] at h7
      refine (h7.trans_eq ?_).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      simp [exp_ne_zero, discPoint]

end FarFloer.Taubes
