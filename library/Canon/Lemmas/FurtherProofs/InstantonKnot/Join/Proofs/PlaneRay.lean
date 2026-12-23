/-
A map from the complement of a segment in the plane to the circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Cobordism.Polar
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Crossing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Fold
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Rays in the plane

The complement of the segment between the branch points has a map to the circle which winds once
around the segment and is constant off a neighbourhood of a ray.

## Main results

* `FurtherProofs.InstantonKnot.Join.exists_inverse`: the complement of the segment is the outside
  of the unit circle.
* `FurtherProofs.InstantonKnot.Join.exists_ray`: a map from it to the circle.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Real Module

noncomputable section

namespace FurtherProofs.InstantonKnot.Join

/-- The branched covering maps the outside of the unit circle onto the complement of the segment,
and has a smooth inverse there. -/
theorem exists_inverse : ∃ W : ℂ → ℂ, (∀ u, 1 < ‖u‖ → W (fold u) = u) ∧
    ∀ z ∉ slit, ContDiffAt ℝ ∞ W z ∧ 1 < ‖W z‖ ∧ fold (W z) = z := by
  have key (u : ℂ) (hu : 1 < ‖u‖) : ∃ q : ℂ, 0 < q.re ∧ fold u ≠ 0 ∧ 1 + (fold u ^ 2)⁻¹ = q ^ 2 ∧
      fold u * (1 + q) = u := by
    have h0 : u ≠ 0 := norm_pos_iff.1 (one_pos.trans hu)
    have h1 : 1 < ‖u ^ 2‖ := by rw [norm_pow]; exact one_lt_pow₀ hu two_ne_zero
    have h2 : u ^ 2 - 1 ≠ 0 := fun h => by rw [sub_eq_zero.1 h, norm_one] at h1; exact h1.false
    have h3 : fold u = (u ^ 2 - 1) / (2 * u) := by rw [fold]; field_simp
    refine ⟨(u ^ 2 + 1) / (u ^ 2 - 1), ?_, ?_, ?_, ?_⟩
    · rw [Complex.div_re, ← add_div]
      refine div_pos ?_ (Complex.normSq_pos.2 h2)
      have h4 := one_lt_pow₀ h1 two_ne_zero
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h4
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im]
      linarith
    · rw [h3]
      exact div_ne_zero h2 (mul_ne_zero two_ne_zero h0)
    · rw [h3]
      field_simp
      ring
    · rw [h3]
      field_simp
      ring
  refine ⟨fun z => z * (1 + (1 + (z ^ 2)⁻¹) ^ (2⁻¹ : ℂ)), fun u hu => ?_, fun z hz => ?_⟩
  · obtain ⟨q, h1, -, h2, h3⟩ := key u hu
    simp only [h2, Complex.sq_cpow_two_inv h1, h3]
  · obtain ⟨u, hu, rfl⟩ := exists_fold_eq z
    have hu' : 1 < ‖u‖ := hu.lt_of_ne fun h =>
      hz ((fold_mem_slit_iff (norm_pos_iff.1 (one_pos.trans_le hu))).2 h.symm)
    obtain ⟨q, h1, h0, h2, h3⟩ := key u hu'
    simp only [h2, Complex.sq_cpow_two_inv h1, h3]
    refine ⟨?_, hu', trivial⟩
    have h4 : 1 + (fold u ^ 2)⁻¹ ∈ Complex.slitPlane := by
      rw [h2, sq, Complex.mem_slitPlane_iff, or_iff_not_imp_right, not_not, Complex.mul_im,
        Complex.mul_re]
      intro h
      have h5 : q.im = 0 := by nlinarith
      rw [h5]
      nlinarith
    have h5 : AnalyticAt ℂ (fun z : ℂ => 1 + (z ^ 2)⁻¹) (fold u) :=
      analyticAt_const.add ((analyticAt_id.pow 2).inv (pow_ne_zero 2 h0))
    exact (analyticAt_id.mul (analyticAt_const.add
      (h5.cpow analyticAt_const h4))).contDiffAt.restrict_scalars ℝ

/-- A smooth step. -/
private def step (x : ℝ) : ℝ := smoothTransition (x + 2⁻¹)

private theorem step_of_le {x : ℝ} (h : x ≤ -2⁻¹) : step x = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

private theorem step_of_ge {x : ℝ} (h : 2⁻¹ ≤ x) : step x = 1 :=
  smoothTransition.one_of_one_le (by linarith)

private theorem step_zero : step 0 = 2⁻¹ := by
  have h := expNegInvGlue.pos_of_pos (inv_pos.2 (two_pos (α := ℝ)))
  rw [step, smoothTransition, zero_add, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num]
  field_simp
  norm_num

/-- A circle valued function of the coordinates of the plane which winds around the ray that leads
down from the origin. -/
private def wind (x y : ℝ) : ℂ :=
  if y < 0 then Complex.exp ((2 * π * step x : ℝ) * Complex.I) else 1

private theorem wind_eq_one {x y : ℝ} (h : 2⁻¹ ≤ |x| ∨ 0 ≤ y) : wind x y = 1 := by
  rw [wind, ite_eq_right_iff]
  intro hy
  rcases le_abs.1 (h.resolve_right hy.not_ge) with h | h
  · rw [step_of_ge h, mul_one, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I]
  · rw [step_of_le (by linarith), mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]

private theorem norm_wind (x y : ℝ) : ‖wind x y‖ = 1 := by
  rw [wind]
  split_ifs
  exacts [Complex.norm_exp_ofReal_mul_I _, norm_one]

private theorem contDiffAt_wind {x y : ℂ → ℝ} {z : ℂ} (hx : ContDiffAt ℝ ∞ x z)
    (hy : ContDiffAt ℝ ∞ y z) (h : y z = 0 → 2⁻¹ < |x z|) :
    ContDiffAt ℝ ∞ (fun z => wind (x z) (y z)) z := by
  rcases lt_or_ge (y z) 0 with h1 | h1
  · have h2 : ContDiffAt ℝ ∞ (fun z => 2 * π * step (x z)) z :=
      contDiffAt_const.mul (smoothTransition.contDiffAt.comp z (hx.add contDiffAt_const))
    refine (((Complex.ofRealCLM.contDiff.contDiffAt.comp z h2).mul
      (contDiffAt_const (c := Complex.I))).cexp).congr_of_eventuallyEq ?_
    filter_upwards [hy.continuousAt.eventually_lt continuousAt_const h1] with w hw
    exact if_pos hw
  · refine (contDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_
    rcases h1.eq_or_lt with h1 | h1
    · filter_upwards [continuousAt_const.eventually_lt hx.continuousAt.abs (h h1.symm)] with w hw
      exact wind_eq_one (.inl hw.le)
    · filter_upwards [continuousAt_const.eventually_lt hy.continuousAt h1] with w hw
      exact wind_eq_one (.inr hw.le)

/-- On the circle the winding function is the identity, up to a phase. -/
private theorem exists_phase : ∃ k : Circle → ℝ, ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ k ∧
    ∀ d : Circle, wind (d : ℂ).re (d : ℂ).im = d * Complex.exp (k d * Complex.I) := by
  let f (z : ℂ) : ℂ := Complex.I * (wind z.re z.im * conj z)
  have hd (d : Circle) : (d : ℂ).re * (d : ℂ).re + (d : ℂ).im * (d : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  have h1 (d : Circle) : f d ∈ Complex.slitPlane := by
    have h0 := hd d
    show Complex.I * (wind (d : ℂ).re (d : ℂ).im * conj (d : ℂ)) ∈ _
    rw [Complex.mem_slitPlane_iff, or_iff_not_imp_right, not_not]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.conj_re,
      Complex.conj_im]
    generalize (d : ℂ).re = x at *
    generalize (d : ℂ).im = y at *
    intro h
    rcases lt_or_ge y 0 with hy | hy
    · have h3 : x * sin (2 * π * step x) ≤ 0 := by
        have h4 : Monotone step := fun a b hab => smoothTransition.monotone (by linarith)
        rcases le_total x 0 with hx | hx
        · have h5 := (h4 hx).trans_eq step_zero
          refine mul_nonpos_of_nonpos_of_nonneg hx (sin_nonneg_of_nonneg_of_le_pi
            (mul_nonneg two_pi_pos.le (smoothTransition.nonneg _)) ?_)
          nlinarith [pi_pos]
        · have h5 := step_zero.symm.trans_le (h4 hx)
          rw [← sin_sub_two_pi]
          refine mul_nonpos_of_nonneg_of_nonpos hx (sin_nonpos_of_nonpos_of_neg_pi_le ?_ ?_)
          · have h6 : step x ≤ 1 := smoothTransition.le_one _
            nlinarith [pi_pos]
          · nlinarith [pi_pos]
      have h4 : x = 0 → cos (2 * π * step x) = -1 := by
        rintro rfl
        rw [step_zero, mul_right_comm, mul_inv_cancel₀ two_ne_zero, one_mul, cos_pi]
      have h5 := sin_sq_add_cos_sq (2 * π * step x)
      rw [wind, if_pos hy, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h ⊢
      generalize sin (2 * π * step x) = t at *
      generalize cos (2 * π * step x) = c at *
      by_contra! h6
      have h7 : c = -((t * x - c * y) * y) := by linear_combination x * h - c * h0
      have h8 : t = (t * x - c * y) * x := by linear_combination y * h - t * h0
      have h9 : t * x - c * y = 1 := by nlinarith
      rw [h9, one_mul] at h7 h8
      have h10 : x = 0 := by nlinarith
      linarith [h4 h10]
    · rw [wind_eq_one (.inr hy), Complex.one_re, Complex.one_im] at h ⊢
      nlinarith
  have h2 (d : Circle) : ContDiffAt ℝ ∞ f d := by
    refine contDiffAt_const.mul ((contDiffAt_wind Complex.reCLM.contDiff.contDiffAt
      Complex.imCLM.contDiff.contDiffAt fun h => ?_).mul Complex.conjCLE.contDiff.contDiffAt)
    have h3 := hd d
    rw [show (d : ℂ).im = 0 from h, mul_zero, add_zero, ← abs_mul_abs_self] at h3
    show 2⁻¹ < |(d : ℂ).re|
    nlinarith [abs_nonneg (d : ℂ).re]
  refine ⟨fun d => (Complex.log (f d)).im - π / 2, fun d => ?_, fun d => ?_⟩
  · have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
    have h3 : ContDiffAt ℝ ∞ (fun z => (Complex.log (f z)).im - π / 2) (d : ℂ) :=
      (Complex.imCLM.contDiff.contDiffAt.comp (d : ℂ) (((Complex.contDiffAt_log
        (h1 d)).restrict_scalars ℝ).comp (d : ℂ) (h2 d))).sub contDiffAt_const
    exact h3.contMDiffAt.comp d (contMDiff_coe_sphere (E := ℂ) d)
  · have h3 : ‖f d‖ = 1 := by
      rw [norm_mul, Complex.norm_I, norm_mul, norm_wind, Complex.norm_conj, Circle.norm_coe]
      norm_num
    have h4 := Complex.norm_mul_exp_arg_mul_I (f d)
    rw [h3, Complex.ofReal_one, one_mul] at h4
    have h5 : (d : ℂ) * conj (d : ℂ) = 1 := by
      rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
    have h6 : Complex.exp ((π / 2 : ℝ) * Complex.I) = Complex.I := by
      rw [← Complex.arg_I, ← one_mul (Complex.exp _), ← Complex.ofReal_one, ← Complex.norm_I]
      exact Complex.norm_mul_exp_arg_mul_I _
    show _ = (d : ℂ) * Complex.exp (((Complex.log (f d)).im - π / 2 : ℝ) * Complex.I)
    rw [Complex.log_im, Complex.ofReal_sub, sub_mul, Complex.exp_sub, h4, h6,
      mul_div_cancel_left₀ _ Complex.I_ne_zero]
    linear_combination (-wind (d : ℂ).re (d : ℂ).im) * h5

/-- A map from the complement of the segment to the circle, dual to a ray. -/
theorem exists_ray : ∃ (Θ : ℂ → ℂ) (h : ℝ → ℝ) (k : Circle → ℝ),
    ContDiffOn ℝ ∞ Θ slitᶜ ∧ (∀ z ∉ slit, ‖Θ z‖ = 1) ∧ (∀ z, far ≤ |z.re| ∨ far ≤ z.im → Θ z = 1) ∧
    (∀ z, z.im ≤ -far → Θ z = Complex.exp (h z.re * Complex.I)) ∧ ContDiff ℝ ∞ h ∧
    (∀ x ≤ -far, h x = 0) ∧ (∀ x ≥ far, h x = 2 * π) ∧ ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ k ∧
    ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < exp (6 * π) →
      Θ (fold w) = direction w * Complex.exp (k (direction w) * Complex.I) := by
  obtain ⟨W, hW, hW'⟩ := exists_inverse
  obtain ⟨k, hk, hk'⟩ := exists_phase
  let c (z : ℂ) : ℝ := smoothTransition (‖W z‖ - far)
  let F (z : ℂ) : ℝ := (1 - c z) * ((W z).re / ‖W z‖) + c z * z.re
  have hfar : 3 ≤ far := by
    have h := add_one_le_exp (6 * π)
    have h' := two_le_pi
    rw [far]
    linarith
  have h1 (z : ℂ) (hz : far ≤ |z.re| ∨ far ≤ |z.im|) : F z = z.re := by
    have h2 : z ∉ slit := fun h => by
      rw [h.1, abs_zero] at hz
      rcases hz with hz | hz <;> linarith [h.2]
    obtain ⟨-, h3, h4⟩ := hW' z h2
    have h5 : far ≤ ‖z‖ := hz.elim (·.trans (Complex.abs_re_le_norm z))
      (·.trans (Complex.abs_im_le_norm z))
    have h6 := norm_sub_le (W z) (W z)⁻¹
    have h7 : ‖z‖ = ‖W z - (W z)⁻¹‖ / 2 := by
      conv_lhs => rw [← h4]
      rw [fold, norm_div, Complex.norm_ofNat]
    have h8 := inv_lt_one_of_one_lt₀ h3
    rw [norm_inv] at h6
    have h9 : c z = 1 := smoothTransition.one_of_one_le (by linarith)
    simp only [F, h9, sub_self, zero_mul, zero_add, one_mul]
  refine ⟨fun z => wind (F z) z.im, fun x => 2 * π * step x, k, fun z hz =>
    ContDiffAt.contDiffWithinAt ?_, fun z _ => norm_wind _ _, fun z hz => ?_, fun z hz => ?_,
    ?_, fun x hx => ?_, fun x hx => ?_, hk, fun w hw hw' => ?_⟩
  · obtain ⟨h2, h3, h4⟩ := hW' z hz
    have h0 : 0 < ‖W z‖ := one_pos.trans h3
    have h5 : ContDiffAt ℝ ∞ (fun z => ‖W z‖) z := h2.norm ℝ (norm_pos_iff.1 h0)
    have h6 : ContDiffAt ℝ ∞ c z := smoothTransition.contDiffAt.comp z (h5.sub contDiffAt_const)
    have h7 : ContDiffAt ℝ ∞ (fun z => (W z).re) z := Complex.reCLM.contDiff.contDiffAt.comp z h2
    refine contDiffAt_wind (((contDiffAt_const.sub h6).mul (h7.div h5 h0.ne')).add
      (h6.mul Complex.reCLM.contDiff.contDiffAt)) Complex.imCLM.contDiff.contDiffAt fun h => ?_
    have h8 : |(W z).re| = ‖W z‖ := Complex.abs_re_eq_norm.2 (by
      have h9 := im_fold (W z)
      have h10 := inv_nonneg.2 (Complex.normSq_nonneg (W z))
      rw [h4, h, eq_comm, div_eq_zero_iff, or_iff_left two_ne_zero] at h9
      exact (mul_eq_zero.1 h9).resolve_right (by positivity))
    have h9 : F z = (W z).re / ‖W z‖ * (1 - c z + c z * ((‖W z‖ - ‖W z‖⁻¹) / 2)) := by
      have h10 := re_fold (W z)
      rw [h4, Complex.normSq_eq_norm_sq] at h10
      simp only [F, h10]
      field_simp
    have h10 : 1 ≤ 1 - c z + c z * ((‖W z‖ - ‖W z‖⁻¹) / 2) := by
      rcases le_or_gt ‖W z‖ far with h11 | h11
      · rw [show c z = 0 from smoothTransition.zero_of_nonpos (sub_nonpos.2 h11)]
        norm_num
      · have h12 := inv_lt_one_of_one_lt₀ h3
        have h13 : 0 ≤ c z := smoothTransition.nonneg _
        nlinarith
    show 2⁻¹ < |F z|
    rw [h9, abs_mul, abs_div, abs_norm, h8, div_self h0.ne', one_mul]
    linarith [le_abs_self (1 - c z + c z * ((‖W z‖ - ‖W z‖⁻¹) / 2))]
  · rcases hz with hz | hz
    · refine wind_eq_one (.inl ?_)
      rw [h1 z (.inl hz)]
      linarith
    · exact wind_eq_one (.inr (by linarith))
  · show wind (F z) z.im = _
    rw [h1 z (.inr (le_abs.2 (.inr (by linarith)))), wind, if_pos (by linarith)]
  · exact contDiff_const.mul (smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))
  · show 2 * π * step x = 0
    rw [step_of_le (by linarith), mul_zero]
  · show 2 * π * step x = 2 * π
    rw [step_of_ge (by linarith), mul_one]
  · have h2 : c (fold w) = 0 := smoothTransition.zero_of_nonpos (by
      rw [hW w hw, sub_nonpos]
      exact hw'.le)
    have h3 := norm_mul_direction w
    have h0 : 0 < ‖w‖ := one_pos.trans hw
    have h4 := congrArg Complex.re h3
    have h5 := congrArg Complex.im h3
    rw [Complex.re_ofReal_mul] at h4
    rw [Complex.im_ofReal_mul] at h5
    have h6 : F (fold w) = (direction w : ℂ).re := by
      simp only [F, h2, sub_zero, one_mul, zero_mul, add_zero, hW w hw]
      rw [div_eq_iff h0.ne', ← h4, mul_comm]
    have h7 : 0 < ‖w‖ * (1 + (Complex.normSq w)⁻¹) / 2 := by
      have := inv_nonneg.2 (Complex.normSq_nonneg w)
      positivity
    have h8 : (fold w).im = ‖w‖ * (1 + (Complex.normSq w)⁻¹) / 2 * (direction w : ℂ).im := by
      rw [im_fold, ← h5]
      ring
    have h9 : (fold w).im < 0 ↔ (direction w : ℂ).im < 0 :=
      ⟨fun h => (pos_iff_neg_of_mul_neg (h8 ▸ h)).1 h7,
        fun h => h8.trans_lt (mul_neg_of_pos_of_neg h7 h)⟩
    rw [← hk', ← h6]
    simp only [wind, h9]

end FurtherProofs.InstantonKnot.Join
