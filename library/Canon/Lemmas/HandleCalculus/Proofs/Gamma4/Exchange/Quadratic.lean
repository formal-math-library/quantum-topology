/-
A function of the plane with a non-degenerate critical zero becomes a multiple of the standard
saddle near it, without new critical points, unless the zero is isolated.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Model
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Quadratic normal form at a non-degenerate critical zero

Let `g` vanish with its differential at `x`, with non-degenerate second differential. Either `x`
is an isolated zero, or `g` can be blended near `x` to a multiple of the standard saddle read in
an affine chart, such that no function between the two has another critical point near `x`.

## Main results

* `HandleCalculus.Gamma4.exists_quadratic_bounds`
* `HandleCalculus.Gamma4.definite_or_saddle`
* `HandleCalculus.Gamma4.eventually_ne_zero_or_exists_saddle_blend`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

variable {g : ℂ → ℝ} {x : ℂ}

/-- Near a critical zero the quadratic part approximates the function and its differential. -/
theorem exists_quadratic_bounds (hg : ContDiff ℝ ∞ g) (h0 : g x = 0) (hd : fderiv ℝ g x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ w : ℂ, ‖w‖ ≤ δ →
      |g (x + w) - fderiv ℝ (fderiv ℝ g) x w w / 2| ≤ ε * ‖w‖ ^ 2 ∧
        ‖fderiv ℝ g (x + w) - fderiv ℝ (fderiv ℝ g) x w‖ ≤ ε * ‖w‖ := by
  set H := fderiv ℝ (fderiv ℝ g) x with hH
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hd2 : HasFDerivAt (fderiv ℝ g) H x :=
    ((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  have hsymm : ∀ v w, H v w = H w v :=
    second_derivative_symmetric (fun y => (hgd y).hasFDerivAt) hd2
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((hd2.isLittleO.comp_tendsto ((continuous_const.add continuous_id).tendsto' (0 : ℂ) x
      (add_zero x))).bound hε)
  have hb : ∀ w : ℂ, ‖w‖ < δ → ‖fderiv ℝ g (x + w) - H w‖ ≤ ε * ‖w‖ := fun w hw => by
    simpa [hd] using hball (y := w) (by simpa using hw)
  refine ⟨δ / 2, half_pos hδ, fun w hw => ⟨?_, hb w (hw.trans_lt (half_lt_self hδ))⟩⟩
  let f : ℂ → ℝ := fun u => g (x + u) - H u u / 2
  have hf : ∀ u, HasFDerivAt f (fderiv ℝ g (x + u) - H u) u := fun u => by
    have h1 : HasFDerivAt (fun u => g (x + u)) (fderiv ℝ g (x + u)) u := by
      have h := (hgd (x + u)).hasFDerivAt.comp u ((hasFDerivAt_id u).const_add x)
      rw [ContinuousLinearMap.comp_id] at h
      exact h
    refine (h1.sub ((H.hasFDerivAt.clm_apply (hasFDerivAt_id u)).mul_const (1 / 2 :
        ℝ))).congr_fderiv
      ?_ |>.congr_of_eventuallyEq (.of_forall fun y => ?_)
    · ext v
      simp [hsymm v u]
      ring
    · simp [f]
      ring
  have h := (convex_closedBall (0 : ℂ) ‖w‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun u _ => (hf u).hasFDerivWithinAt)
    (fun u hu => (hb u (by
      rw [mem_closedBall_zero_iff] at hu
      linarith)).trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hu) hε.le))
    (mem_closedBall_self (norm_nonneg w)) (mem_closedBall_zero_iff.2 le_rfl)
  simpa [f, h0, pow_two, mul_assoc] using h

/-- **Non-degenerate quadratic forms of the plane** are definite or standard saddles. -/
theorem definite_or_saddle (H : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (hsymm : ∀ v w, H v w = H w v)
    (hH : ∀ w, H w = 0 → w = 0) :
    (∀ w, w ≠ 0 → H w w ≠ 0) ∨ ∃ L : ℂ ≃L[ℝ] ℂ, ∀ w, H (L w) (L w) / 2 = saddleForm w := by
  set a := H 1 1 with ha
  set b := H 1 Complex.I with hb
  set d := H Complex.I Complex.I with hd
  have he : ∀ v w : ℂ, H v w =
      v.re * w.re * a + (v.re * w.im + v.im * w.re) * b + v.im * w.im * d := fun v w => by
    have e : ∀ z : ℂ, z = z.re • (1 : ℂ) + z.im • Complex.I := fun z => by
      simp [Complex.real_smul, Complex.re_add_im]
    conv_lhs => rw [e v, e w]
    simp only [map_add, map_smul, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [hsymm Complex.I 1, ← ha, ← hb, ← hd]
    ring
  have hD : b ^ 2 - a * d ≠ 0 := fun hD => by
    by_cases ha0 : a = 0
    · have hb0 : b = 0 := by simpa [ha0] using hD
      exact one_ne_zero (hH 1 (ContinuousLinearMap.ext fun w => by simp [he 1 w, ha0, hb0]))
    · refine ha0 (congrArg Complex.im (hH ⟨-b, a⟩ (ContinuousLinearMap.ext fun w => ?_)))
      simp only [he, FunLike.coe_zero, Pi.zero_apply]
      linear_combination (-w.im) * hD
  rcases hD.lt_or_gt with hneg | hpos
  · left
    intro w hw h0
    rw [he] at h0
    have h1 : (a * w.re + b * w.im) ^ 2 + (a * d - b ^ 2) * w.im ^ 2 = 0 := by
      linear_combination a * h0
    have hd0 : 0 < a * d - b ^ 2 := by linarith
    have him : w.im = 0 := by
      have h2 := ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (by positivity)).1 h1).2
      simpa [hd0.ne'] using h2
    have ha0 : a ≠ 0 := fun ha0 => by rw [ha0] at hd0; nlinarith [sq_nonneg b]
    rw [him] at h1
    exact hw (Complex.ext (by simpa [ha0] using h1) him)
  · right
    set s := Real.sqrt (b ^ 2 - a * d)
    have hs : 0 < s := Real.sqrt_pos.2 hpos
    have hs2 : s ^ 2 = b ^ 2 - a * d := Real.sq_sqrt hpos.le
    -- two independent forms with product half the quadratic form
    obtain ⟨p, q, hpq, hker⟩ : ∃ p q : ℂ →ₗ[ℝ] ℝ, (∀ v, p v * q v = H v v / 2) ∧
        ∀ v, p v = 0 → q v = 0 → v = 0 := by
      by_cases ha0 : a = 0
      · refine ⟨Complex.imLm, b • Complex.reLm + (d / 2) • Complex.imLm, fun v => ?_,
          fun v h1 h2 => ?_⟩
        · simp [he v v, ha0]
          ring
        · have hb0 : b ≠ 0 := by simpa [ha0] using hpos.ne'
          simp only [Complex.imLm_coe] at h1
          exact Complex.ext (by simpa [h1, hb0] using h2) h1
      · refine ⟨(1 / (2 * a)) • (a • Complex.reLm + (b + s) • Complex.imLm),
          a • Complex.reLm + (b - s) • Complex.imLm, fun v => ?_, fun v h1 h2 => ?_⟩
        · simp [he v v]
          field_simp
          linear_combination (-v.im ^ 2) * hs2
        · simp only [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, Complex.reLm_coe,
            Complex.imLm_coe] at h1 h2
          replace h1 := (mul_eq_zero.1 h1).resolve_left (by simp [ha0])
          have him : v.im = 0 :=
            (mul_eq_zero.1 (by linear_combination h1 - h2 : 2 * s * v.im = 0)).resolve_left
              (by positivity)
          exact Complex.ext (by simpa [him, ha0] using h2) him
    let M : ℂ →ₗ[ℝ] ℂ := ((1 / 2 : ℝ) • (q - p)).smulRight 1 +
      ((1 / 2 : ℝ) • (q + p)).smulRight Complex.I
    have hM : ∀ v, (M v).re = (q v - p v) / 2 ∧ (M v).im = (q v + p v) / 2 := fun v => by
      constructor <;> simp [M] <;> ring
    have hinj : Injective M := by
      refine (injective_iff_map_eq_zero M).2 fun v hv => ?_
      obtain ⟨h1, h2⟩ := hM v
      rw [hv] at h1 h2
      simp at h1 h2
      exact hker v (by linarith) (by linarith)
    let e := (LinearEquiv.ofInjectiveEndo M hinj).toContinuousLinearEquiv
    refine ⟨e.symm, fun w => ?_⟩
    obtain ⟨h1, h2⟩ := hM (e.symm w)
    rw [show M (e.symm w) = w from e.apply_symm_apply w] at h1 h2
    rw [← hpq, saddleForm, h1, h2]
    ring

/-- **Blend to a saddle.** At a non-degenerate critical zero which is not isolated among the
zeros the function is blended, inside any given disc, to a multiple of the standard saddle in a
chart, and no function between the two has a further critical point in the disc. -/
theorem eventually_ne_zero_or_exists_saddle_blend (hg : ContDiff ℝ ∞ g) (h0 : g x = 0)
    (hd : fderiv ℝ g x = 0) (hH : ∀ w, fderiv ℝ (fderiv ℝ g) x w = 0 → w = 0) :
    (∀ᶠ v in 𝓝[≠] x, g v ≠ 0) ∨
      ∀ R > 0, ∃ (g' : ℂ → ℝ) (ψ : ℂ ≃ₘ[ℝ] ℂ) (f δ : ℝ), 0 < f ∧ 0 < δ ∧ δ ≤ R ∧
        ContDiff ℝ ∞ g' ∧ (∀ v ∉ closedBall x (δ / 2), g' v = g v) ∧ ψ 0 = x ∧
        ψ '' closedBall 0 2 ⊆ ball x δ ∧ (∀ w, ‖w‖ ≤ 2 → g' (ψ w) = f * saddleForm w) ∧
        ∀ θ ∈ Icc (0 : ℝ) 1, ∀ v ∈ ball x δ,
          fderiv ℝ (fun y => g y + θ * (g' y - g y)) v = 0 → v = x := by
  set H := fderiv ℝ (fderiv ℝ g) x with hHdef
  have hsymm : ∀ v w, H v w = H w v := second_derivative_symmetric
    (fun y => (hg.differentiable (by simp) y).hasFDerivAt)
    ((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  rcases definite_or_saddle H hsymm hH with hdef | ⟨L, hL⟩
  · left
    obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.2 zero_le_one)
      (H.continuous.clm_apply continuous_id).abs.continuousOn
    have hc : 0 < |H u u| := abs_pos.2 (hdef u fun h => by simp [h] at hu)
    obtain ⟨δ, hδ, hq⟩ := exists_quadratic_bounds hg h0 hd (by positivity : 0 < |H u u| / 4)
    filter_upwards [nhdsWithin_le_nhds (closedBall_mem_nhds x hδ), self_mem_nhdsWithin] with v hv
        hne
      hgv
    set w := v - x
    have hw : w ≠ 0 := sub_ne_zero.2 hne
    have h1 := (hq w (by simpa [w, ← dist_eq_norm] using hv)).1
    rw [show x + w = v from add_sub_cancel x v, hgv, ← hHdef] at h1
    have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
    have h2 : |H u u| * ‖w‖ ^ 2 ≤ |H w w| := by
      have := hmin (show ‖w‖⁻¹ • w ∈ sphere (0 : ℂ) 1 by simp [hwn.ne'])
      simp only [mem_ofPred_eq, id_eq, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        abs_mul, abs_inv, abs_norm] at this
      calc |H u u| * ‖w‖ ^ 2 ≤ ‖w‖⁻¹ * (‖w‖⁻¹ * |H w w|) * ‖w‖ ^ 2 := by gcongr
        _ = |H w w| := by field_simp
    rw [zero_sub, abs_neg, abs_div, abs_two] at h1
    linarith [mul_pos hc (pow_pos hwn 2)]
  · right
    intro R hR
    obtain ⟨K, hK, hanti⟩ :=
      H.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot'.2 hH)
    set c : ℝ := (K : ℝ)⁻¹
    have hc : 0 < c := inv_pos.2 (by exact_mod_cast hK)
    have hlow : ∀ w, c * ‖w‖ ≤ ‖H w‖ := fun w => by
      have := hanti.le_mul_dist w 0
      simp only [map_zero, dist_zero_right, ContinuousLinearMap.coe_coe] at this
      rwa [inv_mul_le_iff₀ (by exact_mod_cast hK)]
    let bf : ContDiffBump (0 : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
    obtain ⟨C, hC⟩ := (bf.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
      ((bf.contDiff (n := 1)).continuous_fderiv one_ne_zero)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    set ε := c / (2 * (1 + C))
    have hεC : ε * (1 + C) < c := by
      simp only [ε]
      field_simp
      linarith
    obtain ⟨δ₀, hδ₀, hq⟩ := exists_quadratic_bounds hg h0 hd (by positivity : 0 < ε)
    set δ := min δ₀ R
    have hδ : 0 < δ := lt_min hδ₀ hR
    set χ : ℂ → ℝ := fun v => bf (δ⁻¹ • (v - x))
    have hχ : ContDiff ℝ ∞ χ := bf.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul _)
    set q : ℂ → ℝ := fun v => H (v - x) (v - x) / 2
    have hqs : ContDiff ℝ ∞ q := ((H.contDiff.comp (contDiff_id.sub contDiff_const)).clm_apply
      (contDiff_id.sub contDiff_const)).div_const _
    set g' : ℂ → ℝ := fun v => g v + χ v * (q v - g v) with hg'
    set μ := δ / (4 * (2 * ‖(L : ℂ →L[ℝ] ℂ)‖ + 1))
    have hμ : 0 < μ := by positivity
    let ψ : ℂ ≃ₘ[ℝ] ℂ :=
      { toEquiv :=
          { toFun := fun w => x + L (μ • w)
            invFun := fun v => μ⁻¹ • L.symm (v - x)
            left_inv := fun w => by simp [hμ.ne']
            right_inv := fun v => by simp [hμ.ne'] }
        contMDiff_toFun :=
          (contDiff_const.add (L.contDiff.comp (contDiff_id.const_smul μ))).contMDiff
        contMDiff_invFun := ((L.symm.contDiff.comp
          (contDiff_id.sub contDiff_const)).const_smul μ⁻¹).contMDiff }
    have hψn : ∀ w : ℂ, ‖w‖ ≤ 2 → ‖L (μ • w)‖ ≤ δ / 4 := fun w hw => by
      refine ((L : ℂ →L[ℝ] ℂ).le_opNorm _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hμ.le]
      calc ‖(L : ℂ →L[ℝ] ℂ)‖ * (μ * ‖w‖) ≤ ‖(L : ℂ →L[ℝ] ℂ)‖ * (μ * 2) := by gcongr
        _ ≤ μ * (2 * ‖(L : ℂ →L[ℝ] ℂ)‖ + 1) := by nlinarith
        _ = δ / 4 := by simp only [μ]; field_simp
    have hfar : ∀ v ∉ closedBall x (δ / 2), χ v = 0 := fun v hv => bf.zero_of_le_dist (by
      rw [mem_closedBall, dist_eq_norm, not_le] at hv
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.2 hδ).le, le_inv_mul_iff₀ hδ]
      exact le_of_lt (by simpa [bf, mul_comm, div_eq_mul_inv] using hv))
    refine ⟨g', ψ, μ ^ 2, δ, by positivity, hδ, min_le_right _ _, hg.add (hχ.mul (hqs.sub hg)),
      fun v hv => by simp [g', hfar v hv], by show x + L (μ • 0) = x; simp, ?_, fun w hw => ?_,
      fun θ hθ v hv hz => ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      show x + L (μ • w) ∈ ball x δ
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      linarith [hψn w (mem_closedBall_zero_iff.1 hw)]
    · have h1 : χ (x + L (μ • w)) = 1 := bf.one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (inv_pos.2 hδ).le, inv_mul_le_iff₀ hδ]
        exact (hψn w hw).trans (le_of_eq (by simp [bf, div_eq_mul_inv])))
      show g (x + L (μ • w)) + χ (x + L (μ • w)) * (q (x + L (μ • w)) - g (x + L (μ • w))) = _
      rw [h1, one_mul, add_sub_cancel]
      simp only [q, add_sub_cancel_left, hL, saddleForm, Complex.smul_re, Complex.smul_im,
        smul_eq_mul]
      ring
    · rw [mem_ball, dist_eq_norm] at hv
      by_contra hne
      set w := v - x
      have hwn : 0 < ‖w‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      obtain ⟨hv1, hv2⟩ := hq w (hv.le.trans (min_le_left _ _))
      rw [show x + w = v from add_sub_cancel x v, ← hHdef] at hv1 hv2
      have hdq : HasFDerivAt q (H w) v := by
        have h := ((H.hasFDerivAt.comp v ((hasFDerivAt_id v).sub_const x)).clm_apply
          ((hasFDerivAt_id v).sub_const x)).mul_const (1 / 2 : ℝ)
        refine h.congr_fderiv ?_ |>.congr_of_eventuallyEq (.of_forall fun y => ?_)
        · ext u
          simp [hsymm u v, hsymm u x, w]
          ring
        · simp [q]
          ring
      have hdg := (hg.differentiable (by simp) v).hasFDerivAt
      have hdχ := (hχ.differentiable (by simp) v).hasFDerivAt
      have hsum := hdg.add (((hdg.add (hdχ.mul (hdq.sub hdg))).sub hdg).const_mul θ)
      rw [show fderiv ℝ (fun y => g y + θ * (g' y - g y)) v = _ from hsum.fderiv] at hz
      have hχn : ‖fderiv ℝ χ v‖ ≤ C / δ := by
        have h := ((bf.contDiff (n := 1)).differentiable one_ne_zero (δ⁻¹ • w)).hasFDerivAt.comp v
          (((hasFDerivAt_id v).sub_const x).const_smul δ⁻¹)
        rw [show fderiv ℝ χ v = _ from h.fderiv, ContinuousLinearMap.comp_smul,
          ContinuousLinearMap.comp_id, norm_smul, Real.norm_of_nonneg (inv_pos.2 hδ).le,
          inv_mul_eq_div]
        exact div_le_div_of_nonneg_right (hC _) hδ.le
      set A := fderiv ℝ g v
      set k := θ * χ v
      have hk : |1 - k| ≤ 1 := by
        have h1 := bf.nonneg (x := δ⁻¹ • w)
        have h2 := bf.le_one (x := δ⁻¹ • w)
        rw [abs_le]
        constructor <;> nlinarith [hθ.1, hθ.2]
      have key : H w = (k - 1) • (A - H w) - (θ * (q v - g v)) • fderiv ℝ χ v := by
        ext u
        have := DFunLike.congr_fun hz u
        simp [k, q, w] at this ⊢
        linear_combination this
      have hqv : |q v - g v| ≤ ε * ‖w‖ ^ 2 := by rw [abs_sub_comm]; exact hv1
      have : ‖H w‖ ≤ ε * (1 + C) * ‖w‖ := by
        rw [key]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm k, abs_mul,
          abs_of_nonneg hθ.1]
        calc |1 - k| * ‖A - H w‖ + θ * |q v - g v| * ‖fderiv ℝ χ v‖
            ≤ 1 * (ε * ‖w‖) + 1 * (ε * ‖w‖ ^ 2) * (C / δ) := by
              gcongr
              exact hθ.2
          _ ≤ ε * (1 + C) * ‖w‖ := by
              have : ‖w‖ / δ ≤ 1 := (div_le_one hδ).2 hv.le
              have h3 : ε * ‖w‖ ^ 2 * (C / δ) = ε * C * ‖w‖ * (‖w‖ / δ) := by ring
              have h4 : ε * C * ‖w‖ * (‖w‖ / δ) ≤ ε * C * ‖w‖ * 1 := by gcongr
              linarith
      exact absurd ((hlow w).trans this) (not_le.2 (by gcongr))

end HandleCalculus.Gamma4

end
