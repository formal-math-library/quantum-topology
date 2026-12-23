/-
A diffeomorphism of the plane that carries a small circle onto a meridian of the torus.
-/
import Canon.Lemmas.Lasagna.Twist.Handle.Torus
import Canon.Lemmas.Manifold.RadialFunction
import Canon.Lemmas.Manifold.RadialGraph
import Mathlib.Analysis.Complex.Basic

/-!
# The shape of a meridian

The meridian of the torus with a flat spot, shrunk by the factor four, is star-shaped about zero.
So a radial diffeomorphism of the plane, the identity outside the disc of radius `1/2`, carries
the circle of radius `1/20` onto it.

## Main results

* `Lasagna.StandardHandle.exists_meridianShape`: the diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter FoamCat.FlatSpotTorus

noncomputable section

namespace Lasagna.StandardHandle

/-- **The diffeomorphism onto the meridian.** -/
theorem exists_meridianShape : ∃ Θ Θ' : ℂ → ℂ, ContDiff ℝ ∞ Θ ∧ ContDiff ℝ ∞ Θ' ∧
    (∀ w, Θ' (Θ w) = w) ∧ (∀ w, Θ (Θ' w) = w) ∧ (∀ w, ∃ c : ℝ, 0 < c ∧ Θ w = c • w) ∧
    (∀ w, ‖w‖ < 1 / 2 → ‖Θ w‖ < 1 / 2) ∧
    ∀ w, bump ((4 * (Θ w).re) ^ 2) + (4 * (Θ w).im) ^ 2 = 1 ↔ ‖w‖ = 1 / 20 := by
  let F : ℂ → ℝ := fun w => bump ((4 * w.re) ^ 2) + (4 * w.im) ^ 2 - 1
  have hF : ContDiff ℝ ∞ F :=
    ((contDiff_bump.comp ((contDiff_const.mul Complex.reCLM.contDiff).pow 2)).add
      ((contDiff_const.mul Complex.imCLM.contDiff).pow 2)).sub contDiff_const
  set T : Set ℂ := {w | F w = 0} with hT
  have hnorm : ∀ w ∈ T, 1 / 4 ≤ ‖w‖ ∧ ‖w‖ < 19 / 40 := fun w hw => by
    have h : bump ((4 * w.re) ^ 2) + (4 * w.im) ^ 2 = 1 := sub_eq_zero.1 hw
    have hb := bump_nonneg ((4 * w.re) ^ 2)
    have hn : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    constructor
    · by_contra hlt
      have h16 : 16 * (w.re ^ 2 + w.im ^ 2) < 1 := by nlinarith [norm_nonneg w]
      rw [bump_of_le (by nlinarith [sq_nonneg w.im])] at h
      nlinarith [sq_nonneg w.re]
    · obtain ⟨h1, h2⟩ := bump_add_sq_eq_one_iff.1 h
      have h3 : |4 * w.re| ≤ 8 / 5 := by
        rcases h2 with h2 | ⟨-, h2⟩ <;> linarith [halfWidth_le h1]
      nlinarith [norm_nonneg w, sq_abs (4 * w.re), sq_abs (4 * w.im), abs_nonneg (4 * w.re),
        abs_nonneg (4 * w.im)]
  have hTc : IsCompact T := Metric.isCompact_of_isClosed_isBounded
    (isClosed_eq hF.continuous continuous_const)
    (isBounded_iff_forall_norm_le.2 ⟨1, fun w hw => by linarith [(hnorm w hw).2]⟩)
  have h0 : (0 : ℂ) ∉ T := fun h => by
    have := (hnorm 0 h).1
    norm_num at this
  have hlt : ∀ {w : ℂ}, w ∈ T → ∀ a : ℝ, 0 ≤ a → a < 1 → a • w ∉ T := fun {w} hw a ha ha1 h => by
    have := ray_lt (sub_eq_zero.1 hw) ha ha1
    have e : bump ((4 * (a • w).re) ^ 2) + (4 * (a • w).im) ^ 2 = 1 := sub_eq_zero.1 h
    rw [Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul, mul_left_comm,
      mul_left_comm 4 a] at e
    linarith
  have huniq : ∀ y : ℂ, y ≠ 0 → ∃! s : ℝ, 0 < s ∧ s • y ∈ T := fun y hy => by
    have hn := norm_pos_iff.2 hy
    set S : ℝ := 1 / ‖y‖ with hS
    have hSy : ‖S • y‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hS, one_div, inv_mul_cancel₀ hn.ne']
    have hS0 : F ((0 : ℝ) • y) ≤ 0 := by simp [F, bump_of_le]
    have hS1 : 0 ≤ F (S • y) := by
      set z := S • y
      have hz : z.re ^ 2 + z.im ^ 2 = 1 := by
        have := Complex.sq_norm z
        rw [hSy, Complex.normSq_apply] at this
        linarith
      show 0 ≤ bump ((4 * z.re) ^ 2) + (4 * z.im) ^ 2 - 1
      rcases le_or_gt (1 / 16) (z.im ^ 2) with h | h
      · linarith [bump_nonneg ((4 * z.re) ^ 2),
          show 1 ≤ (4 * z.im) ^ 2 by linarith [show (4 * z.im) ^ 2 = 16 * z.im ^ 2 by ring]]
      · linarith [one_lt_bump (show 4 ≤ (4 * z.re) ^ 2 by nlinarith), sq_nonneg (4 * z.im)]
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ S by positivity)
      (hF.continuous.comp (continuous_id.smul continuous_const)).continuousOn ⟨hS0, hS1⟩
    have hsT : s • y ∈ T := hs0
    have hspos : 0 < s := hs.1.lt_of_ne fun e => h0 (by simpa [← e] using hsT)
    refine ⟨s, ⟨hspos, hsT⟩, fun t ⟨ht, htT⟩ => ?_⟩
    rcases lt_trichotomy t s with h | h | h
    · refine absurd htT ?_
      rw [show t = (t / s) * s by field_simp, mul_smul]
      exact hlt hsT _ (div_pos ht hspos).le ((div_lt_one hspos).2 h)
    · exact h
    · refine absurd hsT ?_
      rw [show s = (s / t) * t by field_simp, mul_smul]
      exact hlt htT _ (div_pos hspos ht).le ((div_lt_one ht).2 h)
  have hloc : ∀ x ∈ T, ∃ Φ : ℂ → ℝ, ContDiffAt ℝ ∞ Φ x ∧ (∀ᶠ z in 𝓝 x, z ∈ T → Φ z = 0) ∧
      fderiv ℝ Φ x x ≠ 0 := fun x hx => by
    refine ⟨F, hF.contDiffAt, Eventually.of_forall fun z hz => hz, ?_⟩
    have hd := (hF.differentiable (by simp) x).hasFDerivAt
    have hl : HasDerivAt (fun s : ℝ => s • x) x 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    have h1 : HasDerivAt (fun s : ℝ => F (s • x)) (fderiv ℝ F x x) 1 :=
      HasFDerivAt.comp_hasDerivAt_of_eq 1 hd hl (one_smul ℝ x).symm
    obtain ⟨d, hd0, hd1, hdb⟩ : ∃ d : ℝ, 0 ≤ d ∧ (x.im = 0 → 0 < d * (4 * x.re) ^ 2) ∧
        HasDerivAt bump d ((4 * x.re) ^ 2) := by
      refine ⟨deriv bump ((4 * x.re) ^ 2), monotone_bump.deriv_nonneg, fun hi => ?_,
        (contDiff_bump.differentiable (by simp) _).hasDerivAt⟩
      have h : bump ((4 * x.re) ^ 2) + (4 * x.im) ^ 2 = 1 := sub_eq_zero.1 hx
      simp [hi] at h
      have hgt : 1 < (4 * x.re) ^ 2 := by
        by_contra hle
        rw [bump_of_le (not_lt.1 hle)] at h
        norm_num at h
      obtain ⟨e, he, heb⟩ := exists_hasDerivAt_bump hgt
      rw [heb.deriv]
      exact mul_pos he (by linarith)
    have hsq : ∀ a : ℝ, HasDerivAt (fun s : ℝ => (4 * (s * a)) ^ 2) (2 * (4 * a) ^ 2) 1 := fun a =>
      ((((hasDerivAt_id (1 : ℝ)).mul_const a).const_mul 4).fun_pow 2).congr_deriv (by simp; ring)
    have h2 : HasDerivAt (fun s : ℝ => F (s • x))
        (d * (2 * (4 * x.re) ^ 2) + 2 * (4 * x.im) ^ 2) 1 := by
      have := ((HasDerivAt.comp (1 : ℝ) (by simpa using hdb) (hsq x.re)).add (hsq x.im)).sub_const 1
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      simp [F]
    rw [h1.unique h2]
    rcases eq_or_ne x.im 0 with hi | hi
    · have := hd1 hi
      rw [hi]
      intro e
      linarith
    · intro e
      have : 0 < (4 * x.im) ^ 2 := by positivity
      nlinarith [mul_nonneg hd0 (sq_nonneg (4 * x.re))]
  obtain ⟨τ, hτs, hτh, hτm, -, -⟩ := Manifold.exists_radialFunction hTc h0 huniq hloc
  have hrange : ∀ y : ℂ, y ≠ 0 → τ y ∈ Ioo (1 / 20 : ℝ) (1 / 2) := fun y hy => by
    obtain ⟨hp, hm⟩ := hτm y hy
    have e : ‖(τ y / ‖y‖) • y‖ = τ y := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hp.le (norm_nonneg _)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 hy)]
    have := hnorm _ hm
    rw [e] at this
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  obtain ⟨Φ, hΦ, hray, hon, -⟩ := Manifold.exists_supportedFamily_radialGraph
    (show (0 : ℝ) < 1 / 20 by norm_num) (show (1 / 20 : ℝ) < 1 / 2 by norm_num) hτs hτh hrange
  obtain ⟨Φ', hΦ', hinv⟩ := hΦ.exists_inverse
  refine ⟨Φ 1, Φ' 1, hΦ.contDiff 1, hΦ'.contDiff 1, fun w => (hinv 1 w).1,
    fun w => (hinv 1 w).2, hray 1,
    fun w hw => mem_ball_zero_iff.1 (hΦ.mapsTo 1 (mem_ball_zero_iff.2 hw)), fun w => ?_⟩
  constructor
  · intro h
    have hwT : Φ 1 w ∈ T := sub_eq_zero.2 h
    obtain ⟨c, hc, e⟩ := hray 1 w
    have hw : w ≠ 0 := fun z => h0 (by
      have h' := hwT
      rwa [e, z, smul_zero] at h')
    have hn := norm_pos_iff.2 hw
    set w₀ : ℂ := (1 / 20 / ‖w‖) • w with hw₀
    have hw₀n : ‖w₀‖ = 1 / 20 := by
      rw [hw₀, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn.ne']
    have e₀ : Φ 1 w₀ = (τ w / ‖w‖) • w := by
      rw [hon w₀ hw₀n, hw₀, hτh _ _ (by positivity), smul_smul]
      congr 1
      field_simp
    obtain ⟨s, -, hs⟩ := huniq w hw
    have hceq : c = τ w / ‖w‖ := (hs c ⟨hc, e ▸ hwT⟩).trans
      (hs _ ⟨div_pos (hτm w hw).1 hn, (hτm w hw).2⟩).symm
    rw [← hw₀n]
    exact congrArg norm ((hΦ.bijective 1).1 (by rw [e, e₀, hceq]))
  · intro hn
    have hw : w ≠ 0 := fun z => by norm_num [z] at hn
    have h : (τ w / ‖w‖) • w ∈ T := (hτm w hw).2
    rw [hn] at h
    rw [hon w hn]
    exact sub_eq_zero.1 h

end Lasagna.StandardHandle

end
