/-
A planar map with one regular zero in a disc does not send the rim into a half-plane.
-/
import Canon.Lemmas.BordismPresentation.Model.PlaneSmale.Trapped
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# A loop around a regular zero

Join the rim of the disc by segments to the only zero, which is regular.  Divided by the length,
the map extends to the zero as its differential on the unit vectors, which is odd, so this loop
has no logarithm, while a loop in an open half-plane has one.

## Main result

* `FloerLinks.GrigsbyNi.false_of_loop_in_halfPlane`
-/

open Set Metric Topology Filter Function
open scoped ContDiff ComplexConjugate

noncomputable section

namespace FloerLinks

namespace GrigsbyNi

open BordismPresentation.PlaneSmale

/-- **A loop around a regular zero is in no half-plane.** -/
theorem false_of_loop_in_halfPlane {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) {q : ℂ} (hq : ‖q‖ < 1)
    (h0 : g q = 0) (hd : Injective (fderiv ℝ g q))
    (hne : ∀ z ∈ closedBall (0 : ℂ) 1, g z = 0 → z = q) (e : ℂ)
    (hrim : ∀ u ∈ sphere (0 : ℂ) 1, 0 < (g u * conj e).re) : False := by
  have he : conj e ≠ 0 := fun h => by
    have := hrim 1 (by simp)
    simp [h] at this
  -- the unit vectors and the lengths of the segments to the rim
  set u : ℝ → ℂ := fun θ => Complex.exp (θ * Complex.I)
  have hu : ∀ θ, ‖u θ‖ = 1 := fun θ => Complex.norm_exp_ofReal_mul_I θ
  have hupi : ∀ θ, u (θ + Real.pi) = -u θ := fun θ => by
    simp only [u]
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have huc : Continuous u :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  set R : ℝ → ℝ := fun θ =>
    -(conj q * u θ).re + √((conj q * u θ).re ^ 2 + (1 - ‖q‖ ^ 2))
  have hRc : Continuous R := by fun_prop
  have hRpos : ∀ θ, 0 < R θ := fun θ => by
    have h2 : |(conj q * u θ).re| < √((conj q * u θ).re ^ 2 + (1 - ‖q‖ ^ 2)) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [norm_nonneg q])
    simp only [R]
    linarith [le_abs_self (conj q * u θ).re]
  have hRim : ∀ θ, q + R θ • u θ ∈ sphere (0 : ℂ) 1 := fun θ => by
    have hs : 0 ≤ (conj q * u θ).re ^ 2 + (1 - ‖q‖ ^ 2) := by nlinarith [norm_nonneg q]
    have h2 : (R θ + (conj q * u θ).re) ^ 2 = (conj q * u θ).re ^ 2 + (1 - ‖q‖ ^ 2) := by
      simp only [R]
      rw [show ∀ a b : ℝ, -a + b + a = b from fun a b => by ring, Real.sq_sqrt hs]
    rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
    have h1 : (u θ).re ^ 2 + (u θ).im ^ 2 = 1 := by
      have := (Complex.sq_norm (u θ)).symm
      rw [hu θ, Complex.normSq_apply] at this
      linarith
    have h3 : ‖q‖ ^ 2 = q.re ^ 2 + q.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at h2
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    linear_combination h2 + (R θ ^ 2) * h1 - h3
  -- the quotient, extended to the zero
  set cl : ℝ → ℝ := fun r => min (max r 0) 1
  have hcl : ∀ r, cl r ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  set G : ℝ × ℝ → ℂ := fun p =>
    (∫ s in (0 : ℝ)..1, fderiv ℝ g (q + (s * (cl p.1 * R p.2)) • u p.2) (u p.2)) * conj e
  have hGc : Continuous G := by
    refine Continuous.mul ?_ continuous_const
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    have hdg : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
    simp only [cl]
    fun_prop
  have hG : ∀ r θ, (cl r * R θ) • G (r, θ) = g (q + (cl r * R θ) • u θ) * conj e := fun r θ => by
    have hder : ∀ s : ℝ, HasDerivAt (fun s => g (q + (s * (cl r * R θ)) • u θ))
        ((cl r * R θ) • fderiv ℝ g (q + (s * (cl r * R θ)) • u θ) (u θ)) s := fun s => by
      have h1 := (hg.differentiable (by simp) (q + (s * (cl r * R θ)) • u θ)).hasFDerivAt
        |>.comp_hasDerivAt s ((((hasDerivAt_id s).mul_const (cl r * R θ)).smul_const (u θ)).const_add q)
      rw [map_smul, one_mul] at h1
      exact h1
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (fun s _ => hder s) (Continuous.intervalIntegrable (by
        have hdg : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
        fun_prop) _ _)
    rw [intervalIntegral.integral_smul] at h2
    simp only [G]
    rw [← smul_mul_assoc, h2]
    simp [h0]
  have hG0 : ∀ θ, G (0, θ) = fderiv ℝ g q (u θ) * conj e := fun θ => by
    simp [G, cl]
  have hGne : ∀ p, G p ≠ 0 := fun ⟨r, θ⟩ hz => by
    rcases (hcl r).1.eq_or_lt with hc | hc
    · have h1 : G (r, θ) = G (0, θ) := by simp [G, ← hc, show cl 0 = 0 by simp [cl]]
      rw [h1, hG0] at hz
      have h2 := hd (((mul_eq_zero.1 hz).resolve_right he).trans (map_zero _).symm)
      simpa [h2] using hu θ
    · have h1 := hG r θ
      rw [hz, smul_zero, eq_comm] at h1
      have hmem : q + (cl r * R θ) • u θ ∈ closedBall (0 : ℂ) 1 := by
        have h2 := (convex_closedBall (0 : ℂ) 1).add_smul_sub_mem
          (mem_closedBall_zero_iff.2 hq.le) (sphere_subset_closedBall (hRim θ)) (hcl r)
        rwa [add_sub_cancel_left, smul_smul] at h2
      have h3 := hne _ hmem ((mul_eq_zero.1 h1).resolve_right he)
      rw [add_eq_left, smul_eq_zero] at h3
      rcases h3 with h3 | h3
      · exact (mul_pos hc (hRpos θ)).ne' h3
      · simpa [h3] using hu θ
  -- its logarithm is periodic
  obtain ⟨Λ, hΛc, hΛ0, hΛe⟩ := exists_plane_log hGc hGne (1, 0)
    (a := Complex.log (G (1, 0))) (Complex.exp_log (hGne _))
  have hre : ∀ θ, 0 < (G (1, θ)).re := fun θ => by
    have h1 := congrArg Complex.re (hG 1 θ)
    simp only [show cl 1 = 1 by simp [cl], one_mul, Complex.smul_re, smul_eq_mul] at h1
    exact (pos_iff_pos_of_mul_pos (h1 ▸ hrim _ (hRim θ))).1 (hRpos θ)
  have hband : ∀ θ, 0 ≤ θ → (Λ (1, θ)).im ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun θ hθ => by
    have hav : ∀ v : ℝ, Real.cos v = 0 → ∀ x ∈ Icc 0 θ, (Λ (1, x)).im ≠ v := fun v hv x _ hx => by
      have := hre x
      rw [← hΛe (1, x), Complex.exp_re, hx, hv, mul_zero] at this
      exact lt_irrefl 0 this
    have hc : ContinuousOn (fun x => (Λ (1, x)).im) (Icc 0 θ) :=
      (Complex.continuous_im.comp (hΛc.comp (by fun_prop))).continuousOn
    have hs : (Λ (1, 0)).im ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      rw [hΛ0, Complex.log_im]
      have := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hre 0))
      exact abs_lt.1 this
    exact ⟨(side_of_avoid hθ hc (hav _ (by simp))).2 hs.1,
      (side_of_avoid hθ hc (hav _ Real.cos_pi_div_two)).1 hs.2⟩
  have hperG : ∀ r θ, G (r, θ + 2 * Real.pi) = G (r, θ) := fun r θ => by
    have h1 : u (θ + 2 * Real.pi) = u θ := by
      rw [show θ + 2 * Real.pi = θ + Real.pi + Real.pi by ring, hupi, hupi, neg_neg]
    simp [G, R, h1]
  have hper : ∀ p : ℝ × ℝ, Λ (p.1, p.2 + 2 * Real.pi) = Λ p := by
    have h2 : Λ (1, 2 * Real.pi) = Λ (1, 0) := by
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
        (show Complex.exp (Λ (1, 2 * Real.pi)) = Complex.exp (Λ (1, 0)) by
          rw [hΛe, hΛe]
          simpa using hperG 1 0)
      have hpi := Real.pi_pos
      have a := hband (2 * Real.pi) (by positivity)
      have b := hband 0 le_rfl
      have him := congrArg Complex.im hk
      simp at him
      have hk0 : k = 0 := by
        by_contra hk0
        rcases lt_or_gt_of_ne hk0 with hlt | hgt
        · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          nlinarith [a.1, b.2]
        · have : (1 : ℝ) ≤ k := by exact_mod_cast hgt
          nlinarith [a.2, b.1]
      simpa [hk0] using hk
    intro p
    refine congrFun (Complex.isCoveringMap_exp.eq_of_comp_eq
      (g₁ := fun p : ℝ × ℝ => Λ (p.1, p.2 + 2 * Real.pi)) (g₂ := Λ) (hΛc.comp (by fun_prop)) hΛc
      (funext fun x => Subtype.ext ?_) (1, 0) (by simpa using h2)) p
    show Complex.exp (Λ (x.1, x.2 + 2 * Real.pi)) = Complex.exp (Λ x)
    rw [hΛe, hΛe, hperG]
  -- but the differential is odd
  have hodd : ∀ θ, G (0, θ + Real.pi) = -G (0, θ) := fun θ => by
    rw [hG0, hG0, hupi, map_neg, neg_mul]
  set κ : ℂ := Λ (0, Real.pi) - Λ (0, 0)
  have hκ : Complex.exp κ = -1 := by
    rw [Complex.exp_sub, hΛe, hΛe, show Real.pi = 0 + Real.pi by ring, hodd, neg_div,
      div_self (hGne _)]
  have hshift : ∀ θ, Λ (0, θ + Real.pi) = Λ (0, θ) + κ := fun θ => by
    refine congrFun (Complex.isCoveringMap_exp.eq_of_comp_eq
      (g₁ := fun θ : ℝ => Λ (0, θ + Real.pi)) (g₂ := fun θ => Λ (0, θ) + κ) (hΛc.comp (by fun_prop))
      ((hΛc.comp (by fun_prop)).add continuous_const) (funext fun x => Subtype.ext ?_) 0
      (by simp [κ])) θ
    show Complex.exp (Λ (0, x + Real.pi)) = Complex.exp (Λ (0, x) + κ)
    rw [Complex.exp_add, hκ, hΛe, hΛe, hodd, mul_neg_one]
  have h2 := hshift Real.pi
  rw [show Real.pi + Real.pi = (0 : ℝ) + 2 * Real.pi by ring, hper (0, 0)] at h2
  have hκe : κ = Λ (0, Real.pi) - Λ (0, 0) := rfl
  have hκ0 : κ = 0 := by linear_combination -(1 / 2 : ℂ) * h2 + (1 / 2 : ℂ) * hκe
  rw [hκ0, Complex.exp_zero] at hκ
  norm_num at hκ

end GrigsbyNi

end FloerLinks
