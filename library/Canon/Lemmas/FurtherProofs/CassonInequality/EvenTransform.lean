import Canon.Lemmas.FurtherProofs.CassonInequality.LaplaceTransform
import Canon.Lemmas.FurtherProofs.CassonInequality.ThreeLines

/-!
# Laplace transforms related to that of an even function

## Main results

* `FurtherProofs.CassonInequality.norm_laplace_le_of_even`: a bound on a vertical line passes to
  the imaginary axis.
-/

noncomputable section

open Complex

namespace FurtherProofs.CassonInequality

/-- **The bound on one vertical line passes to the imaginary axis.**  The Laplace transforms of `f`
and of the even function `f₀` are related by an affine change of the variable and the exponential of
a quadratic polynomial. -/
theorem norm_laplace_le_of_even {f₀ f : ℝ → ℂ} {Q r c d l q₀ q₁ q₂ κ ε M u v : ℝ} (hQ : 0 < Q)
    (hr : 0 < r) (hc : c ≠ 0) (hε : 0 < ε) (heven : ∀ x, f₀ (-x) = f₀ x)
    (h₀ : ∀ s : ℝ, |s| < r → LaplaceIntegrable f₀ Q s)
    (hrel : ∀ s : ℝ, |s| < r → laplace f₀ Q s =
      exp ((q₀ + q₁ * s + q₂ * s ^ 2) * I) * laplace f Q (d + c * s))
    (hu : LaplaceIntegrable f Q u) (hv : LaplaceIntegrable f Q v) (hud : u < min d l)
    (hdv : max d l < v)
    (hM : ∀ σ : ℝ, ‖laplace f Q (l + σ * I)‖ ≤ M * Real.exp (κ * σ + ε * σ ^ 2)) (σ : ℝ) :
    ‖laplace f₀ Q (σ * I)‖ ≤ M * Real.exp (ε * ((l - d) ^ 2 + (c * σ) ^ 2)) := by
  obtain ⟨s₁, hs₁⟩ : ∃ s₁ : ℝ, d + c * s₁ = l := ⟨(l - d) / c, by field_simp; ring⟩
  set H : ℂ → ℂ := fun z => exp ((q₀ + q₁ * z + q₂ * z ^ 2) * I) * laplace f Q (d + c * z) with hH
  obtain ⟨ρ, hρ, hρr, hρu, hρv⟩ : ∃ ρ > 0, ρ ≤ r ∧ |c| * ρ ≤ min d l - u ∧
      |c| * ρ ≤ v - max d l := by
    have hc' := abs_pos.2 hc
    refine ⟨min r (min ((min d l - u) / |c|) ((v - max d l) / |c|)), lt_min hr (lt_min
      (div_pos (by linarith) hc') (div_pos (by linarith) hc')), min_le_left _ _, ?_, ?_⟩
    · rw [mul_comm, ← le_div_iff₀ hc']
      exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [mul_comm, ← le_div_iff₀ hc']
      exact (min_le_right _ _).trans (min_le_right _ _)
  have hre : ∀ z : ℂ, (d + c * z : ℂ).re = d + c * z.re := fun z => by simp
  have hmem : ∀ x : ℝ, min 0 s₁ - ρ < x → x < max 0 s₁ + ρ → u < d + c * x ∧ d + c * x < v := by
    intro x h1 h2
    rcases lt_or_gt_of_ne hc with hc | hc <;> rcases le_total 0 s₁ with h | h
    · rw [abs_of_neg hc, min_eq_right (by nlinarith)] at hρu
      rw [abs_of_neg hc, max_eq_left (by nlinarith)] at hρv
      rw [min_eq_left h] at h1
      rw [max_eq_right h] at h2
      constructor <;> nlinarith
    · rw [abs_of_neg hc, min_eq_left (by nlinarith)] at hρu
      rw [abs_of_neg hc, max_eq_right (by nlinarith)] at hρv
      rw [min_eq_right h] at h1
      rw [max_eq_left h] at h2
      constructor <;> nlinarith
    · rw [abs_of_pos hc, min_eq_left (by nlinarith)] at hρu
      rw [abs_of_pos hc, max_eq_right (by nlinarith)] at hρv
      rw [min_eq_left h] at h1
      rw [max_eq_right h] at h2
      constructor <;> nlinarith
    · rw [abs_of_pos hc, min_eq_right (by nlinarith)] at hρu
      rw [abs_of_pos hc, max_eq_left (by nlinarith)] at hρv
      rw [min_eq_right h] at h1
      rw [max_eq_left h] at h2
      constructor <;> nlinarith
  have hd : ∀ z : ℂ, min 0 s₁ - ρ < z.re → z.re < max 0 s₁ + ρ → DifferentiableAt ℂ H z :=
    fun z h1 h2 => by
      obtain ⟨h3, h4⟩ := hmem z.re h1 h2
      exact DifferentiableAt.mul (by fun_prop) (DifferentiableAt.comp (g := laplace f Q)
        (f := fun z : ℂ => d + c * z) z (differentiableAt_laplace hQ hu hv (by rwa [hre])
          (by rwa [hre])) (by fun_prop))
  have hEq : Set.EqOn (laplace f₀ Q) H {z | |z.re| < ρ} := by
    refine eqOn_strip hρ (fun z hz => ?_) (fun z hz => ?_) fun s hs => hrel s (hs.trans_le hρr)
    · obtain ⟨s, h1, h2⟩ := exists_between (show |z.re| < ρ from hz)
      have hs : 0 < s := (abs_nonneg _).trans_lt h1
      obtain ⟨h3, h4⟩ := abs_lt.1 h1
      exact (differentiableAt_laplace hQ (h₀ (-s) (by rw [abs_neg, abs_of_pos hs]; linarith))
        (h₀ s (by rw [abs_of_pos hs]; linarith)) h3 h4).differentiableWithinAt
    · obtain ⟨h3, h4⟩ := abs_lt.1 (show |z.re| < ρ from hz)
      exact (hd z (by linarith [min_le_left 0 s₁]) (by linarith [le_max_left 0 s₁])
        ).differentiableWithinAt
  have hnorm : ∀ z : ℂ, ‖H z‖ =
      Real.exp (-(q₁ * z.im + q₂ * (2 * z.re * z.im))) * ‖laplace f Q (d + c * z)‖ := fun z => by
    rw [hH, norm_mul, norm_exp]
    congr 2
    rw [mul_I_re, neg_inj]
    simp only [add_im, ofReal_im, ofReal_re, pow_two, mul_im]
    ring
  obtain ⟨K, hK⟩ := exists_norm_laplace_le hQ hu hv
  have key := norm_le_of_even (H := H) (s₁ := s₁) (r := ρ) (κ := κ * c - (q₁ + 2 * q₂ * s₁))
    (ε := ε * c ^ 2) (M := M) (K := K) (K' := |q₁| + 2 * |q₂| * |s₁|) hρ (by positivity) hd
    (fun z hz => ?_) (fun z h1 h2 => ?_) (fun τ => ?_) σ
  · rw [hEq (by simpa using hρ)]
    refine key.trans (le_of_eq ?_)
    rw [← hs₁]
    ring_nf
  · rw [← hEq hz, ← hEq (by simpa using hz), laplace_neg heven]
  · obtain ⟨h3, h4⟩ := hmem z.re (by linarith) (by linarith)
    have h5 := hK (d + c * z) (by rw [hre]; exact h3.le) (by rw [hre]; exact h4.le)
    rw [hnorm, mul_comm]
    refine mul_le_mul h5 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le ((norm_nonneg _).trans h5)
    have h6 : |z.re| ≤ |s₁| := by
      rcases le_total 0 s₁ with h | h
      · rw [min_eq_left h] at h1
        rw [max_eq_right h] at h2
        rwa [abs_of_nonneg h1, abs_of_nonneg h]
      · rw [min_eq_right h] at h1
        rw [max_eq_left h] at h2
        rw [abs_of_nonpos h2, abs_of_nonpos h]
        linarith
    have h7 : -(q₁ * z.im) ≤ |q₁| * |z.im| := by rw [← abs_mul]; exact neg_le_abs _
    have h8 : -(q₂ * (2 * z.re * z.im)) ≤ 2 * |q₂| * |s₁| * |z.im| := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_two]
      have := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 2 * |q₂| * |z.im|)
      linarith
    linarith
  · have e : (d : ℂ) + c * (s₁ + τ * I) = l + (c * τ : ℝ) * I := by
      rw [← hs₁]
      push_cast
      ring
    rw [hnorm, e]
    refine (mul_le_mul_of_nonneg_left (hM _) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    simp
    ring

end FurtherProofs.CassonInequality

end
