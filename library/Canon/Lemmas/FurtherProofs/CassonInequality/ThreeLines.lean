import Mathlib.Analysis.Complex.PhragmenLindelof

/-!
# Three lines for even functions

## Main results

* `FurtherProofs.CassonInequality.norm_le_of_even`
-/

open Complex Filter
open scoped Topology

namespace FurtherProofs.CassonInequality

/-- The real part of the exponent that is used on a vertical strip. -/
theorem re_gaussian (a ε : ℝ) (z : ℂ) : (a * z ^ 2 * I + ε * z ^ 2).re =
    ε * (z.re ^ 2 - z.im ^ 2) - a * (2 * z.re * z.im) := by
  simp [pow_two]
  ring

/-- Three lines for an even function, with the vertical line to the right of the axis. -/
theorem norm_le_of_even_of_pos {H : ℂ → ℂ} {s₁ r κ ε M K K' : ℝ} (hs : 0 < s₁) (hr : 0 < r)
    (hε : 0 < ε) (hd : ∀ z : ℂ, -r < z.re → z.re < s₁ + r → DifferentiableAt ℂ H z)
    (heven : ∀ z : ℂ, |z.re| < r → H (-z) = H z)
    (hgrowth : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ s₁ → ‖H z‖ ≤ K * Real.exp (K' * |z.im|))
    (hM : ∀ σ : ℝ, ‖H (s₁ + σ * I)‖ ≤ M * Real.exp (κ * σ + ε * σ ^ 2)) (σ : ℝ) :
    ‖H (σ * I)‖ ≤ M * Real.exp (ε * (s₁ ^ 2 + σ ^ 2)) := by
  classical
  set T : ℂ → ℂ := fun z => if 0 ≤ z.re then H z else H (-z) with hT
  set g : ℂ → ℂ := fun z => (κ / (2 * s₁) : ℝ) * z ^ 2 * I + ε * z ^ 2 with hg
  have hTd : ∀ z : ℂ, |z.re| ≤ s₁ → DifferentiableAt ℂ T z := fun z hz => by
    obtain ⟨h1, h2⟩ := abs_le.1 hz
    rcases lt_trichotomy z.re 0 with h | h | h
    · refine (DifferentiableAt.comp (g := H) (f := fun z => -z) z (hd _ (by rw [neg_re]; linarith)
        (by rw [neg_re]; linarith)) (by fun_prop)).congr_of_eventuallyEq ?_
      filter_upwards [continuous_re.continuousAt.eventually (gt_mem_nhds h)] with w hw
      exact if_neg (not_le.2 hw)
    · refine (hd z (by linarith) (by linarith)).congr_of_eventuallyEq ?_
      filter_upwards [continuous_re.continuousAt.eventually (Metric.ball_mem_nhds z.re hr)]
        with w hw
      rw [h, Real.dist_eq, sub_zero] at hw
      simp only [hT]
      split_ifs
      exacts [rfl, heven w hw]
    · refine (hd z (by linarith) (by linarith)).congr_of_eventuallyEq ?_
      filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds h)] with w hw
      exact if_pos hw.le
  have hTn : ∀ z : ℂ, |z.re| ≤ s₁ → ‖T z‖ ≤ K * Real.exp (K' * |z.im|) := fun z hz => by
    obtain ⟨h1, h2⟩ := abs_le.1 hz
    simp only [hT]
    split_ifs with h
    · exact hgrowth z h h2
    · have := hgrowth (-z) (by rw [neg_re]; linarith) (by rw [neg_re]; linarith)
      rwa [neg_im, abs_neg] at this
  have hgn : ∀ z, ‖exp (g z)‖ =
      Real.exp (ε * (z.re ^ 2 - z.im ^ 2) - κ / (2 * s₁) * (2 * z.re * z.im)) := fun z => by
    rw [norm_exp, re_gaussian]
  have hcl : closure (re ⁻¹' Set.Ioo (-s₁) s₁) ⊆ {z : ℂ | |z.re| ≤ s₁} :=
    closure_minimal (fun z hz => (abs_lt.2 hz).le) (isClosed_le (by fun_prop) continuous_const)
  have key := PhragmenLindelof.vertical_strip (f := fun z => T z * exp (g z)) (a := -s₁) (b := s₁)
    (C := M * Real.exp (ε * s₁ ^ 2)) (z := σ * I)
    (DifferentiableOn.diffContOnCl fun z hz => ((hTd z (hcl hz)).mul
      (by fun_prop)).differentiableWithinAt) ?_ ?_ ?_ (by simp [hs.le]) (by simp [hs.le])
  · have e : T (σ * I) = H (σ * I) := by simp [hT]
    rw [norm_mul, e, hgn] at key
    have h2 : ε * ((σ * I : ℂ).re ^ 2 - (σ * I : ℂ).im ^ 2) -
        κ / (2 * s₁) * (2 * (σ * I : ℂ).re * (σ * I : ℂ).im) = -(ε * σ ^ 2) := by simp
    rw [h2, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at key
    rwa [mul_add, Real.exp_add, ← mul_assoc]
  · refine ⟨0, div_pos Real.pi_pos (by linarith), 1, Asymptotics.IsBigO.of_bound (|K| *
      Real.exp (ε * s₁ ^ 2 + (|K'| + |κ|) ^ 2 / (4 * ε))) ?_⟩
    refine eventually_inf_principal.2 (.of_forall fun z hz => ?_)
    have hz' : |z.re| ≤ s₁ := (abs_lt.2 hz).le
    have h1 : (1 : ℝ) ≤ ‖Real.exp (1 * Real.exp (0 * |z.im|))‖ := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.one_le_exp (by positivity)
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) h1)
    rw [norm_mul, hgn]
    refine (mul_le_mul_of_nonneg_right ((hTn z hz').trans (mul_le_mul_of_nonneg_right
      (le_abs_self K) (Real.exp_pos _).le)) (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg K)
    have h2 : K' * |z.im| ≤ |K'| * |z.im| :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
    have h3 : -(κ / (2 * s₁) * (2 * z.re * z.im)) ≤ |κ| * |z.im| := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, abs_div, abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos hs]
      have : |κ| / (2 * s₁) * (2 * |z.re| * |z.im|) = |κ| * |z.im| * (|z.re| / s₁) := by
        field_simp
      rw [this]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one hs).2 hz')
    have h4 : (|K'| + |κ|) * |z.im| - ε * z.im ^ 2 ≤ (|K'| + |κ|) ^ 2 / (4 * ε) := by
      rw [le_div_iff₀ (by positivity), ← sq_abs z.im]
      nlinarith [sq_nonneg (|K'| + |κ| - 2 * ε * |z.im|)]
    have h5 : z.re ^ 2 ≤ s₁ ^ 2 := sq_le_sq.2 (by rwa [abs_of_pos hs])
    nlinarith
  · intro z hz
    have e : T z = H (s₁ + (-z.im : ℝ) * I) := by
      simp only [hT]
      rw [if_neg (by rw [hz]; linarith)]
      congr 1
      apply Complex.ext <;> simp [hz]
    rw [norm_mul, e, hgn]
    refine (mul_le_mul_of_nonneg_right (hM _) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    rw [hz]
    field_simp
    ring
  · intro z hz
    have e : T z = H (s₁ + z.im * I) := by
      simp only [hT]
      rw [if_pos (by rw [hz]; exact hs.le)]
      congr 1
      apply Complex.ext <;> simp [hz]
    rw [norm_mul, e, hgn]
    refine (mul_le_mul_of_nonneg_right (hM _) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    rw [hz]
    field_simp
    ring

/-- **Three lines for an even function.**  A bound on one vertical line that grows by the
exponential of a linear function gives the same bound on the imaginary axis without it. -/
theorem norm_le_of_even {H : ℂ → ℂ} {s₁ r κ ε M K K' : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hd : ∀ z : ℂ, min 0 s₁ - r < z.re → z.re < max 0 s₁ + r → DifferentiableAt ℂ H z)
    (heven : ∀ z : ℂ, |z.re| < r → H (-z) = H z)
    (hgrowth : ∀ z : ℂ, min 0 s₁ ≤ z.re → z.re ≤ max 0 s₁ → ‖H z‖ ≤ K * Real.exp (K' * |z.im|))
    (hM : ∀ σ : ℝ, ‖H (s₁ + σ * I)‖ ≤ M * Real.exp (κ * σ + ε * σ ^ 2)) (σ : ℝ) :
    ‖H (σ * I)‖ ≤ M * Real.exp (ε * (s₁ ^ 2 + σ ^ 2)) := by
  rcases lt_trichotomy s₁ 0 with h | rfl | h
  · rw [min_eq_right h.le, max_eq_left h.le] at hd hgrowth
    have key := norm_le_of_even_of_pos (H := fun z => H (-z)) (s₁ := -s₁) (κ := -κ) (M := M)
      (K := K) (K' := K') (neg_pos.2 h) hr hε (fun z h1 h2 => DifferentiableAt.comp (g := H)
        (f := fun z => -z) z (hd _ (by rw [neg_re]; linarith) (by rw [neg_re]; linarith))
        (by fun_prop)) (fun z hz => heven (-z) (by rwa [neg_re, abs_neg]))
      (fun z h1 h2 => by
        have := hgrowth (-z) (by rw [neg_re]; linarith) (by rw [neg_re]; linarith)
        rwa [neg_im, abs_neg] at this)
      (fun τ => by
        have := hM (-τ)
        rw [show -((-s₁ : ℝ) + τ * I : ℂ) = s₁ + (-τ : ℝ) * I by push_cast; ring]
        refine this.trans (le_of_eq ?_)
        ring_nf) (-σ)
    simpa using key
  · have h1 := hM σ
    have h2 := hM (-σ)
    have e : H (((0 : ℝ) : ℂ) + (-σ : ℝ) * I) = H (σ * I) := by
      rw [← heven _ (by simpa using hr)]
      simp
    rw [e] at h2
    rw [ofReal_zero, zero_add] at h1
    have hM0 : 0 ≤ M := by
      have := (norm_nonneg _).trans h1
      exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
    rcases le_total (κ * σ) 0 with h3 | h3
    · exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hM0)
    · exact h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hM0)
  · rw [min_eq_left h.le, max_eq_right h.le] at hd hgrowth
    exact norm_le_of_even_of_pos h hr hε (fun z h1 h2 => hd z (by linarith) h2) heven hgrowth hM σ

end FurtherProofs.CassonInequality
