/-
Two holes which are joined at their crossing the other way round.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.JoinHole

/-!
# Two holes joined the other way round

If the first sheet is run through backwards, then the function `joinHole` joins the two holes in the
other way.  The holes are transversal to the time and to one of two further directions.

## Main results

* `FurtherProofs.PropertyP.exists_deriv_joinHole_conj`
-/

open scoped ComplexConjugate Topology
open Complex Set Filter

noncomputable section

namespace FurtherProofs.PropertyP

private theorem deriv_quickAngle_eq_zero {t : ℝ} (h : 1 ≤ |t|) : deriv quickAngle t = 0 := by
  wlog h₁ : 0 ≤ t generalizing t
  · have h₂ := this (t := -t) (by rwa [abs_neg]) (by linarith)
    have h₃ : (fun t => quickAngle (-t)) = fun t => -quickAngle t := funext quickAngle_neg
    have h₄ := deriv_comp_neg quickAngle t
    rw [h₃, deriv.fun_neg, h₂, neg_zero, neg_eq_zero] at h₄
    exact h₄
  rw [abs_of_nonneg h₁] at h
  refine IsLocalMax.deriv_eq_zero (.of_forall fun u => ?_)
  have h₂ := monotone_of_deriv_nonneg (contDiff_quickAngle.differentiable (by simp))
    deriv_quickAngle_nonneg (le_max_left u 1)
  rwa [quickAngle_eq_pi (le_max_right u 1), ← quickAngle_eq_pi h] at h₂

private theorem cos_quickAngle {t : ℝ} (h : 1 ≤ |t|) : Real.cos (quickAngle t / 2) = 0 := by
  rcases le_abs.1 h with h | h
  · simp [quickAngle_eq_pi h]
  · rw [← neg_neg t, quickAngle_neg, quickAngle_eq_pi h, neg_div, Real.cos_neg, Real.cos_pi_div_two]

/-- The first angle turns more quickly than the second. -/
private theorem mul_sin_ne {c t : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (h₀ : t ≠ 0) (h₁ : |t| < 1) :
    c * Real.cos (quickAngle t / 2) * Real.sin (t / 2) ≠
      Real.sin (quickAngle t / 2) * Real.cos (t / 2) := by
  wlog h₂ : 0 < t generalizing t
  · have h₃ := this (neg_ne_zero.2 h₀) (by rwa [abs_neg]) (by
      linarith [lt_of_le_of_ne (not_lt.1 h₂) h₀])
    simp only [quickAngle_neg, neg_div, Real.sin_neg, Real.cos_neg] at h₃
    contrapose! h₃
    linarith
  rw [abs_of_pos h₂] at h₁
  have h₃ := lt_quickAngle ⟨h₂, h₁.le⟩
  have h₄ := quickAngle_lt_pi ⟨h₂, h₁⟩
  have h₅ : 0 < Real.sin (quickAngle t / 2 - t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [Real.sin_sub] at h₅
  have h₆ : 0 ≤ Real.cos (quickAngle t / 2) * Real.sin (t / 2) :=
    mul_nonneg (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith))
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  nlinarith [hc.2]

/-- **Two holes joined the other way round are transversal**: the derivative along the time and one
along the collar or the second angle are linearly independent. -/
theorem exists_deriv_joinHole_conj {θ s t β : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (h : joinHole θ s (conj (exp (quickAngle t * I))) (exp (β * I)) = 0) :
    s = 0 ∧ ∃ w w' : ℂ, HasDerivAt (fun u : ℝ => joinHole θ (s + u)
        (conj (exp (quickAngle t * I))) (exp (β * I))) w 0 ∧
      (HasDerivAt (fun u : ℝ => joinHole θ s (conj (exp (quickAngle (t + u) * I)))
          (exp ((β + u : ℝ) * I))) w' 0 ∨
        exp (β * I) ≠ -exp (t * I) ∧
        HasDerivAt (fun u : ℝ => joinHole θ s (conj (exp (quickAngle t * I)))
          (exp ((β + u : ℝ) * I))) w' 0) ∧ (w * conj w').im ≠ 0 := by
  have e (x : ℝ) : conj (exp (x * I)) = exp ((-x : ℝ) * I) := by
    rw [← exp_conj, map_mul, conj_ofReal, conj_I, ofReal_neg, neg_mul, mul_neg]
  simp only [e] at h ⊢
  have hβ := (hasDerivAt_id (0 : ℝ)).const_add β
  by_cases ht : t ≠ 0 ∧ |t| < 1
  · obtain ⟨hs, c, hc, k, l, hk, hl, -, h₁, h₂, h₃⟩ := exists_hasDerivAt_joinHole
      (α := fun _ => -quickAngle t) hθ (by simpa using h) (hasDerivAt_const 0 _) hβ
    simp only [add_zero, id_eq, neg_div, Real.sin_neg, Real.cos_neg] at h₁ h₂ h₃
    have h₀ := sin_quickAngle_ne_zero ht.1
    obtain ⟨w, w', h₄, h₅, h₆⟩ := h₃ (fun h₄ => by
      have h₅ := mul_nonneg hc.1 (sq_nonneg (Real.cos (quickAngle t / 2) * Real.cos (β / 2)))
      have h₆ : (Real.sin (quickAngle t / 2) * Real.cos (β / 2)) ^ 2 + l * (c *
          (Real.cos (quickAngle t / 2) * Real.cos (β / 2)) ^ 2) = 0 := by
        linear_combination -Real.sin (quickAngle t / 2) * Real.cos (β / 2) * h₄ +
          l * Real.cos (quickAngle t / 2) * Real.cos (β / 2) * h₁
      have h₇ := (pow_eq_zero_iff two_ne_zero).1
        (le_antisymm (by linarith [mul_nonneg hl h₅]) (sq_nonneg (Real.sin (quickAngle t / 2) *
          Real.cos (β / 2))))
      have h₈ := (mul_eq_zero.1 h₇).resolve_left h₀
      have h₉ : Real.sin (β / 2) = 0 := by simpa [h₈, h₀] using h₁
      simp [h₈, h₉] at h₂)
    refine ⟨hs, w, w', h₄, .inr ⟨fun h₇ => ?_, h₅⟩, h₆⟩
    have h₈ : Real.cos β = -Real.cos t := by simpa [exp_ofReal_mul_I_re] using congrArg re h₇
    have h₉ : Real.sin β = -Real.sin t := by simpa [exp_ofReal_mul_I_im] using congrArg im h₇
    have h₁₀ : Real.sin (t / 2) ≠ 0 := by
      have := abs_lt.1 ht.2
      have := Real.pi_gt_three
      rw [Ne, Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)]
      simpa using ht.1
    refine mul_sin_ne hc ht.1 ht.2 (mul_left_cancel₀ h₁₀ ?_)
    have h₁₁ : Real.cos (β / 2) ^ 2 = Real.sin (t / 2) ^ 2 := by
      rw [Real.cos_sq, Real.sin_sq_eq_half_sub, mul_div_cancel₀ β two_ne_zero,
        mul_div_cancel₀ t two_ne_zero, h₈]
      ring
    have h₁₂ : Real.sin (β / 2) * Real.cos (β / 2) = -(Real.sin (t / 2) * Real.cos (t / 2)) := by
      have h₁₂ (x : ℝ) : Real.sin (x / 2) * Real.cos (x / 2) = Real.sin x / 2 := by
        rw [← mul_div_cancel_left₀ (Real.sin _ * _) two_ne_zero, ← mul_assoc, ← Real.sin_two_mul,
          mul_div_cancel₀ x two_ne_zero]
      rw [h₁₂, h₁₂, h₉, neg_div]
    linear_combination Real.cos (β / 2) * h₁ - c * Real.cos (quickAngle t / 2) * h₁₁ -
      Real.sin (quickAngle t / 2) * h₁₂
  · obtain ⟨hs, c, hc, k, l, hk, hl, hl', h₁, h₂, h₃⟩ := exists_hasDerivAt_joinHole hθ
      (by simpa using h) (hasDerivAt_quickAngle_add t).fun_neg hβ
    simp only [add_zero, id_eq, neg_div, Real.sin_neg, Real.cos_neg] at hl' h₁ h₂ h₃
    obtain ⟨w, w', h₄, h₅, h₆⟩ := h₃ (by
      rcases eq_or_ne t 0 with rfl | ht₀
      · have h₄ : quickAngle 0 = 0 := by linarith [neg_zero (G := ℝ) ▸ quickAngle_neg 0]
        simp only [h₄, zero_div, Real.sin_zero, Real.cos_zero, neg_zero, zero_mul, mul_zero,
          zero_add, one_mul, add_zero] at h₁ h₂ ⊢
        have h₅ := three_lt_deriv_quickAngle
        have h₆ := hl' h₁
        rw [← add_mul]
        exact mul_ne_zero (by linarith) h₂
      · have h₄ : 1 ≤ |t| := by
          by_contra h₄
          exact ht ⟨ht₀, not_le.1 h₄⟩
        simpa [deriv_quickAngle_eq_zero h₄, cos_quickAngle h₄] using h₂)
    exact ⟨hs, w, w', h₄, .inl h₅, h₆⟩

end FurtherProofs.PropertyP
