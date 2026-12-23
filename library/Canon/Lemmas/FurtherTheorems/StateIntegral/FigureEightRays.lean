/-
The one-dimensional state integral of the figure-eight knot over two rays.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.LineBounds
import Canon.Lemmas.FurtherTheorems.StateIntegral.LineToRays

/-!
# The state integral of the figure-eight knot over two rays

The line over which the state integral of the figure-eight knot is taken is deformed into two rays
in the directions `i b` and `i / b`, which start far below the poles.

## Main results

* `FurtherTheorems.StateIntegral.FigureEight.exists_integral_line_eq_rays`: the integral over the rays.
-/

noncomputable section

open Complex MeasureTheory Set

open scoped Real

namespace FurtherTheorems.StateIntegral.FigureEight

/-- The exponent of the integrand in a sector. -/
theorem exists_exponent_le {κ c d : ℝ} (hc : 0 < c) (hd : 0 < d) (a w y : ℝ) :
    ∃ D : ℝ, ∀ r r' : ℝ, 0 ≤ r → 0 ≤ r' →
      (a - r - r' * c) * (κ + r' * d) + w * (y + r' * d) ≤ D - κ * (r + r') := by
  set A := a * d + w * d - c * κ + κ with hA
  refine ⟨a * κ + w * y + A ^ 2 / (4 * (c * d)), fun r r' hr hr' => ?_⟩
  have h1 : A * r' - c * d * r' ^ 2 ≤ A ^ 2 / (4 * (c * d)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [sq_nonneg (2 * (c * d) * r' - A)]
  have h2 : 0 ≤ r * r' * d := by positivity
  linear_combination h1 + h2

theorem norm_exp_sub (ω x : ℂ) : ‖exp (2 * π * ω * x - π * I * x ^ 2)‖ =
    Real.exp (2 * π * (x.re * (x.im + ω.re) - ω.im * x.im)) := by
  rw [norm_exp]
  congr 1
  simp [pow_two]
  ring

theorem norm_exp_add (ω x : ℂ) : ‖exp (2 * π * ω * x + π * I * x ^ 2)‖ =
    Real.exp (2 * π * (-x.re * (x.im - ω.re) - ω.im * x.im)) := by
  rw [norm_exp]
  congr 1
  simp [pow_two]
  ring

variable {b : ℂ}

theorem point_re (s r : ℝ) :
    (I * (s * b + r * b⁻¹)).re = r * (b.im / normSq b) - s * b.im := by
  simp
  ring

theorem point_im (s r : ℝ) :
    (I * (s * b + r * b⁻¹)).im = s * b.re + r * (b.re / normSq b) := by
  simp

/-- Every point has coordinates. -/
theorem exists_coordinates (hb : 0 < b.re) (him : 0 < b.im) (x : ℂ) :
    ∃ s r : ℝ, x = I * (s * b + r * b⁻¹) := by
  have hn : 0 < normSq b := normSq_pos.2 fun h => by simp [h] at hb
  refine ⟨(x.im / b.re - x.re / b.im) / 2, normSq b * (x.im / b.re + x.re / b.im) / 2,
    Complex.ext ?_ ?_⟩
  · rw [point_re]
    field_simp
    ring
  · rw [point_im]
    field_simp
    ring

/-- The real directions in coordinates. -/
theorem ofReal_eq (hb : 0 < b.re) (him : 0 < b.im) (t : ℝ) :
    (t : ℂ) = I * ((-(t / (2 * b.im)) : ℝ) * b + (t / (2 * b.im) * normSq b : ℝ) * b⁻¹) := by
  have hn : 0 < normSq b := normSq_pos.2 fun h => by simp [h] at hb
  refine Complex.ext ?_ ?_
  · rw [point_re, ofReal_re]
    field_simp
    ring
  · rw [point_im, ofReal_im]
    field_simp
    ring

/-- An exponential bound in a sector. -/
theorem exists_norm_le_exp {f : ℂ → ℂ} {X : ℝ → ℝ → ℂ} {C κ c d a w y : ℝ} (hc : 0 < c) (hd : 0 < d)
    (h : ∀ r r' : ℝ, 0 ≤ r → 0 ≤ r' → ‖f (X r r')‖ ≤
      C * Real.exp (2 * π * ((a - r - r' * c) * (κ + r' * d) + w * (y + r' * d)))) :
    ∃ C' : ℝ, ∀ r r' : ℝ, 0 ≤ r → 0 ≤ r' →
      ‖f (X r r')‖ ≤ C' * Real.exp (-(2 * π * κ) * (r + r')) := by
  obtain ⟨D, hD⟩ := exists_exponent_le (κ := κ) hc hd a w y
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h 0 0 le_rfl le_rfl))
    (Real.exp_pos _)
  refine ⟨C * Real.exp (2 * π * D), fun r r' hr hr' => (h r r' hr hr').trans ?_⟩
  rw [mul_assoc C, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
  linear_combination 2 * π * hD r r' hr hr'

/-- **The integral over a line as an integral over two rays.** -/
theorem exists_integral_line_eq_rays (hb : 0 < b.re) (him : 0 < b.im) {l m : Bool → ℤ} {y : ℝ}
    (h₁ : -(frequency b (l false) (m false)).re < y)
    (h₂ : (frequency b (l false) (m false) - frequency b (l true) (m true)).re < y)
    (h₃ : y < ((b + b⁻¹) / 2).re) (h₄ : y < ((b + b⁻¹) / 2 - frequency b (l true) (m true)).re) :
    ∃ N : ℕ, ∀ M ≥ N, ∀ M' ≥ N, ∀ p, p = I * (-M * b + (m true - M') * b⁻¹) →
      ∫ t : ℝ, lineIntegrand b l m (t + y * I) =
        (∫ t in Ioi (0 : ℝ), lineIntegrand b l m (p + t * (I * b⁻¹)) * (I * b⁻¹)) -
          ∫ t in Ioi (0 : ℝ), lineIntegrand b l m (p + t * (I * b)) * (I * b) := by
  have hn : 0 < normSq b := normSq_pos.2 fun h => by simp [h] at hb
  have hd : 0 < b.re / normSq b := div_pos hb hn
  have hc : 0 < b.im / normSq b := div_pos him hn
  refine ⟨⌈-y / b.re⌉₊ + (l true).natAbs + (m true).natAbs + 1, fun M hM M' hM' p hp => ?_⟩
  have hM₁ : -y ≤ M * b.re := by
    rw [← div_le_iff₀ hb]
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (by lia : ⌈-y / b.re⌉₊ ≤ M)
  set s₀ : ℝ := -M with hs₀
  set r₀ : ℝ := m true - M' with hr₀
  have hp' : p = I * (s₀ * b + r₀ * b⁻¹) := by
    rw [hp, hs₀, hr₀]
    push_cast
    ring
  have hs₁ : s₀ ≤ -1 := by
    have : 1 ≤ M := by lia
    have : (1 : ℝ) ≤ M := by exact_mod_cast this
    linarith
  have hs₂ : s₀ ≤ -l true := by
    have : l true ≤ M := by lia
    have : (l true : ℝ) ≤ M := by exact_mod_cast this
    linarith
  have hr₁ : r₀ ≤ -1 := by
    have : m true + 1 ≤ M' := by lia
    have : (m true + 1 : ℝ) ≤ M' := by exact_mod_cast this
    linarith
  have hr₂ : r₀ ≤ m true := by
    have : (0 : ℝ) ≤ M' := M'.cast_nonneg
    linarith
  have him_p : p.im ≤ y := by
    rw [hp', point_im]
    nlinarith
  -- the half-plane below the line and the two half-planes of coordinates
  have hω (i : Bool) : (frequency b (l i) (m i)).re = l i * b.re - m i * (b.re / normSq b) := by
    rw [frequency, div_eq_mul_inv]
    simp
  have hw : ((b + b⁻¹) / 2).re = (b.re + b.re / normSq b) / 2 := by simp
  have d₀ : DifferentiableOn ℂ (lineIntegrand b l m) {x | x.im ≤ y} := fun x hx => by
    obtain ⟨s, r, rfl⟩ := exists_coordinates hb him x
    rw [mem_ofPred_eq, point_im] at hx
    rw [sub_re, hω, hw] at h₄
    rw [hw] at h₃
    refine (differentiableAt_lineIntegrand hb him ?_ ?_).differentiableWithinAt <;>
    · by_contra! h
      nlinarith
  have d₁ : DifferentiableOn ℂ (lineIntegrand b l m)
      {x | ∃ s r : ℝ, r ≤ r₀ ∧ x = I * (s * b + r * b⁻¹)} := by
    rintro _ ⟨s, r, hr, rfl⟩
    exact (differentiableAt_lineIntegrand hb him (Or.inr (by linarith))
      (Or.inr (by linarith))).differentiableWithinAt
  have d₂ : DifferentiableOn ℂ (lineIntegrand b l m)
      {x | ∃ s r : ℝ, s ≤ s₀ ∧ x = I * (s * b + r * b⁻¹)} := by
    rintro _ ⟨s, r, hs, rfl⟩
    exact (differentiableAt_lineIntegrand hb him (Or.inl (by linarith))
      (Or.inl (by linarith))).differentiableWithinAt
  have convex_r : Convex ℝ {x | ∃ s r : ℝ, r ≤ r₀ ∧ x = I * (s * b + r * b⁻¹)} := by
    rintro _ ⟨s, r, hr, rfl⟩ _ ⟨s', r', hr', rfl⟩ α β hα hβ hαβ
    refine ⟨α * s + β * s', α * r + β * r', ?_, ?_⟩
    · exact convex_Iic r₀ hr hr' hα hβ hαβ
    · simp only [real_smul]
      push_cast
      ring
  have convex_s : Convex ℝ {x | ∃ s r : ℝ, s ≤ s₀ ∧ x = I * (s * b + r * b⁻¹)} := by
    rintro _ ⟨s, r, hs, rfl⟩ _ ⟨s', r', hs', rfl⟩ α β hα hβ hαβ
    refine ⟨α * s + β * s', α * r + β * r', ?_, ?_⟩
    · exact convex_Iic s₀ hs hs' hα hβ hαβ
    · simp only [real_smul]
      push_cast
      ring
  -- the two sectors
  set R := (y - p.im) / b.re with hR
  set R' := (y - p.im) / (b.re / normSq b) with hR'
  have hR₀ : 0 ≤ R := div_nonneg (sub_nonneg.2 him_p) hb.le
  have hR₀' : 0 ≤ R' := div_nonneg (sub_nonneg.2 him_p) hd.le
  set κ := (2 * b.im)⁻¹ with hκ
  have hκ₀ : 0 < κ := by positivity
  have one_eq : (1 : ℂ) = I * (-κ * b + κ * normSq b * b⁻¹) := by
    have := ofReal_eq hb him 1
    rw [one_div] at this
    push_cast at this
    rw [hκ]
    push_cast
    exact this
  have e₁ (r r' : ℝ) : p + R * (I * b) + r * (-1) + r' * (I * b) =
      I * ((s₀ + R + r' + κ * r : ℝ) * b + (r₀ - κ * r * normSq b : ℝ) * b⁻¹) := by
    rw [hp']
    push_cast
    linear_combination -r * one_eq
  have e₂ (r r' : ℝ) : p + R' * (I * b⁻¹) + r * 1 + r' * (I * b⁻¹) =
      I * ((s₀ - κ * r : ℝ) * b + (r₀ + R' + r' + κ * r * normSq b : ℝ) * b⁻¹) := by
    rw [hp']
    push_cast
    linear_combination r * one_eq
  obtain ⟨C, hC⟩ := exists_norm_lineIntegrand_le_sub hb him (l := l) (m := m) (r₀ := r₀)
    (by linarith) (by linarith) s₀
  obtain ⟨C', hC'⟩ := exists_norm_lineIntegrand_le_add hb him (l := l) (m := m) (s₀ := s₀)
    (by linarith) (by linarith) r₀
  set ω := frequency b (l false) (m false)
  set ω' := ω - frequency b (l true) (m true)
  have im₁ : (p + R * (I * b)).im = y := by
    rw [add_im, im_ofReal_mul, I_mul_im, hR, div_mul_cancel₀ _ hb.ne', add_sub_cancel]
  have im₂ : (p + R' * (I * b⁻¹)).im = y := by
    rw [add_im, im_ofReal_mul, I_mul_im, inv_re, hR', div_mul_cancel₀ _ hd.ne', add_sub_cancel]
  obtain ⟨B, hB⟩ := exists_norm_le_exp (f := lineIntegrand b l m)
    (X := fun r r' => p + R * (I * b) + r * (-1) + r' * (I * b)) (C := C) (κ := y + ω.re)
    (a := (p + R * (I * b)).re) (w := -ω.im) (y := y) him hb fun r r' hr hr' => by
      have hκr : 0 ≤ κ * r := by positivity
      have hκr' : 0 ≤ κ * r * normSq b := by positivity
      refine (hC _ _ (by linarith) (by linarith) _ (e₁ r r')).trans_eq ?_
      have h1 : (p + R * (I * b) + r * (-1) + r' * (I * b)).re =
          (p + R * (I * b)).re - r - r' * b.im := by
        simp
        ring
      have h2 : (p + R * (I * b) + r * (-1) + r' * (I * b)).im = y + r' * b.re := by
        rw [add_im, add_im, im₁]
        simp
      rw [norm_exp_sub, h1, h2]
      ring_nf
  obtain ⟨B', hB'⟩ := exists_norm_le_exp (f := lineIntegrand b l m)
    (X := fun r r' => p + R' * (I * b⁻¹) + r * 1 + r' * (I * b⁻¹)) (C := C') (κ := y - ω'.re)
    (a := -(p + R' * (I * b⁻¹)).re) (w := -ω'.im) (y := y) hc hd fun r r' hr hr' => by
      have hκr : 0 ≤ κ * r := by positivity
      have hκr' : 0 ≤ κ * r * normSq b := by positivity
      refine (hC' _ _ (by linarith) (by linarith) _ (e₂ r r')).trans_eq ?_
      have h1 : (p + R' * (I * b⁻¹) + r * 1 + r' * (I * b⁻¹)).re =
          (p + R' * (I * b⁻¹)).re + r + r' * (b.im / normSq b) := by
        simp
        ring
      have h2 : (p + R' * (I * b⁻¹) + r * 1 + r' * (I * b⁻¹)).im =
          y + r' * (b.re / normSq b) := by
        rw [add_im, add_im, im₂]
        simp
      rw [norm_exp_add, h1, h2]
      ring_nf
  refine integral_line_eq (R := R) (R' := R') (by have := Real.pi_pos; nlinarith)
    (by have := Real.pi_pos; nlinarith) (convex_halfSpace_im_le y) d₀ convex_r d₁ convex_s d₂ hR₀
    hR₀' im₁ im₂ ?_ him_p im₁.le im₂.le (fun r r' hr hr' => ⟨_, _, ?_, e₁ r r'⟩) hB
    (fun r r' hr hr' => ⟨_, _, ?_, e₂ r r'⟩) hB'
  · rw [add_re, add_re, re_ofReal_mul, re_ofReal_mul, I_mul_re, I_mul_re, inv_im, neg_div, neg_neg]
    nlinarith
  · have : 0 ≤ κ * r * normSq b := by positivity
    linarith
  · have : 0 ≤ κ * r := by positivity
    linarith

end FurtherTheorems.StateIntegral.FigureEight

end
