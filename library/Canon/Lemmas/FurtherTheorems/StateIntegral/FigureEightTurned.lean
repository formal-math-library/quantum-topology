/-
The one-dimensional state integral of the figure-eight knot over a line with turned up ends.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.FigureEightLine
import Canon.Lemmas.FurtherTheorems.StateIntegral.OneVariable
import Canon.Lemmas.FurtherTheorems.StateIntegral.TwoRays

/-!
# The state integral of the figure-eight knot over a line with turned up ends

For all integers `k` and `k'` the integral with the parameters `l = (k, 0)` and `m = (k', 0)`
converges over a line with turned up ends, and it is the one over two rays in the directions `i b`
and `i / b`.

## Main results

* `Supplements.StateIntegral.integral_two_rays_lineIntegrand`: the integral over the rays.
-/

noncomputable section

open Complex MeasureTheory Set
open FurtherTheorems.StateIntegral FurtherTheorems.StateIntegral.FigureEight

open scoped Real

namespace Supplements.StateIntegral

/-- The exponent of a Gaussian along rays. -/
theorem exists_gaussian_le {K a : ℝ} (ha : 0 < a) :
    ∃ D : ℝ, ∀ x₀ y₀ x₁ y₁ w w' R : ℝ, |x₀| ≤ K → |y₀| ≤ K → |x₁| ≤ K → |y₁| ≤ K → |w| ≤ K →
      |w'| ≤ K → x₁ * y₁ ≤ -a → 0 ≤ R →
        (x₀ + R * x₁) * (y₀ + R * y₁ + w) + w' * (y₀ + R * y₁) ≤ D - R := by
  refine ⟨3 * K ^ 2 + (4 * K ^ 2 + 1) ^ 2 / (4 * a), fun x₀ y₀ x₁ y₁ w w' R h₀ k₀ h₁ k₁ hw hw' h hR
    => ?_⟩
  have hK : 0 ≤ K := (abs_nonneg _).trans h₀
  have key {x y : ℝ} (hx : |x| ≤ K) (hy : |y| ≤ K) : x * y ≤ K ^ 2 := by
    rw [sq]
    exact (le_abs_self _).trans ((abs_mul x y).trans_le (mul_le_mul hx hy (abs_nonneg _) hK))
  have e₁ := key h₀ k₀
  have e₂ := mul_le_mul_of_nonneg_left (key h₀ k₁) hR
  have e₃ := mul_le_mul_of_nonneg_left (key h₁ k₀) hR
  have e₄ := key h₀ hw
  have e₅ := mul_le_mul_of_nonneg_left (key h₁ hw) hR
  have e₆ := key hw' k₀
  have e₇ := mul_le_mul_of_nonneg_left (key hw' k₁) hR
  have e₈ := mul_le_mul_of_nonneg_left h (sq_nonneg R)
  have e₉ : (4 * K ^ 2 + 1) * R - a * R ^ 2 ≤ (4 * K ^ 2 + 1) ^ 2 / (4 * a) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [sq_nonneg (2 * a * R - (4 * K ^ 2 + 1))]
  linarith

/-- A Gaussian decays between two rays that go up to the left. -/
theorem exists_norm_exp_sub_le (ω p q : ℂ) {u v : ℂ} (hu : u.re < 0) (hu' : 0 < u.im)
    (hv : v.re < 0) (hv' : 0 < v.im) : ∃ D : ℝ, ∀ R θ : ℝ, 0 ≤ R → 0 ≤ θ → θ ≤ 1 → ∀ z,
      z = p + θ * (q - p) + R * (u + θ * (v - u)) →
        ‖exp (2 * π * ω * z - π * I * z ^ 2)‖ ≤ D * Real.exp (-(2 * π) * R) := by
  set a := min (-u.re) (-v.re) with ha
  set a' := min u.im v.im with ha'
  have h₁ : 0 < a := lt_min (neg_pos.2 hu) (neg_pos.2 hv)
  have h₂ : 0 < a' := lt_min hu' hv'
  set K := ‖p‖ + ‖q - p‖ + ‖u‖ + ‖v - u‖ + ‖ω‖ with hK
  obtain ⟨D, hD⟩ := exists_gaussian_le (K := K) (mul_pos h₁ h₂)
  refine ⟨Real.exp (2 * π * D), fun R θ hR h0 h1 z hz => ?_⟩
  have hn (p q : ℂ) : ‖p + θ * q‖ ≤ ‖p‖ + ‖q‖ := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul, norm_real, Real.norm_of_nonneg h0]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  have k₁ : ‖p + θ * (q - p)‖ ≤ K := (hn _ _).trans (by
    rw [hK]
    linarith [norm_nonneg u, norm_nonneg (v - u), norm_nonneg ω])
  have k₂ : ‖u + θ * (v - u)‖ ≤ K := (hn _ _).trans (by
    rw [hK]
    linarith [norm_nonneg p, norm_nonneg (q - p), norm_nonneg ω])
  have k₃ : ‖ω‖ ≤ K := by
    rw [hK]
    linarith [norm_nonneg u, norm_nonneg (v - u), norm_nonneg p, norm_nonneg (q - p)]
  have e₁ : (u + θ * (v - u)).re ≤ -a := by
    rw [add_re, re_ofReal_mul, sub_re]
    nlinarith [min_le_left (-u.re) (-v.re), min_le_right (-u.re) (-v.re)]
  have e₂ : a' ≤ (u + θ * (v - u)).im := by
    rw [add_im, im_ofReal_mul, sub_im]
    nlinarith [min_le_left u.im v.im, min_le_right u.im v.im]
  have := hD _ _ _ _ ω.re (-ω.im) R ((abs_re_le_norm _).trans k₁) ((abs_im_le_norm _).trans k₁)
    ((abs_re_le_norm _).trans k₂) ((abs_im_le_norm _).trans k₂) ((abs_re_le_norm _).trans k₃)
    (by rw [abs_neg]; exact (abs_im_le_norm _).trans k₃) (by nlinarith) hR
  have hre : z.re = (p + θ * (q - p)).re + R * (u + θ * (v - u)).re := by
    rw [hz, add_re, re_ofReal_mul]
  have him : z.im = (p + θ * (q - p)).im + R * (u + θ * (v - u)).im := by
    rw [hz, add_im, im_ofReal_mul]
  rw [← hre, ← him] at this
  rw [norm_exp_sub, ← Real.exp_add]
  refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left (by linarith) Real.two_pi_pos.le).trans_eq
    (by ring : 2 * π * (D - R) = _))

/-- A Gaussian decays between two rays that go up to the right. -/
theorem exists_norm_exp_add_le (ω p q : ℂ) {u v : ℂ} (hu : 0 < u.re) (hu' : 0 < u.im)
    (hv : 0 < v.re) (hv' : 0 < v.im) : ∃ D : ℝ, ∀ R θ : ℝ, 0 ≤ R → 0 ≤ θ → θ ≤ 1 → ∀ z,
      z = p + θ * (q - p) + R * (u + θ * (v - u)) →
        ‖exp (2 * π * ω * z + π * I * z ^ 2)‖ ≤ D * Real.exp (-(2 * π) * R) := by
  have hr (z : ℂ) : (-(starRingEnd ℂ) z).re = -z.re ∧ (-(starRingEnd ℂ) z).im = z.im := by simp
  obtain ⟨D, hD⟩ := exists_norm_exp_sub_le (-(starRingEnd ℂ) ω) (-(starRingEnd ℂ) p)
    (-(starRingEnd ℂ) q) (u := -(starRingEnd ℂ) u) (v := -(starRingEnd ℂ) v)
    (by rw [(hr u).1]; linarith) (by rwa [(hr u).2]) (by rw [(hr v).1]; linarith)
    (by rwa [(hr v).2])
  refine ⟨D, fun R θ hR h0 h1 z hz => ?_⟩
  have := hD R θ hR h0 h1 (-(starRingEnd ℂ) z) (by
    rw [hz]
    simp only [map_add, map_mul, map_sub, conj_ofReal]
    ring)
  rw [norm_exp_sub, (hr z).1, (hr z).2, (hr ω).1, (hr ω).2] at this
  rwa [norm_exp_add]

variable {b : ℂ} {ε δ : ℝ} {k k' : ℤ}

/-- The coordinates of a point with respect to `i b` and `i / b`, up to factors: the first one for
`c = -1` and the second one for `c = 1`. -/
def coordinate (b : ℂ) (c : ℝ) : ℂ →ₗ[ℝ] ℝ :=
  b.re⁻¹ • imLm + (c * b.im⁻¹) • reLm

theorem coordinate_apply (b : ℂ) (c : ℝ) (x : ℂ) :
    coordinate b c x = x.im / b.re + c * (x.re / b.im) := by
  simp [coordinate]
  ring

theorem coordinate_add_mul (b : ℂ) (c : ℝ) (x y : ℂ) (R : ℝ) :
    coordinate b c (x + R * y) = coordinate b c x + R * coordinate b c y := by
  rw [← real_smul, map_add, map_smul, smul_eq_mul]

/-- The coordinates of the points between two rays. -/
theorem coordinate_between (b : ℂ) (c : ℝ) (x x' y y' : ℂ) (R θ : ℝ) :
    coordinate b c (x + θ * (x' - x) + R * (y + θ * (y' - y))) =
      (1 - θ) * (coordinate b c x + R * coordinate b c y) +
        θ * (coordinate b c x' + R * coordinate b c y') := by
  rw [coordinate_add_mul, coordinate_add_mul, coordinate_add_mul, map_sub, map_sub]
  ring

/-- A point in coordinates. -/
theorem eq_point (hb : 0 < b.re) (him : 0 < b.im) (x : ℂ) :
    x = I * ((coordinate b (-1) x / 2 : ℝ) * b +
      (normSq b * coordinate b 1 x / 2 : ℝ) * b⁻¹) := by
  have hn : 0 < normSq b := normSq_pos.2 (ne_zero_of_re_pos hb)
  refine Complex.ext ?_ ?_
  · rw [point_re, coordinate_apply, coordinate_apply]
    field_simp
    ring
  · rw [point_im, coordinate_apply, coordinate_apply]
    field_simp
    ring

/-- The coordinates of a point given by them. -/
theorem coordinate_point (hb : 0 < b.re) (him : 0 < b.im) (s r : ℝ) :
    coordinate b (-1) (I * (s * b + r * b⁻¹)) = 2 * s ∧
      coordinate b 1 (I * (s * b + r * b⁻¹)) = 2 * r / normSq b := by
  have hn : 0 < normSq b := normSq_pos.2 (ne_zero_of_re_pos hb)
  rw [coordinate_apply, coordinate_apply, point_re, point_im]
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- The coordinates on the imaginary axis. -/
theorem coordinate_mul_I (b : ℂ) (c ε : ℝ) : coordinate b c (ε * I) = ε / b.re := by
  simp [coordinate_apply]

/-- The coordinates of the directions of a line with turned up ends. -/
theorem coordinate_direction (b : ℂ) (c a δ : ℝ) :
    coordinate b c (a + δ * I) = δ / b.re + c * (a / b.im) := by
  simp [coordinate_apply]

/-- The integrand decays to the left of its poles. -/
theorem exists_norm_lineIntegrand_le_left (hb : 0 < b.re) (him : 0 < b.im) (k k' : ℤ) (hε : 0 < ε)
    (hε' : normSq b * ε < b.re) (hδ : 0 < δ) (hδ' : δ / b.re ≤ 1 / b.im) (M M' : ℕ) :
    ∃ C : ℝ, ∀ R θ : ℝ, 0 ≤ R → 0 ≤ θ → θ ≤ 1 →
      ‖lineIntegrand b (pair k 0) (pair k' 0) (ε * I +
        θ * (I * ((-M : ℝ) * b + (-M' : ℝ) * b⁻¹) - ε * I) +
          R * ((-1 : ℝ) + δ * I + θ * (I * b - ((-1 : ℝ) + δ * I))))‖ ≤
        C * Real.exp (-(2 * π) * R) := by
  have hn : 0 < normSq b := normSq_pos.2 (ne_zero_of_re_pos hb)
  have hr : normSq b * (ε / b.re) / 2 < 1 / 2 := by
    rw [div_lt_div_iff_of_pos_right two_pos, mul_div_assoc', div_lt_one hb]
    exact hε'
  obtain ⟨C, hC⟩ := exists_norm_lineIntegrand_le_sub hb him (l := pair k 0) (m := pair k' 0) hr
    (by simpa using hr) (-M)
  obtain ⟨D, hD⟩ := exists_norm_exp_sub_le (frequency b (pair k 0 false) (pair k' 0 false))
    (ε * I) (I * ((-M : ℝ) * b + (-M' : ℝ) * b⁻¹)) (u := (-1 : ℝ) + δ * I) (v := I * b) (by simp)
    (by simpa) (by simpa) (by simpa)
  refine ⟨|C| * D, fun R θ hR h0 h1 => ?_⟩
  have hp := coordinate_point hb him (-M) (-M')
  have hv := coordinate_point hb him 1 0
  simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero, mul_one, mul_zero,
    zero_div] at hv
  have h₁ := coordinate_between b (-1) (ε * I) (I * ((-M : ℝ) * b + (-M' : ℝ) * b⁻¹))
    ((-1 : ℝ) + δ * I) (I * b) R θ
  have h₂ := coordinate_between b 1 (ε * I) (I * ((-M : ℝ) * b + (-M' : ℝ) * b⁻¹))
    ((-1 : ℝ) + δ * I) (I * b) R θ
  rw [coordinate_mul_I, coordinate_direction, hp.1, hv.1] at h₁
  rw [coordinate_mul_I, coordinate_direction, hp.2, hv.2, mul_zero, add_zero] at h₂
  refine (hC _ _ ?_ ?_ _ (eq_point hb him _)).trans ?_
  · have e₁ : 0 ≤ (1 - θ) * (ε / b.re + R * (δ / b.re + -1 * (-1 / b.im))) := by
      have : 0 ≤ -1 * (-1 / b.im) := by rw [neg_div, neg_mul_neg, one_mul]; positivity
      exact mul_nonneg (sub_nonneg.2 h1) (by positivity)
    have e₂ : (M : ℝ) * θ ≤ M := mul_le_of_le_one_right M.cast_nonneg h1
    have e₃ : 0 ≤ θ * R := mul_nonneg h0 hR
    linarith
  · have e₁ : (1 - θ) * (R * (δ / b.re + 1 * (-1 / b.im))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h1)
        (mul_nonpos_of_nonneg_of_nonpos hR (by rw [neg_div]; linarith))
    have e₂ : θ * (2 * -M' / normSq b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0
      (div_nonpos_of_nonpos_of_nonneg (by simp) hn.le)
    have e₃ : 0 ≤ θ * (ε / b.re) := by positivity
    gcongr
    linarith
  · rw [mul_assoc |C|]
    exact mul_le_mul (le_abs_self C) (hD R θ hR h0 h1 _ rfl) (norm_nonneg _) (abs_nonneg C)

/-- The integrand decays to the right of its poles. -/
theorem exists_norm_lineIntegrand_le_right (hb : 0 < b.re) (him : 0 < b.im) (k k' : ℤ) (hε : 0 < ε)
    (hε' : ε < b.re) (hδ : 0 < δ) (hδ' : δ / b.re ≤ 1 / b.im) (M M' : ℕ) :
    ∃ C : ℝ, ∀ R θ : ℝ, 0 ≤ R → 0 ≤ θ → θ ≤ 1 →
      ‖lineIntegrand b (pair k 0) (pair k' 0) (ε * I +
        θ * (I * ((-M : ℝ) * b + (-M' : ℝ) * b⁻¹) - ε * I) +
          R * ((1 : ℝ) + δ * I + θ * (I * b⁻¹ - ((1 : ℝ) + δ * I))))‖ ≤
        C * Real.exp (-(2 * π) * R) := by
  have hn : 0 < normSq b := normSq_pos.2 (ne_zero_of_re_pos hb)
  have hs : ε / b.re / 2 < 1 / 2 := by
    rw [div_lt_div_iff_of_pos_right two_pos, div_lt_one hb]
    exact hε'
  obtain ⟨C, hC⟩ := exists_norm_lineIntegrand_le_add hb him (l := pair k 0) (m := pair k' 0) hs
    (by simpa using hs) (-M')
  obtain ⟨D, hD⟩ := exists_norm_exp_add_le (frequency b (pair k 0 false) (pair k' 0 false) -
    frequency b (pair k 0 true) (pair k' 0 true)) (ε * I) (I * ((-M : ℝ) * b + (-M' : ℝ) * b⁻¹))
    (u := (1 : ℝ) + δ * I) (v := I * b⁻¹) (by simp) (by simpa)
    (by simpa [neg_div] using div_pos him hn) (by simpa using div_pos hb hn)
  refine ⟨|C| * D, fun R θ hR h0 h1 => ?_⟩
  have hp := coordinate_point hb him (-M) (-M')
  have hv := coordinate_point hb him 0 1
  simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, zero_add, mul_one, mul_zero] at hv
  have h₁ := coordinate_between b (-1) (ε * I) (I * ((-M : ℝ) * b + (-M' : ℝ) * b⁻¹))
    ((1 : ℝ) + δ * I) (I * b⁻¹) R θ
  have h₂ := coordinate_between b 1 (ε * I) (I * ((-M : ℝ) * b + (-M' : ℝ) * b⁻¹))
    ((1 : ℝ) + δ * I) (I * b⁻¹) R θ
  rw [coordinate_mul_I, coordinate_direction, hp.1, hv.1, mul_zero, add_zero] at h₁
  rw [coordinate_mul_I, coordinate_direction, hp.2, hv.2] at h₂
  refine (hC _ _ ?_ ?_ _ (eq_point hb him _)).trans ?_
  · have e₁ : (1 - θ) * (R * (δ / b.re + -1 * (1 / b.im))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h1)
        (mul_nonpos_of_nonneg_of_nonpos hR (by linarith))
    have e₂ : 0 ≤ (M : ℝ) * θ := by positivity
    have e₃ : 0 ≤ θ * (ε / b.re) := by positivity
    linarith
  · have e₁ : 0 ≤ (1 - θ) * (ε / b.re + R * (δ / b.re + 1 * (1 / b.im))) :=
      mul_nonneg (sub_nonneg.2 h1) (by positivity)
    have e₂ : (M' : ℝ) / normSq b * θ ≤ M' / normSq b := mul_le_of_le_one_right (by positivity) h1
    have e₃ : 0 ≤ θ * (R * (2 / normSq b)) := by positivity
    have e₄ : -(2 * (M' / normSq b)) ≤ coordinate b 1 (ε * I +
        θ * (I * ((-M : ℝ) * b + (-M' : ℝ) * b⁻¹) - ε * I) +
          R * ((1 : ℝ) + δ * I + θ * (I * b⁻¹ - ((1 : ℝ) + δ * I)))) := by
      rw [h₂]
      linear_combination e₁ + 2 * e₂ + e₃
    have e₅ := mul_le_mul_of_nonneg_left e₄ hn.le
    have e₆ : normSq b * -(2 * (M' / normSq b)) = -(2 * M') := by field_simp
    linarith
  · rw [mul_assoc |C|]
    exact mul_le_mul (le_abs_self C) (hD R θ hR h0 h1 _ rfl) (norm_nonneg _) (abs_nonneg C)

/-- **The integral over a line with turned up ends as an integral over two rays** in the directions
`i b` and `i / b`. -/
theorem integral_two_rays_lineIntegrand (hb : 0 < b.re) (him : 0 < b.im) (k k' : ℤ) (hε : 0 < ε)
    (hε₁ : ε < b.re) (hε₂ : normSq b * ε < b.re) (hδ : 0 < δ) (hδ' : δ * b.im ≤ b.re) (M M' : ℕ) :
    let f := lineIntegrand b (pair k 0) (pair k' 0)
    let p := I * ((-M : ℝ) * b + (-M' : ℝ) * b⁻¹)
    (∫ r in Ioi (0 : ℝ), f (ε * I + r * ((1 : ℝ) + δ * I)) * ((1 : ℝ) + δ * I)) -
        (∫ r in Ioi (0 : ℝ), f (ε * I + r * ((-1 : ℝ) + δ * I)) * ((-1 : ℝ) + δ * I)) =
      (∫ r in Ioi (0 : ℝ), f (p + r * (I * b⁻¹)) * (I * b⁻¹)) -
        ∫ r in Ioi (0 : ℝ), f (p + r * (I * b)) * (I * b) := by
  intro f p
  have hn : 0 < normSq b := normSq_pos.2 (ne_zero_of_re_pos hb)
  have hd : δ / b.re ≤ 1 / b.im := (div_le_div_iff₀ hb him).2 (by linarith)
  have he : 0 ≤ ε / b.re := by positivity
  obtain ⟨C, hC⟩ := exists_norm_lineIntegrand_le_left hb him k k' hε hε₂ hδ hd M M'
  obtain ⟨C', hC'⟩ := exists_norm_lineIntegrand_le_right hb him k k' hε hε₁ hδ hd M M'
  have hs : ε / b.re / 2 < 1 / 2 := by
    rw [div_lt_div_iff_of_pos_right two_pos, div_lt_one hb]
    exact hε₁
  have hr : normSq b * (ε / b.re) / 2 < 1 / 2 := by
    rw [div_lt_div_iff_of_pos_right two_pos, mul_div_assoc', div_lt_one hb]
    exact hε₂
  have d₁ : DifferentiableOn ℂ f {x | coordinate b 1 x ≤ ε / b.re} := fun x hx => by
    rw [eq_point hb him x]
    have : normSq b * coordinate b 1 x / 2 < 1 / 2 := lt_of_le_of_lt (by gcongr; exact hx) hr
    exact (differentiableAt_lineIntegrand hb him (Or.inr this)
      (Or.inr (by simpa using this))).differentiableWithinAt
  have d₂ : DifferentiableOn ℂ f {x | coordinate b (-1) x ≤ ε / b.re} := fun x hx => by
    rw [eq_point hb him x]
    have : coordinate b (-1) x / 2 < 1 / 2 := lt_of_le_of_lt (by gcongr; exact hx) hs
    exact (differentiableAt_lineIntegrand hb him (Or.inl this)
      (Or.inl (by simpa using this))).differentiableWithinAt
  have hp := coordinate_point hb him (-M) (-M')
  have hv := coordinate_point hb him 1 0
  have hv' := coordinate_point hb him 0 1
  simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero, zero_add, mul_one, mul_zero,
    zero_div] at hv hv'
  refine integral_two_rays_eq (convex_halfSpace_le (coordinate b 1).isLinear _) d₁
    (convex_halfSpace_le (coordinate b (-1)).isLinear _) d₂ Real.two_pi_pos Real.two_pi_pos
    (fun R hR => ?_) (fun R hR => ?_) (fun R hR => ?_) (fun R hR => ?_) hC hC'
  · rw [mem_ofPred_eq, coordinate_add_mul, coordinate_mul_I, coordinate_direction]
    have : R * (δ / b.re + 1 * (-1 / b.im)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hR (by rw [neg_div]; linarith)
    linarith
  · rw [mem_ofPred_eq, coordinate_add_mul, hp.2, hv.2, mul_zero, add_zero]
    exact (div_nonpos_of_nonpos_of_nonneg (by simp) hn.le).trans he
  · rw [mem_ofPred_eq, coordinate_add_mul, coordinate_mul_I, coordinate_direction]
    have : R * (δ / b.re + -1 * (1 / b.im)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hR (by linarith)
    linarith
  · rw [mem_ofPred_eq, coordinate_add_mul, hp.1, hv'.1, mul_zero, add_zero]
    exact (by simp : 2 * -(M : ℝ) ≤ 0).trans he

end Supplements.StateIntegral

namespace FurtherTheorems.StateIntegral.FigureEight

open Supplements.StateIntegral

open FigureEightDescendant (gZero gOne)

variable {b : ℂ} {k k' : ℤ}

/-- The one-dimensional integrand for the parameters `l = (k, 0)`, `m = (k', 0)`. -/
theorem lineIntegrand_pair (hb : 0 < b.re) (x : ℂ) :
    lineIntegrand b (pair k 0) (pair k' 0) x =
      exp (-(π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12)) * (faddeevPhiC b x ^ 2 *
        exp (-(π * I * 1 * x ^ 2) + 2 * π * frequency b k k' * x)) := by
  have h : frequency b (pair k 0 true) (pair k' 0 true) = 0 := by simp [frequency]
  rw [lineIntegrand_eq_mul hb, h, mul_zero, add_zero, pair_false, pair_false]
  ring_nf

/-- **The one-dimensional state integral at `(A, B) = (1, 2)`** with integer parameters. -/
theorem hasStateIntegral_one_two (hb : 0 < b.re) (hb' : 0 < (b ^ 2).im) (k k' : ℤ) :
    HasStateIntegral (fun _ _ : Unit => 1) (fun _ => 2) (fun _ => k) (fun _ => k') b
      (I / 2 * exp (π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12 + π * I * (b + b⁻¹) * (k * b - k' / b)) *
        (b⁻¹ * gZero (exp (2 * π * I * b ^ 2)) k * gOne (exp (-(2 * π * I) / b ^ 2)) k' -
          b * gOne (exp (2 * π * I * b ^ 2)) k * gZero (exp (-(2 * π * I) / b ^ 2)) k')) := by
  have him : 0 < b.im := by
    rw [pow_two, mul_im] at hb'
    by_contra! h0
    nlinarith
  have hn : 0 < normSq b := normSq_pos.2 (ne_zero_of_re_pos hb)
  obtain ⟨ε, δ, h₁, h, h₅, h₆, h₇⟩ := exists_turned_line hb (lt_min hb (div_pos hb hn))
  obtain ⟨h₂, h₃⟩ := lt_min_iff.1 h
  have hi : Integrable (turnedIntegrand 1 2 b (frequency b k k') ε δ) :=
    (integrable_turnedIntegrand_iff hb h₁.le h₅.le h₆ h₇).2 ⟨.inl (by norm_num [h₅]),
      .inl (by simpa)⟩
  have := (hasStateIntegral_unit_iff (A := 1) (B := 2) (l := k) (m := k')
    (ω := frequency b k k') rfl).2 ⟨hb, ε, δ, ⟨h₁, h₅.le, h₆, h₇⟩, hi, rfl⟩
  rw [ofReal_one] at this
  convert this using 1
  set R := b⁻¹ * gZero (exp (2 * π * I * b ^ 2)) k * gOne (exp (-(2 * π * I) / b ^ 2)) k' -
    b * gOne (exp (2 * π * I * b ^ 2)) k * gZero (exp (-(2 * π * I) / b ^ 2)) k' with hR
  have e₁ (t : ℝ) : exp (-(π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12)) *
      turnedIntegrand 1 2 b (frequency b k k') ε δ t =
        lineIntegrand b (pair k 0) (pair k' 0) (t + (ε + δ * |t|) * I) * (1 + δ * t.sign * I) := by
    rw [lineIntegrand_pair hb, turnedIntegrand, ofReal_one]
    ring
  have e₂ := integral_bent_line ((hi.const_mul _).congr (.of_forall e₁))
  rw [← integral_congr_ae (.of_forall e₁), integral_const_mul] at e₂
  have key := mul_eq_of_rays_pair hb him (k := k) (k' := k') ⟨0, fun M _ M' _ p hp => e₂.trans (by
    have := integral_two_rays_lineIntegrand hb him k k' h₁ h₂ ((lt_div_iff₀' hn).1 h₃) h₅
      (by rw [← abs_of_pos him]; exact h₆.le) M M'
    rw [show I * ((-M : ℝ) * b + (-M' : ℝ) * b⁻¹) = p by rw [hp]; push_cast; ring] at this
    simpa using this)⟩
  have hb0 : b ≠ 0 := ne_zero_of_re_pos hb
  have e : exp (-(π * I * (b ^ 2 + (b ^ 2)⁻¹ + 1) / 4)) =
      exp (-(π * I * (((b + b⁻¹) / 2) ^ 2 + 1 / 4 + (b + b⁻¹) * frequency b k k'))) *
        exp (-(π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12)) * (I * exp (π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12 +
          π * I * (b + b⁻¹) * (k * b - k' / b))) := by
    have hI (z : ℂ) : I * exp z = exp (π / 2 * I + z) := by rw [exp_add, exp_pi_div_two_mul_I]
    rw [hI, ← exp_add, ← exp_add]
    congr 1
    rw [frequency]
    field_simp
    ring
  rw [← hR, e] at key
  have h₈ := exp_ne_zero (-(π * I * (((b + b⁻¹) / 2) ^ 2 + 1 / 4 + (b + b⁻¹) * frequency b k k')))
  have h₉ := exp_ne_zero (-(π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12))
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (ofReal_ne_zero.2
    Real.pi_ne_zero)) h₈) h₉) ?_
  linear_combination -key / 4

end FurtherTheorems.StateIntegral.FigureEight

end
