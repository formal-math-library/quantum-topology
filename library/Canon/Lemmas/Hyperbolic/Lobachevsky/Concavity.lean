import Canon.Lemmas.Hyperbolic.Lobachevsky
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Concavity properties of the Lobachevsky function

The Lobachevsky function `Λ` is concave on `[0, π/2]`, where it attains its maximum at `π/6`,
and the function `(a, b) ↦ Λ a + Λ b` is concave along the segments `a + b = const ≤ π` of the
first quadrant.  The consequences collected here are elementary inequalities between values of
`Λ`, used for bounding volumes of ideal and truncated polyhedra.

## Main results

* `Hyperbolic.hasDerivAt_lobachevsky_log`: the derivative away from the multiples of `π`.
* `Hyperbolic.lobachevsky_add_le_two_mul_midpoint`: `Λ x + Λ y ≤ 2 Λ ((x + y) / 2)` for
  `0 ≤ x, y` and `x + y ≤ π`.
* `Hyperbolic.lobachevsky_add_le`: subadditivity, `Λ (x + y) ≤ Λ x + Λ y` there.
* `Hyperbolic.lobachevsky_le_pi_div_six`: `Λ x ≤ Λ (π/6)` on `[0, π/2]`.
-/

namespace Hyperbolic

open Real Set

/-- `Λ` is continuous, being a primitive of an integrable function. -/
theorem lobachevsky_continuous : Continuous lobachevsky :=
  (intervalIntegral.continuous_primitive
    (fun a b => intervalIntegrable_log_abs_two_mul_sin a b) 0).neg

/-- At a point that is no multiple of `π`, the derivative of `Λ` is `-log |2 sin|`. -/
theorem hasDerivAt_lobachevsky_log {θ : ℝ} (h : sin θ ≠ 0) :
    HasDerivAt lobachevsky (-log (2 * sin θ)) θ := by
  have hmeas : Measurable fun t : ℝ => log |2 * sin t| :=
    Real.measurable_log.comp (_root_.continuous_abs.measurable.comp
      (measurable_const.mul Real.measurable_sin))
  have hcont : ContinuousAt (fun t : ℝ => log |2 * sin t|) θ := by
    refine ContinuousAt.log ?_ (by simpa using h)
    exact (continuous_const.mul Real.continuous_sin).abs.continuousAt
  have hd := (intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_log_abs_two_mul_sin 0 θ)
    hmeas.stronglyMeasurable.stronglyMeasurableAtFilter hcont).neg
  rwa [Real.log_abs] at hd

/-- The derivative of `t ↦ log (2 sin (p + t d))` where the sine does not vanish. -/
theorem hasDerivAt_log_two_mul_sin_line {p d t : ℝ} (h : sin (p + t * d) ≠ 0) :
    HasDerivAt (fun s : ℝ => log (2 * sin (p + s * d)))
      (d * (cos (p + t * d) / sin (p + t * d))) t := by
  have hl : HasDerivAt (fun s : ℝ => p + s * d) d t := by
    simpa using ((hasDerivAt_id t).mul_const d).const_add p
  have hs : HasDerivAt (fun s : ℝ => 2 * sin (p + s * d)) (2 * (cos (p + t * d) * d)) t :=
    hl.sin.const_mul 2
  refine (hs.log (mul_ne_zero two_ne_zero h)).congr_deriv ?_
  field_simp

/-- The derivative of `Λ` along a line, where the sine does not vanish. -/
theorem hasDerivAt_lobachevsky_line {p d t : ℝ} (h : sin (p + t * d) ≠ 0) :
    HasDerivAt (fun s : ℝ => lobachevsky (p + s * d)) (-(d * log (2 * sin (p + t * d)))) t := by
  have hl : HasDerivAt (fun s : ℝ => p + s * d) d t := by
    simpa using ((hasDerivAt_id t).mul_const d).const_add p
  have h2 : HasDerivAt (lobachevsky ∘ fun s : ℝ => p + s * d)
      (-log (2 * sin (p + t * d)) * d) t :=
    HasDerivAt.comp (h := fun s : ℝ => p + s * d) t (hasDerivAt_lobachevsky_log h) hl
  rw [show -(d * log (2 * sin (p + t * d))) = -log (2 * sin (p + t * d)) * d by ring]
  exact h2

/-- A function on `[-1, 1]` with nonpositive second derivative in the interior is concave; if it
is moreover even, it is largest at `0`. -/
theorem le_apply_zero_of_even_concave {f f' f'' : ℝ → ℝ}
    (hc : ContinuousOn f (Icc (-1) 1)) (hf : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f' (f'' t) t)
    (hnonpos : ∀ t ∈ Ioo (-1 : ℝ) 1, f'' t ≤ 0) (heven : ∀ t, f (-t) = f t) :
    ConcaveOn ℝ (Icc (-1 : ℝ) 1) f ∧ ∀ t ∈ Icc (-1 : ℝ) 1, f t ≤ f 0 := by
  have hanti : AntitoneOn f' (Ioo (-1 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _) ?_ ?_ ?_
    · exact fun t ht => (hf' t ht).continuousAt.continuousWithinAt
    · rw [interior_Ioo]
      exact fun t ht => (hf' t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      exact fun t ht => (hf' t ht).deriv.trans_le (hnonpos t ht)
  have hconc : ConcaveOn ℝ (Icc (-1 : ℝ) 1) f := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _) hc ?_ ?_
    · rw [interior_Icc]
      exact fun t ht => (hf t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      exact hanti.congr fun t ht => (hf t ht).deriv.symm
  refine ⟨hconc, fun t ht => ?_⟩
  have h := hconc.2 ht (show -t ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, heven] at h
  rw [show (1 / 2 : ℝ) * t + 1 / 2 * -t = 0 by ring] at h
  linarith

/-- For `m ∈ [0, π/2]` and `|d| ≤ m` the function `t ↦ Λ (m + td) + Λ (m - td)` is concave on
`[-1, 1]` and largest at `0`. -/
theorem concaveOn_lobachevsky_pair {m d : ℝ} (hm : m ≤ π / 2) (hd : |d| ≤ m) :
    ConcaveOn ℝ (Icc (-1 : ℝ) 1) (fun t => lobachevsky (m + t * d) + lobachevsky (m + t * -d)) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1,
        lobachevsky (m + t * d) + lobachevsky (m + t * -d) ≤ lobachevsky m + lobachevsky m := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp only [neg_zero, mul_zero, add_zero]
    exact ⟨concaveOn_const _ (convex_Icc _ _), fun t _ => le_rfl⟩
  have hmem : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ e : ℝ, |e| ≤ m → e ≠ 0 → 0 < sin (m + t * e) := by
    intro t ht e he he0
    have h1 : |t * e| < m := by
      rw [abs_mul]
      calc |t| * |e| < 1 * |e| :=
            mul_lt_mul_of_pos_right (abs_lt.2 ⟨ht.1, ht.2⟩) (abs_pos.2 he0)
        _ ≤ m := by rwa [one_mul]
    obtain ⟨h2, h3⟩ := abs_lt.1 h1
    exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hd' : |(-d)| ≤ m := by rwa [abs_neg]
  have key := le_apply_zero_of_even_concave
    (f := fun t => lobachevsky (m + t * d) + lobachevsky (m + t * -d))
    (f' := fun t => -(d * log (2 * sin (m + t * d))) + -(-d * log (2 * sin (m + t * -d))))
    (f'' := fun t => -(d * (d * (cos (m + t * d) / sin (m + t * d)))) +
      -(-d * (-d * (cos (m + t * -d) / sin (m + t * -d))))) ?_ ?_ ?_ ?_ ?_
  · simpa using key
  · exact ((lobachevsky_continuous.comp (by fun_prop)).add
      (lobachevsky_continuous.comp (by fun_prop))).continuousOn
  · intro t ht
    exact (hasDerivAt_lobachevsky_line (hmem t ht d hd hd0).ne').add
      (hasDerivAt_lobachevsky_line (hmem t ht (-d) hd' (neg_ne_zero.2 hd0)).ne')
  · intro t ht
    exact (((hasDerivAt_log_two_mul_sin_line (hmem t ht d hd hd0).ne').const_mul d).neg).add
      (((hasDerivAt_log_two_mul_sin_line
        (hmem t ht (-d) hd' (neg_ne_zero.2 hd0)).ne').const_mul (-d)).neg)
  · intro t ht
    have hp := hmem t ht d hd hd0
    have hq := hmem t ht (-d) hd' (neg_ne_zero.2 hd0)
    have hm0 : 0 ≤ m := (abs_nonneg d).trans hd
    have hs : 0 ≤ sin (2 * m) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have e : cos (m + t * d) / sin (m + t * d) + cos (m + t * -d) / sin (m + t * -d) =
        sin (2 * m) / (sin (m + t * d) * sin (m + t * -d)) := by
      have e' : sin (2 * m) = sin (m + t * d) * cos (m + t * -d) +
          cos (m + t * d) * sin (m + t * -d) := by
        rw [← sin_add]; ring_nf
      rw [e', div_add_div _ _ hp.ne' hq.ne']
      ring
    have h2 : 0 ≤ sin (2 * m) / (sin (m + t * d) * sin (m + t * -d)) := by positivity
    have h3 := mul_nonneg (mul_self_nonneg d) (e ▸ h2)
    nlinarith
  · intro t
    simp only [neg_mul, mul_neg, neg_neg]
    ring

/-- Midpoint concavity: `Λ x + Λ y ≤ 2 Λ ((x + y) / 2)` for `0 ≤ x, y` and `x + y ≤ π`. -/
theorem lobachevsky_add_le_two_mul_midpoint {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x + y ≤ π) :
    lobachevsky x + lobachevsky y ≤ 2 * lobachevsky ((x + y) / 2) := by
  have hd : |(x - y) / 2| ≤ (x + y) / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have h1 := (concaveOn_lobachevsky_pair (by linarith) hd).2 1 ⟨by norm_num, le_rfl⟩
  rw [show (x + y) / 2 + 1 * ((x - y) / 2) = x by ring,
    show (x + y) / 2 + 1 * -((x - y) / 2) = y by ring] at h1
  linarith

/-- Subadditivity: `Λ (x + y) ≤ Λ x + Λ y` for `0 ≤ x, y` and `x + y ≤ π`. -/
theorem lobachevsky_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y ≤ π) :
    lobachevsky (x + y) ≤ lobachevsky x + lobachevsky y := by
  rcases eq_or_lt_of_le (add_nonneg hx hy) with h0 | h0
  · obtain rfl : x = 0 := by linarith
    obtain rfl : y = 0 := by linarith
    simp [lobachevsky_zero]
  set m : ℝ := (x + y) / 2 with hm
  have hd : |m| ≤ m := (abs_of_pos (by positivity)).le
  obtain ⟨hconc, -⟩ := concaveOn_lobachevsky_pair (d := m) (by linarith) hd
  -- the point of the segment from `(x + y, 0)` to `(0, x + y)` at parameter `(x - y) / (x + y)`
  have hk := hconc.2 (show (1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)
    (show (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)
    (show 0 ≤ x / (x + y) by positivity) (show 0 ≤ y / (x + y) by positivity)
    (by field_simp)
  have e : x / (x + y) * 1 + y / (x + y) * -1 = (x - y) / (x + y) := by ring
  have e1 : m + (x - y) / (x + y) * m = x := by
    rw [hm]; field_simp; ring
  have e2 : m + (x - y) / (x + y) * -m = y := by
    rw [hm]; field_simp; ring
  simp only [smul_eq_mul, e, e1, e2] at hk
  rw [show m + 1 * m = x + y by ring, show m + 1 * -m = 0 by ring,
    show m + -1 * m = 0 by ring, show m + -1 * -m = x + y by ring, lobachevsky_zero] at hk
  have e3 : x / (x + y) + y / (x + y) = 1 := by field_simp
  linear_combination hk + (-lobachevsky (x + y)) * e3

/-- Reflection: `Λ (π - x) = -Λ x`. -/
theorem lobachevsky_pi_sub (x : ℝ) : lobachevsky (π - x) = -lobachevsky x := by
  rw [show π - x = -x + π by ring, lobachevsky_add_pi, lobachevsky_neg]

/-- `Λ x ≥ 0` on `[0, π/2]`. -/
theorem lobachevsky_nonneg {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π / 2) : 0 ≤ lobachevsky x := by
  have h' := lobachevsky_add_le (show (0 : ℝ) ≤ π / 2 - x by linarith)
    (show (0 : ℝ) ≤ π / 2 - x by linarith) (by linarith)
  have h2 := lobachevsky_two_mul (π / 2 - x)
  rw [show π / 2 - x + π / 2 = π - x by ring, lobachevsky_pi_sub] at h2
  rw [show π / 2 - x + (π / 2 - x) = 2 * (π / 2 - x) by ring] at h'
  linarith

/-- `2 Λ x - Λ (2x) = 2 Λ (π/2 - x)`, the duplication formula in reflected form. -/
theorem two_mul_lobachevsky_sub_two_mul (x : ℝ) :
    2 * lobachevsky x - lobachevsky (2 * x) = 2 * lobachevsky (π / 2 - x) := by
  have h2 := lobachevsky_two_mul x
  rw [show x + π / 2 = π - (π / 2 - x) by ring, lobachevsky_pi_sub] at h2
  linarith

/-- `log (2 sin t)` has the sign of `t - π/6` on `(0, π/2]`. -/
theorem log_two_mul_sin_nonpos_of_le {t : ℝ} (h0 : 0 < t) (h : t ≤ π / 6) :
    log (2 * sin t) ≤ 0 := by
  have hs : sin t ≤ 1 / 2 := by
    rw [← sin_pi_div_six]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos]) h
  exact log_nonpos (by linarith [sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])])
    (by linarith)

/-- `log (2 sin t) ≥ 0` on `[π/6, π/2]`. -/
theorem log_two_mul_sin_nonneg_of_ge {t : ℝ} (h : π / 6 ≤ t) (h' : t ≤ π / 2) :
    0 ≤ log (2 * sin t) := by
  have hs : 1 / 2 ≤ sin t := by
    rw [← sin_pi_div_six]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h' h
  exact log_nonneg (by linarith)

/-- `Λ` decreases on `[π/6, π/2]`. -/
theorem antitoneOn_lobachevsky : AntitoneOn lobachevsky (Icc (π / 6) (π / 2)) := by
  have hpi := pi_pos
  have hder : ∀ t ∈ Ioo (π / 6) (π / 2),
      HasDerivAt lobachevsky (-log (2 * sin t)) t := fun t ht =>
    hasDerivAt_lobachevsky_log
      (sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])).ne'
  refine antitoneOn_of_deriv_nonpos (convex_Icc (π / 6) (π / 2))
    lobachevsky_continuous.continuousOn ?_ ?_
  · rw [interior_Icc]
    exact fun t ht => (hder t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [(hder t ht).deriv]
    linarith [log_two_mul_sin_nonneg_of_ge ht.1.le ht.2.le]

/-- `Λ` increases on `[0, π/6]`. -/
theorem monotoneOn_lobachevsky : MonotoneOn lobachevsky (Icc 0 (π / 6)) := by
  have hpi := pi_pos
  have hder : ∀ t ∈ Ioo (0 : ℝ) (π / 6),
      HasDerivAt lobachevsky (-log (2 * sin t)) t := fun t ht =>
    hasDerivAt_lobachevsky_log (sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])).ne'
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (π / 6)) lobachevsky_continuous.continuousOn
    ?_ ?_
  · rw [interior_Icc]
    exact fun t ht => (hder t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [(hder t ht).deriv]
    linarith [log_two_mul_sin_nonpos_of_le ht.1 ht.2.le]

/-- `Λ` attains its maximum on `[0, π/2]` at `π/6`. -/
theorem lobachevsky_le_pi_div_six {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π / 2) :
    lobachevsky x ≤ lobachevsky (π / 6) := by
  have hpi := pi_pos
  rcases le_total x (π / 6) with h | h
  · exact monotoneOn_lobachevsky ⟨hx, h⟩ ⟨by linarith, le_rfl⟩ h
  · exact antitoneOn_lobachevsky ⟨le_rfl, by linarith⟩ ⟨h, hx'⟩ h

/-- The function `x ↦ 2 Λ x - Λ (2x) / 2` increases on `[0, π/4]`. -/
theorem two_mul_lobachevsky_sub_half_le {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π / 4) :
    2 * lobachevsky x - lobachevsky (2 * x) / 2 ≤ 2 * lobachevsky (π / 4) := by
  have hpi := pi_pos
  have hder : ∀ t ∈ Ioo (0 : ℝ) (π / 4),
      HasDerivAt (fun s => 2 * lobachevsky s - lobachevsky (2 * s) / 2)
        (log (cos t / sin t)) t := by
    intro t ht
    have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])
    have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hs2 : 0 < sin (2 * t) := sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
    have hl : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    refine ((hasDerivAt_lobachevsky_log hs.ne').const_mul 2 |>.sub
      (((hasDerivAt_lobachevsky_log hs2.ne').comp t hl).div_const 2)).congr_deriv ?_
    rw [sin_two_mul, log_div hc.ne' hs.ne', log_mul two_ne_zero hs.ne',
      show 2 * (2 * sin t * cos t) = 2 * 2 * sin t * cos t by ring,
      log_mul (by positivity) hc.ne', log_mul (by norm_num) hs.ne',
      log_mul two_ne_zero two_ne_zero]
    ring
  have h := monotoneOn_of_deriv_nonneg (convex_Icc 0 (π / 4))
    ((continuous_const.mul lobachevsky_continuous).sub
      ((lobachevsky_continuous.comp (continuous_const.mul continuous_id)).div_const 2)).continuousOn
    (f := fun s => 2 * lobachevsky s - lobachevsky (2 * s) / 2) ?_ ?_
  · have := h ⟨hx, hx'⟩ ⟨by linarith, le_rfl⟩ hx'
    simp only [show 2 * (π / 4) = π / 2 by ring, lobachevsky_pi_div_two] at this
    linarith
  · rw [interior_Icc]
    exact fun t ht => (hder t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [(hder t ht).deriv]
    have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])
    refine log_nonneg ((one_le_div hs).2 ?_)
    rw [← sin_pi_div_two_sub t]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.1]) (by linarith [ht.1])
      (by linarith [ht.2])

/-- `Λ (π/6) < 0.5075`. -/
theorem lobachevsky_pi_div_six_lt : lobachevsky (π / 6) < 0.5075 := by
  rw [lobachevsky_pi_div_six]
  linarith [lobachevsky_pi_div_three_bounds.2]

/-- `Λ (π/4) > 0.43`. -/
theorem lt_lobachevsky_pi_div_four : 0.43 < lobachevsky (π / 4) := by
  have hpi := pi_gt_d2
  have hpi' := pi_lt_d2
  have h1 : π / 4 ≤ 1 := by linarith
  have h0 : 0 < π / 4 := by positivity
  obtain ⟨hlo, -⟩ := lobachevsky_bounds h0 h1
  have hlog : log (2 * (π / 4)) ≤ 0.4807 := by
    rw [log_mul two_ne_zero h0.ne']
    linarith [log_le_sub_one_of_pos h0, log_two_lt_d9]
  have h3 : (0.785 : ℝ) ^ 3 ≤ (π / 4) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have h7 : (π / 4) ^ 7 ≤ 1 := pow_le_one₀ h0.le h1
  have h5 : 0 ≤ (π / 4) ^ 5 := by positivity
  have hm : 0.785 * (1 - 0.4807) ≤ π / 4 * (1 - log (2 * (π / 4))) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) h0.le
  norm_num at h3 hm
  linarith

end Hyperbolic
