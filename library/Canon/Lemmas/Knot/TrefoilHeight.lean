/-
The height of the trefoil curve lying on its side.
-/
import Canon.Lemmas.Analysis.NondegenerateCritical
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The trefoil curve lying on its side has two maxima

The second coordinate of the trefoil curve `t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)`
is the function `t ↦ (2 + cos 3t) sin 2t`.  After a quarter turn about the first coordinate axis
it is the height along the curve.  This file shows that this function has only non-degenerate
critical points and, in each period, exactly two local maxima.

The derivative of the function at `t` is the value at `cos t` of the quintic polynomial
`40 c⁵ - 50 c³ + 8 c² + 12 c - 4`, which has exactly two roots in `[-1, 1]`, both simple: one in
`(-7/10, -3/10)` and one in `(4/5, 1)`.

## Main results

* `Knot.TrefoilHeight.deriv_deriv_height_ne_zero`: every critical point is non-degenerate.
* `Knot.TrefoilHeight.exists_isLocalMax_height_iff`: there are two parameters, with different
  cosines, such that the local maxima are exactly their translates by multiples of `2π`.
-/

open Real Set

namespace Knot

namespace TrefoilHeight

/-- The second coordinate of the trefoil curve: `t ↦ (2 + cos 3t) sin 2t`. -/
noncomputable def height (t : ℝ) : ℝ := (2 + cos (3 * t)) * sin (2 * t)

/-- The quintic polynomial `40 c⁵ - 50 c³ + 8 c² + 12 c - 4`, whose value at `cos t` is the
derivative of `height` at `t`. -/
def quintic (c : ℝ) : ℝ := 40 * c ^ 5 - 50 * c ^ 3 + 8 * c ^ 2 + 12 * c - 4

/-- The derivative `200 c⁴ - 150 c² + 16 c + 12` of the quintic polynomial. -/
def quinticDeriv (c : ℝ) : ℝ := 200 * c ^ 4 - 150 * c ^ 2 + 16 * c + 12

/-- The function `height` is periodic of period `2π`. -/
theorem periodic_height : Function.Periodic height (2 * π) := by
  intro t
  have h3 : 3 * (t + 2 * π) = 3 * t + (3 : ℕ) * (2 * π) := by push_cast; ring
  have h2 : 2 * (t + 2 * π) = 2 * t + (2 : ℕ) * (2 * π) := by push_cast; ring
  rw [height, height, h3, h2, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]

/-- The function `height` is odd. -/
theorem height_neg (t : ℝ) : height (-t) = -height t := by
  rw [height, height, mul_neg, mul_neg, cos_neg, sin_neg]
  ring

/-- The derivative of `height` at `t` is the value of the quintic polynomial at `cos t`. -/
theorem hasDerivAt_height (t : ℝ) : HasDerivAt height (quintic (cos t)) t := by
  have h3 : HasDerivAt (fun s : ℝ => 3 * s) 3 t := by
    simpa using (hasDerivAt_id t).const_mul (3 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have hc : HasDerivAt (fun s : ℝ => cos (3 * s)) (-sin (3 * t) * 3) t :=
    (hasDerivAt_cos (3 * t)).comp t h3
  have hs : HasDerivAt (fun s : ℝ => sin (2 * s)) (cos (2 * t) * 2) t :=
    (hasDerivAt_sin (2 * t)).comp t h2
  have h : HasDerivAt (fun s : ℝ => (2 + cos (3 * s)) * sin (2 * s))
      (-sin (3 * t) * 3 * sin (2 * t) + (2 + cos (3 * t)) * (cos (2 * t) * 2)) t :=
    (hc.const_add 2).mul hs
  have key : quintic (cos t) =
      -sin (3 * t) * 3 * sin (2 * t) + (2 + cos (3 * t)) * (cos (2 * t) * 2) := by
    rw [quintic, cos_three_mul, sin_three_mul, sin_two_mul, cos_two_mul]
    linear_combination
      (-(24 * cos t * sin t ^ 2 + 6 * cos t - 24 * cos t ^ 3)) * sin_sq_add_cos_sq t
  rw [key]
  exact h

/-- The derivative of `height` is the quintic polynomial in the cosine. -/
theorem deriv_height : deriv height = fun t => quintic (cos t) :=
  funext fun t => (hasDerivAt_height t).deriv

/-- The derivative of the quintic polynomial. -/
theorem hasDerivAt_quintic (c : ℝ) : HasDerivAt quintic (quinticDeriv c) c := by
  have h : HasDerivAt (fun c : ℝ => 40 * c ^ 5 - 50 * c ^ 3 + 8 * c ^ 2 + 12 * c - 4)
      (40 * (5 * c ^ 4) - 50 * (3 * c ^ 2) + 8 * (2 * c ^ 1) + 12 * 1) c := by
    have h5 : HasDerivAt (fun c : ℝ => c ^ 5) (5 * c ^ 4) c := by simpa using hasDerivAt_pow 5 c
    have h3 : HasDerivAt (fun c : ℝ => c ^ 3) (3 * c ^ 2) c := by simpa using hasDerivAt_pow 3 c
    have h2 : HasDerivAt (fun c : ℝ => c ^ 2) (2 * c ^ 1) c := by simpa using hasDerivAt_pow 2 c
    exact ((((h5.const_mul (40 : ℝ)).sub (h3.const_mul (50 : ℝ))).add
      (h2.const_mul (8 : ℝ))).add ((hasDerivAt_id c).const_mul (12 : ℝ))).sub_const 4
  have key : quinticDeriv c = 40 * (5 * c ^ 4) - 50 * (3 * c ^ 2) + 8 * (2 * c ^ 1) + 12 * 1 := by
    rw [quinticDeriv]
    ring
  rw [key]
  exact h

/-- The second derivative of `height` at `t` is `-(200 c⁴ - 150 c² + 16 c + 12) sin t` with
`c = cos t`. -/
theorem hasDerivAt_deriv_height (t : ℝ) :
    HasDerivAt (deriv height) (-(quinticDeriv (cos t) * sin t)) t := by
  have h : HasDerivAt (fun t => quintic (cos t)) (quinticDeriv (cos t) * -sin t) t :=
    (hasDerivAt_quintic (cos t)).comp t (hasDerivAt_cos t)
  rw [deriv_height, ← mul_neg]
  exact h

/-- The function `height` is smooth. -/
theorem contDiff_height {n : WithTop ℕ∞} : ContDiff ℝ n height := by
  unfold height
  fun_prop

/-- Auxiliary products used to bound the quintic polynomial on an interval. -/
theorem interval_aux {a b c : ℝ} (h₁ : a ≤ c) (h₂ : c ≤ b) :
    0 ≤ (c - a) * (b - c) ∧ 0 ≤ (c - a) * (b - c) * c ^ 2 ∧ 0 ≤ (c - a) ^ 2 * (b - c)
      ∧ 0 ≤ (c - a) * (b - c) ^ 2 :=
  ⟨mul_nonneg (sub_nonneg.2 h₁) (sub_nonneg.2 h₂),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h₁) (sub_nonneg.2 h₂)) (sq_nonneg c),
    mul_nonneg (sq_nonneg _) (sub_nonneg.2 h₂), mul_nonneg (sub_nonneg.2 h₁) (sq_nonneg _)⟩

/-- The quintic polynomial is positive on `[-1, -7/10]`. -/
theorem quintic_pos {c : ℝ} (h₁ : -1 ≤ c) (h₂ : c ≤ -7 / 10) : 0 < quintic c := by
  unfold quintic
  obtain ⟨e1, e2, e3, e4⟩ := interval_aux h₁ h₂
  nlinarith [sq_nonneg c, sq_nonneg (c ^ 2), sq_nonneg (c + 1)]

/-- The derivative of the quintic polynomial is negative on `[-7/10, -3/10]`. -/
theorem quinticDeriv_neg {c : ℝ} (h₁ : -7 / 10 ≤ c) (h₂ : c ≤ -3 / 10) : quinticDeriv c < 0 := by
  unfold quinticDeriv
  obtain ⟨e1, e2, e3, e4⟩ := interval_aux h₁ h₂
  nlinarith [sq_nonneg c, sq_nonneg (c ^ 2)]

/-- The quintic polynomial is negative on `[-3/10, 4/5]`. -/
theorem quintic_neg {c : ℝ} (h₁ : -3 / 10 ≤ c) (h₂ : c ≤ 4 / 5) : quintic c < 0 := by
  unfold quintic
  rcases le_total c 0 with h | h
  · obtain ⟨e1, e2, e3, e4⟩ := interval_aux h₁ h
    nlinarith [sq_nonneg c, sq_nonneg (c ^ 2)]
  rcases le_total c (1 / 5) with h' | h'
  · obtain ⟨e1, e2, e3, e4⟩ := interval_aux h h'
    nlinarith [sq_nonneg c, sq_nonneg (c ^ 2)]
  rcases le_total c (2 / 5) with h'' | h''
  · obtain ⟨e1, e2, e3, e4⟩ := interval_aux h' h''
    nlinarith [sq_nonneg c, sq_nonneg (c ^ 2)]
  rcases le_total c (3 / 5) with h₃ | h₃
  · obtain ⟨e1, e2, e3, e4⟩ := interval_aux h'' h₃
    nlinarith [sq_nonneg c, sq_nonneg (c ^ 2)]
  · obtain ⟨e1, e2, e3, e4⟩ := interval_aux h₃ h₂
    nlinarith [sq_nonneg c, sq_nonneg (c ^ 2)]

/-- The derivative of the quintic polynomial is positive on `[4/5, 1]`. -/
theorem quinticDeriv_pos {c : ℝ} (h₁ : 4 / 5 ≤ c) (h₂ : c ≤ 1) : 0 < quinticDeriv c := by
  unfold quinticDeriv
  obtain ⟨e1, e2, e3, e4⟩ := interval_aux h₁ h₂
  nlinarith [sq_nonneg c, sq_nonneg (c ^ 2)]

/-- The quintic polynomial is continuous. -/
theorem continuous_quintic : Continuous quintic := by
  unfold quintic
  fun_prop

/-- The quintic polynomial is strictly decreasing on `[-7/10, -3/10]`. -/
theorem strictAntiOn_quintic : StrictAntiOn quintic (Icc (-7 / 10) (-3 / 10)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_quintic.continuousOn fun c hc => ?_
  rw [interior_Icc] at hc
  rw [(hasDerivAt_quintic c).deriv]
  exact quinticDeriv_neg hc.1.le hc.2.le

/-- The quintic polynomial is strictly increasing on `[4/5, 1]`. -/
theorem strictMonoOn_quintic : StrictMonoOn quintic (Icc (4 / 5) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous_quintic.continuousOn fun c hc => ?_
  rw [interior_Icc] at hc
  rw [(hasDerivAt_quintic c).deriv]
  exact quinticDeriv_pos hc.1.le hc.2.le

/-- The quintic polynomial has a root in `(-7/10, -3/10)`. -/
theorem exists_quintic_eq_zero_left : ∃ r ∈ Ioo (-7 / 10 : ℝ) (-3 / 10), quintic r = 0 := by
  have h := intermediate_value_Ioo' (show (-7 / 10 : ℝ) ≤ -3 / 10 by norm_num)
    continuous_quintic.continuousOn
  exact h ⟨quintic_neg le_rfl (by norm_num), quintic_pos (by norm_num) le_rfl⟩

/-- The quintic polynomial has a root in `(4/5, 1)`. -/
theorem exists_quintic_eq_zero_right : ∃ r ∈ Ioo (4 / 5 : ℝ) 1, quintic r = 0 := by
  have h := intermediate_value_Ioo (show (4 / 5 : ℝ) ≤ 1 by norm_num)
    continuous_quintic.continuousOn
  exact h ⟨quintic_neg (by norm_num) le_rfl, by norm_num [quintic]⟩

/-- A root of the quintic polynomial in `[-1, 1]` lies in `(-7/10, -3/10)` or in `(4/5, 1)`. -/
theorem mem_of_quintic_eq_zero {c : ℝ} (h₁ : -1 ≤ c) (h₂ : c ≤ 1) (h : quintic c = 0) :
    c ∈ Ioo (-7 / 10 : ℝ) (-3 / 10) ∨ c ∈ Ioo (4 / 5 : ℝ) 1 := by
  rcases le_or_gt c (-7 / 10) with h₃ | h₃
  · exact absurd h (quintic_pos h₁ h₃).ne'
  rcases lt_or_ge c (-3 / 10) with h₄ | h₄
  · exact Or.inl ⟨h₃, h₄⟩
  rcases le_or_gt c (4 / 5) with h₅ | h₅
  · exact absurd h (quintic_neg h₄ h₅).ne
  rcases h₂.lt_or_eq with h₆ | h₆
  · exact Or.inr ⟨h₅, h₆⟩
  · rw [h₆] at h
    norm_num [quintic] at h

/-- Every critical point of `height` is non-degenerate: where the derivative vanishes, the second
derivative does not. -/
theorem deriv_deriv_height_ne_zero {t : ℝ} (h : deriv height t = 0) :
    deriv (deriv height) t ≠ 0 := by
  rw [(hasDerivAt_height t).deriv] at h
  rw [(hasDerivAt_deriv_height t).deriv, neg_ne_zero]
  have hmem := mem_of_quintic_eq_zero (neg_one_le_cos t) (cos_le_one t) h
  have hsin : sin t ≠ 0 := by
    intro h0
    have h1 := sin_sq_add_cos_sq t
    rw [h0] at h1
    have h2 : cos t ^ 2 = 1 := by linarith
    rcases hmem with hm | hm <;> nlinarith [hm.1, hm.2]
  refine mul_ne_zero ?_ hsin
  rcases hmem with hm | hm
  · exact (quinticDeriv_neg hm.1.le hm.2.le).ne
  · exact (quinticDeriv_pos hm.1.le hm.2.le).ne'

/-- A parameter is a local maximum of `height` exactly when its cosine `c` is a root of the
quintic polynomial and `(200 c⁴ - 150 c² + 16 c + 12) sin t` is positive. -/
theorem isLocalMax_height_iff (t : ℝ) :
    IsLocalMax height t ↔ quintic (cos t) = 0 ∧ 0 < quinticDeriv (cos t) * sin t := by
  rw [NondegenerateCritical.isLocalMax_iff contDiff_height
    (fun s hs => deriv_deriv_height_ne_zero hs), (hasDerivAt_height t).deriv,
    (hasDerivAt_deriv_height t).deriv, neg_lt_zero]

/-- Two real numbers with the same cosine and sines of the same sign differ by a multiple of
`2π`. -/
theorem exists_int_sub_eq_of_cos_eq {s t : ℝ} (hc : cos s = cos t) (hs : 0 < sin s * sin t) :
    ∃ k : ℤ, s - t = k * (2 * π) := by
  have hsin : sin s = sin t := by
    have h1 := sin_sq_add_cos_sq s
    have h2 := sin_sq_add_cos_sq t
    rw [hc] at h1
    have h3 : (sin s - sin t) * (sin s + sin t) = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.1 h3 with h4 | h4
    · linarith
    · have h5 : sin s = -sin t := by linarith
      rw [h5] at hs
      nlinarith [sq_nonneg (sin t)]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hsin)
  exact ⟨k, by rw [hk]; ring⟩

/-- There are two parameters `t₁`, `t₂` with different cosines, each a local maximum of `height`,
such that the local maxima of `height` are exactly the translates of `t₁` and `t₂` by the integer
multiples of `2π`: in each period the function has exactly two local maxima. -/
theorem exists_isLocalMax_height_iff :
    ∃ t₁ t₂ : ℝ, cos t₁ ≠ cos t₂ ∧ ∀ t, IsLocalMax height t ↔
      (∃ k : ℤ, t - t₁ = k * (2 * π)) ∨ ∃ k : ℤ, t - t₂ = k * (2 * π) := by
  obtain ⟨r₁, hr₁, h₁⟩ := exists_quintic_eq_zero_left
  obtain ⟨r₂, hr₂, h₂⟩ := exists_quintic_eq_zero_right
  have hc₁ : cos (-arccos r₁) = r₁ := by
    rw [cos_neg, cos_arccos (by linarith [hr₁.1]) (by linarith [hr₁.2])]
  have hc₂ : cos (arccos r₂) = r₂ := cos_arccos (by linarith [hr₂.1]) (by linarith [hr₂.2])
  have hs₁ : sin (-arccos r₁) < 0 := by
    rw [sin_neg, neg_lt_zero, sin_arccos]
    apply Real.sqrt_pos.2
    nlinarith [hr₁.1, hr₁.2]
  have hs₂ : 0 < sin (arccos r₂) := by
    rw [sin_arccos]
    apply Real.sqrt_pos.2
    nlinarith [hr₂.1, hr₂.2]
  have hd₁ : quinticDeriv r₁ < 0 := quinticDeriv_neg hr₁.1.le hr₁.2.le
  have hd₂ : 0 < quinticDeriv r₂ := quinticDeriv_pos hr₂.1.le hr₂.2.le
  have hmax : ∀ {a b : ℝ}, IsLocalMax height a → (∃ k : ℤ, b - a = k * (2 * π)) →
      IsLocalMax height b := by
    rintro a b ha ⟨k, hk⟩
    have hb : b = a + k * (2 * π) := by linarith
    have hcos : cos b = cos a := by rw [hb, cos_add_int_mul_two_pi]
    have hsin : sin b = sin a := by rw [hb, sin_add_int_mul_two_pi]
    rw [isLocalMax_height_iff] at ha ⊢
    rwa [hcos, hsin]
  have hm₁ : IsLocalMax height (-arccos r₁) := by
    rw [isLocalMax_height_iff, hc₁]
    exact ⟨h₁, mul_pos_of_neg_of_neg hd₁ hs₁⟩
  have hm₂ : IsLocalMax height (arccos r₂) := by
    rw [isLocalMax_height_iff, hc₂]
    exact ⟨h₂, mul_pos hd₂ hs₂⟩
  refine ⟨-arccos r₁, arccos r₂, ?_, fun t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · rw [hc₁, hc₂]
    exact (by linarith [hr₁.2, hr₂.1] : r₁ < r₂).ne
  · rw [isLocalMax_height_iff] at ht
    obtain ⟨hq, hpos⟩ := ht
    rcases mem_of_quintic_eq_zero (neg_one_le_cos t) (cos_le_one t) hq with hm | hm
    · left
      have hcos : cos t = r₁ :=
        strictAntiOn_quintic.injOn ⟨hm.1.le, hm.2.le⟩ ⟨hr₁.1.le, hr₁.2.le⟩ (hq.trans h₁.symm)
      have hneg : sin t < 0 := by
        have hd : quinticDeriv (cos t) < 0 := quinticDeriv_neg hm.1.le hm.2.le
        by_contra hcon
        exact absurd hpos (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hd.le (not_lt.1 hcon)))
      exact exists_int_sub_eq_of_cos_eq (hcos.trans hc₁.symm) (mul_pos_of_neg_of_neg hneg hs₁)
    · right
      have hcos : cos t = r₂ :=
        strictMonoOn_quintic.injOn ⟨hm.1.le, hm.2.le⟩ ⟨hr₂.1.le, hr₂.2.le⟩ (hq.trans h₂.symm)
      have hsin : 0 < sin t := by
        have hd : 0 < quinticDeriv (cos t) := quinticDeriv_pos hm.1.le hm.2.le
        exact (pos_iff_pos_of_mul_pos hpos).1 hd
      exact exists_int_sub_eq_of_cos_eq (hcos.trans hc₂.symm) (mul_pos hsin hs₂)
  · rcases ht with ht | ht
    · exact hmax hm₁ ht
    · exact hmax hm₂ ht

end TrefoilHeight

end Knot
