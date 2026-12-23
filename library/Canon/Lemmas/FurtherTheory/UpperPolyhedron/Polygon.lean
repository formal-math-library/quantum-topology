/-
Chords of a regular polygon.
-/
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Chords of a polygon

A regular polygon is drawn as the unit disc, with an arc of the circle for every side.  A chord
between two corners parts the corners between them from the other ones.

## Main definitions

* `FurtherTheory.Polygon.turn`: the points of the unit circle.
* `FurtherTheory.Polygon.height`: the height of a point above a chord.

## Main results

* `FurtherTheory.Polygon.eq_or_eq_of_mem_segments`: chords meet in corners at most when their
  corners do not alternate.
-/

open Complex Real

namespace FurtherTheory.Polygon

/-- The point of the unit circle at the part `t / n` of the way round. -/
noncomputable def turn (n : ℕ) (t : ℝ) : ℂ :=
  exp ((2 * π * t / n : ℝ) * I)

/-- The height of a point above the chord between two points of the unit circle: it is positive on
the side of the arc from the first point to the second. -/
noncomputable def height (n : ℕ) (i j : ℝ) (z : ℂ) : ℝ :=
  (z * turn n (-(i + j) / 2)).re - Real.cos (π * (j - i) / n)

variable {n : ℕ} {i j t : ℝ} {z : ℂ}

/-- These points lie on the unit circle. -/
theorem norm_turn : ‖turn n t‖ = 1 := norm_exp_ofReal_mul_I _

/-- The product of two points of the circle adds their angles. -/
theorem turn_mul_turn (s t : ℝ) : turn n s * turn n t = turn n (s + t) := by
  rw [turn, turn, turn, ← Complex.exp_add, ← add_mul, ← ofReal_add]
  congr 3
  ring

/-- The sine of less than half a turn is positive. -/
theorem sin_pos_of_lt {r : ℝ} (h : 0 < r) (hn : r < n) : 0 < Real.sin (π * r / n) :=
  Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos pi_pos h) (h.trans hn))
    ((div_lt_iff₀ (h.trans hn)).2 (mul_lt_mul_of_pos_left hn pi_pos))

/-- The height of a point of the circle above a chord. -/
theorem height_turn (n : ℕ) (i j t : ℝ) :
    height n i j (turn n t) = 2 * Real.sin (π * (t - i) / n) * Real.sin (π * (j - t) / n) := by
  rw [height, turn_mul_turn, turn, exp_ofReal_mul_I_re, Real.cos_sub_cos,
    show (2 * π * (t + -(i + j) / 2) / n + π * (j - i) / n) / 2 = π * (t - i) / n by ring,
    show (2 * π * (t + -(i + j) / 2) / n - π * (j - i) / n) / 2 = -(π * (j - t) / n) by ring,
    Real.sin_neg]
  ring

/-- The points between the ends of a chord lie above it. -/
theorem height_pos (hi : i < t) (hj : t < j) (hn : j - i < n) : 0 < height n i j (turn n t) := by
  have h₁ := sin_pos_of_lt (n := n) (sub_pos.2 hi) (by linarith)
  have h₂ := sin_pos_of_lt (n := n) (sub_pos.2 hj) (by linarith)
  rw [height_turn]
  positivity

/-- The points after the second end of a chord lie below it. -/
theorem height_neg (hi : i < j) (hj : j < t) (hn : t - i < n) : height n i j (turn n t) < 0 := by
  have h₁ := sin_pos_of_lt (n := n) (sub_pos.2 (hi.trans hj)) hn
  have h₂ := sin_pos_of_lt (n := n) (sub_pos.2 hj) (by linarith)
  rw [height_turn, show π * (j - t) / n = -(π * (t - j) / n) by ring, Real.sin_neg]
  nlinarith [mul_pos h₁ h₂]

/-- The points before the first end of a chord lie below it. -/
theorem height_neg' (ht : t < i) (hi : i < j) (hn : j - t < n) : height n i j (turn n t) < 0 := by
  have h₁ := sin_pos_of_lt (n := n) (sub_pos.2 ht) (by linarith)
  have h₂ := sin_pos_of_lt (n := n) (sub_pos.2 (ht.trans hi)) hn
  rw [height_turn, show π * (t - i) / n = -(π * (i - t) / n) by ring, Real.sin_neg]
  nlinarith [mul_pos h₁ h₂]

/-- The height above a chord is continuous. -/
theorem continuous_height (n : ℕ) (i j : ℝ) : Continuous (height n i j) := by
  unfold height
  fun_prop

/-- The point of the circle is a continuous function of the angle. -/
theorem continuous_turn (n : ℕ) : Continuous (turn n) := by
  unfold turn
  fun_prop

/-- The height above a chord is an affine function. -/
theorem height_smul_add_smul {r s : ℝ} (h : r + s = 1) (u w : ℂ) :
    height n i j (r • u + s • w) = r * height n i j u + s * height n i j w := by
  simp only [height, add_mul, smul_mul_assoc, add_re, Complex.smul_re, smul_eq_mul]
  linear_combination Real.cos (π * (j - i) / n) * h

/-- A point of the disc with height zero lies on the chord. -/
theorem mem_segment_of_height_eq_zero (hi : i < j) (hn : j - i < n) (hz : ‖z‖ ≤ 1)
    (h : height n i j z = 0) : z ∈ segment ℝ (turn n i) (turn n j) := by
  have hs := sin_pos_of_lt (sub_pos.2 hi) hn
  set δ := π * (j - i) / n with hδ
  obtain ⟨w, hw⟩ : ∃ w, w = z * turn n (-(i + j) / 2) := ⟨_, rfl⟩
  have hre : w.re = Real.cos δ := hw ▸ sub_eq_zero.1 h
  have hzw : z = w * turn n ((i + j) / 2) := by
    rw [hw, mul_assoc, turn_mul_turn, neg_div, neg_add_cancel]
    simp [turn]
  have hn : w.im ^ 2 ≤ Real.sin δ ^ 2 := by
    have h1 : ‖w‖ ^ 2 ≤ 1 := by
      rw [hw, norm_mul, norm_turn, mul_one]
      exact pow_le_one₀ (norm_nonneg _) hz
    rw [Complex.sq_norm, normSq_apply, hre] at h1
    linarith [Real.sin_sq_add_cos_sq δ]
  obtain ⟨h₁, h₂⟩ := abs_le_of_sq_le_sq' hn hs.le
  obtain ⟨y, hy⟩ : ∃ y, w.im = y * Real.sin δ := ⟨w.im / Real.sin δ, by field_simp⟩
  rw [hy] at h₁ h₂
  refine ⟨(1 - y) / 2, (1 + y) / 2, by nlinarith, by nlinarith, by ring, ?_⟩
  have hw' : w = ((1 - y) / 2 : ℝ) * turn n (-(j - i) / 2) +
      ((1 + y) / 2 : ℝ) * turn n ((j - i) / 2) := by
    rw [turn, turn, show 2 * π * (-(j - i) / 2) / n = -δ by rw [hδ]; ring,
      show 2 * π * ((j - i) / 2) / n = δ by rw [hδ]; ring]
    apply Complex.ext <;>
      simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul, exp_ofReal_mul_I_re,
        exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg, hre, hy] <;> ring
  rw [hzw, hw', add_mul, mul_assoc, mul_assoc, turn_mul_turn, turn_mul_turn,
    show -(j - i) / 2 + (i + j) / 2 = i by ring, show (j - i) / 2 + (i + j) / 2 = j by ring]
  rfl

/-- The points of a chord have height zero. -/
theorem height_eq_zero_of_mem_segment (h : z ∈ segment ℝ (turn n i) (turn n j)) :
    height n i j z = 0 := by
  obtain ⟨r, s, -, -, hrs, rfl⟩ := h
  rw [height_smul_add_smul hrs, height_turn, height_turn]
  simp

/-- A chord meets the circle in its ends alone. -/
theorem eq_or_eq_of_mem_segment {u w : ℂ} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (hz : ‖z‖ = 1)
    (h : z ∈ segment ℝ u w) : z = u ∨ z = w := by
  by_cases huw : u = w
  · rw [huw, segment_same] at h
    exact Or.inr h
  obtain ⟨r, s, hr, hs, hrs, rfl⟩ := h
  rcases hr.eq_or_lt with rfl | hr
  · rw [zero_add] at hrs
    exact Or.inr (by simp [hrs])
  rcases hs.eq_or_lt with rfl | hs
  · rw [add_zero] at hrs
    exact Or.inl (by simp [hrs])
  exact absurd hz (norm_combo_lt_of_ne hu.le hw.le huw hr hs hrs).ne

/-- Every point of the circle has an angle. -/
theorem exists_turn (hn : 0 < n) (hz : ‖z‖ = 1) : ∃ t : ℝ, 0 ≤ t ∧ t < n ∧ z = turn n t := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨θ, rfl⟩ := (norm_eq_one_iff z).1 hz
  refine ⟨n * Int.fract (θ / (2 * π)), mul_nonneg hn'.le (Int.fract_nonneg _),
    mul_lt_of_lt_one_right hn' (Int.fract_lt_one _), exp_eq_exp_iff_exists_int.2
      ⟨⌊θ / (2 * π)⌋, ?_⟩⟩
  rw [← Int.self_sub_floor]
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 pi_ne_zero
  have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  push_cast
  field_simp
  ring

/-- Two angles give the same point when they differ by full turns. -/
theorem turn_eq_turn_iff (hn : 0 < n) {s t : ℝ} :
    turn n s = turn n t ↔ ∃ m : ℤ, s = t + m * n := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [turn, turn, exp_eq_exp_iff_exists_int]
  refine exists_congr fun m => ?_
  rw [← ofReal_inj]
  push_cast
  have := Complex.I_ne_zero
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 pi_ne_zero
  constructor
  · intro h
    field_simp at h
    linear_combination h
  · intro h
    rw [h]
    field_simp

/-- The height of a corner above the chord between two corners. -/
theorem height_corner {i j k : ℕ} (hi : i < j) (hj : j < n) (hk : k < n) :
    (i < k ∧ k < j → 0 < height n i j (turn n k)) ∧
      (k < i ∨ j < k → height n i j (turn n k) < 0) := by
  have h₁ : (j : ℝ) < n := Nat.cast_lt.2 hj
  have h₂ : (k : ℝ) < n := Nat.cast_lt.2 hk
  have h₃ : (0 : ℝ) ≤ i := i.cast_nonneg
  have h₄ : (0 : ℝ) ≤ k := k.cast_nonneg
  refine ⟨fun ⟨h, h'⟩ => height_pos (Nat.cast_lt.2 h) (Nat.cast_lt.2 h') (by linarith), ?_⟩
  rintro (h | h)
  · exact height_neg' (Nat.cast_lt.2 h) (Nat.cast_lt.2 hi) (by linarith)
  · exact height_neg (Nat.cast_lt.2 hi) (Nat.cast_lt.2 h) (by linarith)

/-- Two chords meet at most in corners if their corners do not alternate. -/
theorem eq_or_eq_of_mem_segments {i j k l : ℕ} (hij : i < j) (hj : j < n) (hkl : k < l) (hl : l < n)
    (hne : ¬(i = k ∧ j = l)) (h : ¬(i < k ∧ k < j ∧ j < l)) (h' : ¬(k < i ∧ i < l ∧ l < j))
    (hz : z ∈ segment ℝ (turn n i) (turn n j)) (hz' : z ∈ segment ℝ (turn n k) (turn n l)) :
    z = turn n k ∨ z = turn n l := by
  have h₀ := height_eq_zero_of_mem_segment hz
  obtain ⟨r, s, hr, hs, hrs, rfl⟩ := hz'
  rcases hr.eq_or_lt with rfl | hr
  · rw [zero_add] at hrs
    exact Or.inr (by simp [hrs])
  rcases hs.eq_or_lt with rfl | hs
  · rw [add_zero] at hrs
    exact Or.inl (by simp [hrs])
  rw [height_smul_add_smul hrs] at h₀
  obtain ⟨hk₁, hk₂⟩ := height_corner hij hj (hkl.trans hl)
  obtain ⟨hl₁, hl₂⟩ := height_corner hij hj hl
  have hend : ∀ m : ℕ, m = i ∨ m = j → height n i j (turn n m) = 0 := by
    rintro m (rfl | rfl) <;> rw [height_turn] <;> simp
  by_cases hk : k < i ∨ j < k
  · have : height n i j (turn n l) ≤ 0 := by
      by_cases hl' : l = i ∨ l = j
      exacts [(hend l hl').le, (hl₂ (by omega)).le]
    nlinarith [mul_neg_of_pos_of_neg hr (hk₂ hk), mul_nonneg hs.le (neg_nonneg.2 this)]
  by_cases hk' : k = i ∨ k = j
  · rw [hend k hk', mul_zero, zero_add, mul_eq_zero, or_iff_right hs.ne'] at h₀
    by_cases hl' : l < j
    exacts [((hl₁ (by omega)).ne' h₀).elim, ((hl₂ (by omega)).ne h₀).elim]
  · have : 0 ≤ height n i j (turn n l) := by
      by_cases hl' : l = i ∨ l = j
      exacts [(hend l hl').ge, (hl₁ (by omega)).le]
    nlinarith [mul_pos hr (hk₁ (by omega)), mul_nonneg hs.le this]

end FurtherTheory.Polygon
