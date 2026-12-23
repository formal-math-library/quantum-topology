/-
The chords of the bands `V` cut the disc of the band model into convex regions.
-/
import Canon.Lemmas.Surface.BandModelGeometry
import Canon.Lemmas.Surface.BandModelType
import Mathlib.Analysis.Convex.Basic

/-!
# The chords of the band model

The band `V i` of the disc with crossed bands is completed to a circle by the chord between the
middle points of its two sides.  The chord is the zero set in the disc of an affine function,
positive only on a cap; distinct caps are disjoint, so the chords cut the disc into the caps and
one further region, all convex.  The band `H i` runs from that region into the cap of `i`.

## Main definitions

* `FloerTheory.AbsoluteGrading.Bands.chordSide g i`: the affine function of the chord `i`.

## Main results

* `FloerTheory.AbsoluteGrading.Bands.chordSide_add_lt`: the caps are disjoint.
* `FloerTheory.AbsoluteGrading.Bands.chordSide_bandV_self`, `chordSide_bandV_of_ne`,
  `chordSide_bandH_bottom`, `chordSide_bandH_top_self`, `chordSide_bandH_top_of_ne`: the signs on
  the sides of the bands.
-/

open Set Real Surface.BandModel

noncomputable section

namespace FloerTheory.AbsoluteGrading.Bands

variable {g : ℕ}

/-- The angle of the middle of the cap of the chord `i`. -/
def capAngle (g : ℕ) (i : Fin g) : ℝ := step g * (8 * i + 9 / 2)

/-- The affine function whose zero set in the disc is the chord `i`, positive on its cap. -/
def chordSide (g : ℕ) (i : Fin g) (w : ℂ) : ℝ :=
  w.re * cos (capAngle g i) + w.im * sin (capAngle g i) - cos (2 * step g)

/-- The function is continuous. -/
@[fun_prop]
theorem continuous_chordSide (i : Fin g) : Continuous (chordSide g i) := by
  unfold chordSide
  fun_prop

/-- The function is affine on segments. -/
theorem chordSide_combo (i : Fin g) {a b : ℝ} (hab : a + b = 1) (v w : ℂ) :
    chordSide g i (a • v + b • w) = a * chordSide g i v + b * chordSide g i w := by
  simp only [chordSide, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  linear_combination cos (2 * step g) * hab

/-- The value at a point of the circle. -/
theorem chordSide_exp (i : Fin g) (θ : ℝ) :
    chordSide g i (Circle.exp θ : ℂ) = cos (θ - capAngle g i) - cos (2 * step g) := by
  rw [chordSide, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    cos_sub]

/-- The two least multiples of the step stay in a half turn. -/
theorem step_le_pi_div_four (hg : 0 < g) : step g ≤ π / 4 := by
  have h : (1 : ℝ) ≤ g := by exact_mod_cast hg
  unfold step
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by norm_num) h) pi_pos.le

/-- More than two steps away from a multiple of the full turn the cosine is smaller. -/
theorem cos_step_lt {x : ℝ} (hg : 0 < g) (h2 : 2 < |x|) (h3 : |x| < 8 * g - 2) :
    cos (step g * x) < cos (2 * step g) := by
  have hσ := step_pos hg
  have hσ4 := step_le_pi_div_four hg
  have htwo := two_pi_eq hg
  rw [← cos_abs (step g * x), abs_mul, abs_of_pos hσ]
  rcases le_total (step g * |x|) π with h | h
  · exact cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg zero_le_two hσ.le) h (by nlinarith)
  · rw [← cos_two_pi_sub (step g * |x|)]
    exact cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg zero_le_two hσ.le) (by linarith) (by nlinarith)

/-- Less than two steps away the cosine is larger. -/
theorem lt_cos_step {x : ℝ} (hg : 0 < g) (h2 : |x| < 2) :
    cos (2 * step g) < cos (step g * x) := by
  have hσ := step_pos hg
  have hσ4 := step_le_pi_div_four hg
  rw [← cos_abs (step g * x), abs_mul, abs_of_pos hσ]
  exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]) (by nlinarith)

/-- The indices of two handles differ by less than their number. -/
theorem natCast_sub_bounds {i j : Fin g} (h : j ≠ i) :
    (1 : ℝ) ≤ |(j : ℝ) - i| ∧ |(j : ℝ) - i| ≤ g - 1 := by
  have hi : (i : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
  have hj : (j : ℝ) + 1 ≤ g := by exact_mod_cast j.isLt
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hlt
  · have h1 : (j : ℝ) + 1 ≤ i := by exact_mod_cast hlt
    rw [abs_of_nonpos (by linarith)]
    constructor <;> linarith
  · have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
    rw [abs_of_nonneg (by linarith)]
    constructor <;> linarith

/-- A number near eight times a difference of handles is more than two away from the multiples
of the full turn. -/
theorem bounds_of_ne {i j : Fin g} (h : j ≠ i) {c : ℝ} (hc : |c| ≤ 9 / 2) :
    2 < |8 * ((j : ℝ) - i) + c| ∧ |8 * ((j : ℝ) - i) + c| < 8 * g - 2 := by
  obtain ⟨h1, h2⟩ := natCast_sub_bounds h
  have ha := abs_add_le (8 * ((j : ℝ) - i)) c
  have hb := abs_sub_abs_le_abs_sub (8 * ((j : ℝ) - i)) (-c)
  rw [sub_neg_eq_add, abs_neg] at hb
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at ha hb
  constructor <;> linarith

/-- Two handles leave at most an eighth of a half turn to a step. -/
theorem step_le_pi_div_eight {i j : Fin g} (h : j ≠ i) : step g ≤ π / 8 := by
  obtain ⟨h1, h2⟩ := natCast_sub_bounds h
  have hg : (2 : ℝ) ≤ g := by linarith
  unfold step
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [pi_pos]

/-- **The caps are disjoint**, also when enlarged to the outer ends of their bands `V`: a point of
the disc that reaches the radius `r ≤ 5 / 2` of one middle does not reach that of another. -/
theorem chordSide_add_lt {i j : Fin g} (h : j ≠ i) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 5 / 2)
    {w : ℂ} (hw : ‖w‖ ≤ 1) (hi : cos (r * step g) ≤ chordSide g i w + cos (2 * step g)) :
    chordSide g j w + cos (2 * step g) < cos (r * step g) := by
  by_contra! hj
  have hg := i.pos
  have hσ := step_pos hg
  have hσ8 := step_le_pi_div_eight h
  have hc0 : 0 ≤ cos (r * step g) := cos_nonneg_of_mem_Icc
    ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
  obtain ⟨h1, h2⟩ := natCast_sub_bounds h
  have hlt : cos (capAngle g j - capAngle g i) < cos (2 * (r * step g)) := by
    have htwo := two_pi_eq hg
    rw [capAngle, capAngle, show step g * (8 * j + 9 / 2) - step g * (8 * i + 9 / 2) =
      step g * (8 * ((j : ℝ) - i)) by ring, ← cos_abs (step g * _), abs_mul, abs_of_pos hσ,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    rcases le_total (step g * (8 * |(j : ℝ) - i|)) π with hπ | hπ
    · exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) hπ (by nlinarith)
    · rw [← cos_two_pi_sub (step g * (8 * _))]
      exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by nlinarith)
  have hw2 : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
    have := Complex.sq_norm w
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg w]
  simp only [chordSide, sub_add_cancel] at hi hj
  rw [cos_sub, cos_two_mul] at hlt
  set a := cos (capAngle g i)
  set b := sin (capAngle g i)
  set c := cos (capAngle g j)
  set d := sin (capAngle g j)
  have hab : a ^ 2 + b ^ 2 = 1 := cos_sq_add_sin_sq _
  have hcd : c ^ 2 + d ^ 2 = 1 := cos_sq_add_sin_sq _
  have h3 : (w.re * (a + c) + w.im * (b + d)) ^ 2 ≤
      (w.re ^ 2 + w.im ^ 2) * ((a + c) ^ 2 + (b + d) ^ 2) := by
    nlinarith [sq_nonneg (w.re * (b + d) - w.im * (a + c))]
  have h4 : (w.re ^ 2 + w.im ^ 2) * ((a + c) ^ 2 + (b + d) ^ 2) ≤ (a + c) ^ 2 + (b + d) ^ 2 :=
    mul_le_of_le_one_left (by positivity) hw2
  have h5 : (2 * cos (r * step g)) ^ 2 ≤ (w.re * (a + c) + w.im * (b + d)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg zero_le_two hc0) (by linarith) 2
  nlinarith

/-- At a point of the disc on or beyond the chord `i` the function of every other chord is
negative. -/
theorem chordSide_lt_zero_of_nonneg {i j : Fin g} (h : j ≠ i) {w : ℂ} (hw : ‖w‖ ≤ 1)
    (hi : 0 ≤ chordSide g i w) : chordSide g j w < 0 := by
  linarith [chordSide_add_lt h (r := 2) (by norm_num) (by norm_num) hw (le_add_of_nonneg_left hi)]

/-- The angle of a side point of a band `V`, from the middle of a cap. -/
theorem bandV_side_sub_capAngle (i j : Fin g) (s : unitInterval) :
    bandAngle g (step g * (8 * j + 9 / 2)) (s, 0) - capAngle g i =
        step g * (8 * ((j : ℝ) - i) + -(3 / 2 + (s : ℝ))) ∧
      bandAngle g (step g * (8 * j + 9 / 2)) (s, 1) - capAngle g i =
        step g * (8 * ((j : ℝ) - i) + (3 / 2 + (s : ℝ))) := by
  constructor <;> simp [bandAngle, capAngle] <;> ring

/-- The angle of a side point of a band `H`, from the middle of a cap. -/
theorem bandH_side_sub_capAngle (i j : Fin g) (s : unitInterval) :
    bandAngle g (step g * (8 * j + 5 / 2)) (s, 0) - capAngle g i =
        step g * (8 * ((j : ℝ) - i) + -(7 / 2 + (s : ℝ))) ∧
      bandAngle g (step g * (8 * j + 5 / 2)) (s, 1) - capAngle g i =
        step g * (8 * ((j : ℝ) - i) + ((s : ℝ) - 1 / 2)) := by
  constructor <;> simp [bandAngle, capAngle] <;> ring

/-- A side point of the band `V i` lies beyond the chord `i` exactly on the inner half. -/
theorem chordSide_bandV_self (i : Fin g) (s : unitInterval) {t : unitInterval}
    (ht : t = 0 ∨ t = 1) :
    ((s : ℝ) < 1 / 2 → 0 < chordSide g i (bandV g i (s, t)).1) ∧
      (1 / 2 < (s : ℝ) → chordSide g i (bandV g i (s, t)).1 < 0) ∧
      ((s : ℝ) = 1 / 2 → chordSide g i (bandV g i (s, t)).1 = 0) := by
  obtain ⟨h0, h1⟩ := bandV_side_sub_capAngle i i s
  have key : ∃ x, |x| = 3 / 2 + (s : ℝ) ∧
      chordSide g i (bandV g i (s, t)).1 = cos (step g * x) - cos (2 * step g) := by
    rcases ht with rfl | rfl
    · refine ⟨-(3 / 2 + (s : ℝ)), by rw [abs_neg, abs_of_pos (by linarith [s.2.1])], ?_⟩
      show chordSide g i (Circle.exp _ : ℂ) = _
      rw [chordSide_exp, h0, sub_self, mul_zero, zero_add]
    · refine ⟨3 / 2 + (s : ℝ), abs_of_pos (by linarith [s.2.1]), ?_⟩
      show chordSide g i (Circle.exp _ : ℂ) = _
      rw [chordSide_exp, h1, sub_self, mul_zero, zero_add]
  obtain ⟨x, hx, he⟩ := key
  have hg := i.pos
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [he]
  · linarith [lt_cos_step hg (x := x) (by linarith)]
  · have : (1 : ℝ) ≤ g := by exact_mod_cast hg
    linarith [cos_step_lt hg (x := x) (by linarith) (by linarith [s.2.2])]
  · rw [← cos_abs (step g * x), abs_mul, abs_of_pos (step_pos hg), hx, h,
      show step g * (3 / 2 + 1 / 2) = 2 * step g by ring, sub_self]

/-- The sides of the other bands `V` lie off the cap `i`. -/
theorem chordSide_bandV_of_ne {i j : Fin g} (h : j ≠ i) (s : unitInterval) {t : unitInterval}
    (ht : t = 0 ∨ t = 1) : chordSide g i (bandV g j (s, t)).1 < 0 := by
  obtain ⟨h0, h1⟩ := bandV_side_sub_capAngle i j s
  have hs : |3 / 2 + (s : ℝ)| ≤ 9 / 2 := by
    rw [abs_of_pos (by linarith [s.2.1])]
    exact le_sub_iff_add_le'.1 (s.2.2.trans (by norm_num))
  rcases ht with rfl | rfl <;> show chordSide g i (Circle.exp _ : ℂ) < 0 <;> rw [chordSide_exp]
  · obtain ⟨h2, h3⟩ := bounds_of_ne h (c := -(3 / 2 + (s : ℝ))) (by rwa [abs_neg])
    rw [h0]
    exact sub_neg.2 (cos_step_lt i.pos h2 h3)
  · obtain ⟨h2, h3⟩ := bounds_of_ne h hs
    rw [h1]
    exact sub_neg.2 (cos_step_lt i.pos h2 h3)

/-- The bottom side of every band `H` lies off every cap. -/
theorem chordSide_bandH_bottom (i j : Fin g) (s : unitInterval) :
    chordSide g i (bandH g j (s, 0)).1 < 0 := by
  have hg := i.pos
  have hpt : (bandH g j (s, 0)).1 =
      (Circle.exp (bandAngle g (step g * (8 * j + 5 / 2)) (s, 0)) : ℂ) := by
    show ((1 + bandHeight g (s, 0) : ℝ) : ℂ) * _ = _
    rw [bandHeight_zero, add_zero, Complex.ofReal_one, one_mul]
  rw [hpt, chordSide_exp, (bandH_side_sub_capAngle i j s).1]
  have hs := s.2
  by_cases h : j = i
  · subst h
    have : (1 : ℝ) ≤ g := by exact_mod_cast hg
    rw [sub_self, mul_zero, zero_add]
    linarith [cos_step_lt hg (x := -(7 / 2 + (s : ℝ)))
      (by rw [abs_neg, abs_of_pos (by linarith [hs.1])]; linarith [hs.1])
      (by rw [abs_neg, abs_of_pos (by linarith [hs.1])]; linarith [hs.2])]
  · obtain ⟨h2, h3⟩ := bounds_of_ne h (c := -(7 / 2 + (s : ℝ)))
      (by rw [abs_neg, abs_of_pos (by linarith [hs.1])]; linarith [hs.2])
    linarith [cos_step_lt hg h2 h3]

/-- The point of the top side of a band `H`. -/
theorem bandH_top_fst (j : Fin g) (s : unitInterval) : (bandH g j (s, 1)).1 =
    (Circle.exp (bandAngle g (step g * (8 * j + 5 / 2)) (s, 1)) : ℂ) := by
  show ((1 + bandHeight g (s, 1) : ℝ) : ℂ) * _ = _
  rw [bandHeight_one, add_zero, Complex.ofReal_one, one_mul]

/-- The top side of the band `H i` lies in the cap `i`. -/
theorem chordSide_bandH_top_self (i : Fin g) (s : unitInterval) :
    0 < chordSide g i (bandH g i (s, 1)).1 := by
  rw [bandH_top_fst, chordSide_exp, (bandH_side_sub_capAngle i i s).2, sub_self, mul_zero,
    zero_add]
  linarith [lt_cos_step i.pos (x := (s : ℝ) - 1 / 2)
    (abs_lt.2 ⟨by linarith [s.2.1], sub_lt_iff_lt_add.2 (s.2.2.trans_lt (by norm_num))⟩)]

/-- The top side of another band `H` lies off the cap `i`. -/
theorem chordSide_bandH_top_of_ne {i j : Fin g} (h : j ≠ i) (s : unitInterval) :
    chordSide g i (bandH g j (s, 1)).1 < 0 := by
  rw [bandH_top_fst, chordSide_exp, (bandH_side_sub_capAngle i j s).2]
  obtain ⟨h2, h3⟩ := bounds_of_ne h (c := (s : ℝ) - 1 / 2)
    (abs_le.2 ⟨le_sub_iff_add_le.2 (le_trans (by norm_num) s.2.1), by linarith [s.2.2]⟩)
  linarith [cos_step_lt i.pos h2 h3]

/-- The point of the chord `i` at the parameter `τ`. -/
def chordPoint (g : ℕ) (i : Fin g) (τ : ℝ) : ℂ :=
  (Circle.exp (capAngle g i) : ℂ) * ⟨cos (2 * step g), sin (2 * step g) * τ⟩

/-- The sine of two steps is positive. -/
theorem sin_two_step_pos (hg : 0 < g) : 0 < sin (2 * step g) :=
  sin_pos_of_pos_of_lt_pi (mul_pos zero_lt_two (step_pos hg))
    (by linarith [step_le_pi_div_four hg, pi_pos])

/-- The chord point lies on the chord and, for `|τ| ≤ 1`, in the disc. -/
theorem chordPoint_mem (i : Fin g) {τ : ℝ} :
    chordSide g i (chordPoint g i τ) = 0 ∧ (|τ| ≤ 1 → ‖chordPoint g i τ‖ ≤ 1) := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [chordSide, chordPoint, Circle.coe_exp, Complex.mul_re, Complex.mul_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linear_combination cos (2 * step g) * cos_sq_add_sin_sq (capAngle g i)
  · have h0 := norm_nonneg (chordPoint g i τ)
    have h1 : ‖chordPoint g i τ‖ ^ 2 = cos (2 * step g) ^ 2 + (sin (2 * step g) * τ) ^ 2 := by
      rw [chordPoint, norm_mul, Circle.norm_coe, one_mul, Complex.sq_norm, Complex.normSq_apply]
      ring
    have hτ : τ ^ 2 ≤ 1 := by nlinarith [sq_abs τ, abs_nonneg τ]
    nlinarith [cos_sq_add_sin_sq (2 * step g),
      mul_le_mul_of_nonneg_left hτ (sq_nonneg (sin (2 * step g)))]

/-- Every point of the disc on the chord is a chord point. -/
theorem exists_chordPoint_eq (i : Fin g) {w : ℂ} (hw : ‖w‖ ≤ 1) (h : chordSide g i w = 0) :
    ∃ τ, |τ| ≤ 1 ∧ chordPoint g i τ = w := by
  set u : ℂ := (Circle.exp (capAngle g i) : ℂ)
  have hu : u ≠ 0 := Circle.coe_ne_zero _
  set v : ℂ := (starRingEnd ℂ) u * w
  have hre : v.re = cos (2 * step g) := by
    simp only [chordSide] at h
    simp only [v, u, Circle.coe_exp, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linarith
  have hvn : ‖v‖ ≤ 1 := by simpa [v, u] using hw
  have hs := sin_two_step_pos i.pos
  refine ⟨v.im / sin (2 * step g), ?_, ?_⟩
  · rw [abs_div, abs_of_pos hs, div_le_one hs]
    have h2 : ‖v‖ ^ 2 = v.re * v.re + v.im * v.im := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    rw [hre] at h2
    refine abs_le_of_sq_le_sq ?_ hs.le
    nlinarith [cos_sq_add_sin_sq (2 * step g), pow_le_one₀ (n := 2) (norm_nonneg v) hvn]
  · show u * (⟨cos (2 * step g), sin (2 * step g) * (v.im / sin (2 * step g))⟩ : ℂ) = w
    rw [mul_div_cancel₀ _ hs.ne', ← hre, show (⟨v.re, v.im⟩ : ℂ) = v from rfl, ← mul_assoc,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
    simp

end FloerTheory.AbsoluteGrading.Bands
