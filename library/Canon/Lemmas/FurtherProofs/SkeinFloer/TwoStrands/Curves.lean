/-
The coordinates of two strands turning around each other in a thickened torus.
-/
import Canon.Lemmas.Skein.GridAnalysis

/-!
# The coordinates of two turning strands

Explicit smooth functions of the height `z` between `-1` and `1`, from which the strands of a
framed link across a thickened torus are built.  A strand which turns once around the first
direction of the torus has the coordinates `turn z` and `dent z`; the strand obtained from it by
smoothing its two crossings has the coordinates `sway z` and `rise z`.

## Main definitions

* `FurtherProofs.SkeinFloer.turn`, `FurtherProofs.SkeinFloer.dent`: the turning strand.
* `FurtherProofs.SkeinFloer.sway`, `FurtherProofs.SkeinFloer.rise`: the smoothed strand.
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace FurtherProofs.SkeinFloer

open Skein

/-- A smooth cut-off of the heights: `1` for `|z| ≤ 3/8` and `0` for `|z| ≥ 1/2`. -/
def midCut (z : ℝ) : ℝ := smoothTransition ((16 - 64 * z ^ 2) / 7)

/-- The first coordinate of the turning strand: it goes from `0` to `1`, and is `1/2 + z` for
`|z| ≤ 3/8`. -/
def turn (z : ℝ) : ℝ := midCut z * (1 / 2 + z) + (1 - midCut z) * smoothTransition (2 * z + 1 / 2)

/-- The second coordinate of the smoothed strand: `1/4` for `|z| ≤ 1/2` and `0` for `|z| ≥ 3/4`. -/
def rise (z : ℝ) : ℝ := smoothTransition ((9 - 16 * z ^ 2) / 5) / 4

/-- The second coordinate of the turning strand: `rise z` with a dent at the two heights `-1/4` and
`1/4` of its crossings. -/
def dent (z : ℝ) : ℝ := rise z - (hill (64 * z + 16) + hill (64 * z - 16)) / 64

/-- The first coordinate of the smoothed strand. -/
def sway (z : ℝ) : ℝ :=
  midCut z * (z - smoothAbs (64 * z + 16) / 64 + smoothAbs (64 * z - 16) / 64)

/-- The cut-off is smooth. -/
theorem contDiff_midCut : ContDiff ℝ ∞ midCut :=
  smoothTransition.contDiff.comp (by fun_prop)

/-- The first coordinate of the turning strand is smooth. -/
theorem contDiff_turn : ContDiff ℝ ∞ turn :=
  (contDiff_midCut.mul (by fun_prop)).add ((contDiff_const.sub contDiff_midCut).mul
    (smoothTransition.contDiff.comp (by fun_prop)))

/-- The second coordinate of the smoothed strand is smooth. -/
theorem contDiff_rise : ContDiff ℝ ∞ rise :=
  (smoothTransition.contDiff.comp (by fun_prop)).div_const 4

/-- The second coordinate of the turning strand is smooth. -/
theorem contDiff_dent : ContDiff ℝ ∞ dent :=
  contDiff_rise.sub (((contDiff_hill.comp (by fun_prop)).add
    (contDiff_hill.comp (by fun_prop))).div_const 64)

/-- The first coordinate of the smoothed strand is smooth. -/
theorem contDiff_sway : ContDiff ℝ ∞ sway :=
  contDiff_midCut.mul ((contDiff_id.sub ((contDiff_smoothAbs.comp (by fun_prop)).div_const 64)).add
    ((contDiff_smoothAbs.comp (by fun_prop)).div_const 64))

variable {z : ℝ}

/-- The cut-off is nonnegative. -/
theorem midCut_nonneg (z : ℝ) : 0 ≤ midCut z := smoothTransition.nonneg _

/-- The cut-off is at most `1`. -/
theorem midCut_le_one (z : ℝ) : midCut z ≤ 1 := smoothTransition.le_one _

/-- The cut-off is `1` in the middle. -/
theorem midCut_of_le (h : |z| ≤ 3 / 8) : midCut z = 1 := by
  have h1 := sq_le_sq' (by linarith [abs_nonneg z]) h
  rw [sq_abs] at h1
  exact smoothTransition.one_of_one_le (by linarith)

/-- The cut-off is `0` near the ends. -/
theorem midCut_of_ge (h : 1 / 2 ≤ |z|) : midCut z = 0 := by
  have h1 := sq_le_sq' (by linarith [abs_nonneg z]) h
  rw [sq_abs] at h1
  exact smoothTransition.zero_of_nonpos (by linarith)

/-- The second coordinate of the smoothed strand is `1/4` in the middle. -/
theorem rise_of_le (h : |z| ≤ 1 / 2) : rise z = 1 / 4 := by
  have h1 := sq_le_sq' (by linarith [abs_nonneg z]) h
  rw [sq_abs] at h1
  rw [rise, smoothTransition.one_of_one_le (by linarith)]

/-- The second coordinate of the smoothed strand is `0` near the ends. -/
theorem rise_of_ge (h : 3 / 4 ≤ |z|) : rise z = 0 := by
  have h1 := sq_le_sq' (by linarith [abs_nonneg z]) h
  rw [sq_abs] at h1
  rw [rise, smoothTransition.zero_of_nonpos (by linarith), zero_div]

/-- The second coordinate of the smoothed strand is nonnegative. -/
theorem rise_nonneg (z : ℝ) : 0 ≤ rise z := div_nonneg (smoothTransition.nonneg _) (by norm_num)

/-- The second coordinate of the smoothed strand is at most `1/4`. -/
theorem rise_le (z : ℝ) : rise z ≤ 1 / 4 := by
  have := smoothTransition.le_one ((9 - 16 * z ^ 2) / 5)
  rw [rise]
  linarith

/-- The second coordinate of the turning strand is at most `1/4`. -/
theorem dent_le (z : ℝ) : dent z ≤ 1 / 4 := by
  rw [dent]
  linarith [rise_le z, hill_nonneg (64 * z + 16), hill_nonneg (64 * z - 16)]

/-- The second coordinate of the turning strand is at least `-1/32`. -/
theorem le_dent (z : ℝ) : -(1 / 32) ≤ dent z := by
  rw [dent]
  linarith [rise_nonneg z, hill_le_one (64 * z + 16), hill_le_one (64 * z - 16)]

/-- Away from the crossings there is no dent. -/
theorem dent_eq_rise (h : 1 / 64 ≤ |z + 1 / 4|) (h' : 1 / 64 ≤ |z - 1 / 4|) : dent z = rise z := by
  have h1 : 1 ≤ |64 * z + 16| := by
    rw [show 64 * z + 16 = 64 * (z + 1 / 4) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 64)]
    linarith
  have h2 : 1 ≤ |64 * z - 16| := by
    rw [show 64 * z - 16 = 64 * (z - 1 / 4) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 64)]
    linarith
  rw [dent, hill_of_one_le h1, hill_of_one_le h2]
  ring

/-- The second coordinate of the turning strand near the lower crossing. -/
theorem dent_of_near_neg (h : |z + 1 / 4| ≤ 1 / 8) :
    dent z = 1 / 4 - hill (64 * (z + 1 / 4)) / 64 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [dent, rise_of_le (abs_le.2 ⟨by linarith, by linarith⟩), hill_of_one_le (x := 64 * z - 16)
    (by rw [abs_of_neg (by linarith)]; linarith)]
  ring_nf

/-- The second coordinate of the turning strand near the upper crossing. -/
theorem dent_of_near (h : |z - 1 / 4| ≤ 1 / 8) : dent z = 1 / 4 - hill (64 * (z - 1 / 4)) / 64 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [dent, rise_of_le (abs_le.2 ⟨by linarith, by linarith⟩), hill_of_one_le (x := 64 * z + 16)
    (by rw [abs_of_pos (by linarith)]; linarith)]
  ring_nf

/-- The first coordinate of the turning strand in the middle. -/
theorem turn_of_le (h : |z| ≤ 3 / 8) : turn z = 1 / 2 + z := by
  rw [turn, midCut_of_le h]
  ring

/-- The first coordinate of the turning strand in the lower part. -/
theorem turn_of_le_neg (h : z ≤ -(1 / 4)) : turn z = midCut z * (1 / 2 + z) := by
  rw [turn, smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- The first coordinate of the turning strand in the upper part. -/
theorem turn_of_ge (h : 1 / 4 ≤ z) : turn z = midCut z * (z - 1 / 2) + 1 := by
  rw [turn, smoothTransition.one_of_one_le (by linarith)]
  ring

/-- Near the ends the turning strand is vertical. -/
theorem exists_turn_eq (h : 1 / 2 ≤ |z|) : ∃ a : ℤ, turn z = a := by
  rcases le_abs.1 h with h1 | h1
  · exact ⟨1, by rw [turn_of_ge (by linarith), midCut_of_ge h]; simp⟩
  · exact ⟨0, by rw [turn_of_le_neg (by linarith), midCut_of_ge h]; simp⟩

/-- The turning strand is opposite to its mirror image only at the heights `-1/4` and `1/4`. -/
theorem abs_eq_of_two_mul_turn {a : ℤ} (h : 2 * turn z = a + 1 / 2) : |z| = 1 / 4 := by
  have hz : |z| ≤ 3 / 8 := by
    by_contra hz
    rw [not_le] at hz
    have h0 := midCut_nonneg z
    have h1 := midCut_le_one z
    rcases lt_abs.1 hz with h2 | h2
    · rw [turn_of_ge (by linarith)] at h
      have h3 : -(1 / 8) ≤ midCut z * (z - 1 / 2) ∧ midCut z * (z - 1 / 2) ≤ 0 := by
        rcases le_total (1 / 2) |z| with h4 | h4
        · rw [midCut_of_ge h4]
          norm_num
        · have h5 := (abs_le.1 h4).2
          constructor <;> nlinarith
      have h6 : (1 : ℝ) < a := by linarith
      have h7 : (a : ℝ) < 2 := by linarith
      norm_cast at h6 h7
      omega
    · rw [turn_of_le_neg (by linarith)] at h
      have h3 : 0 ≤ midCut z * (1 / 2 + z) ∧ midCut z * (1 / 2 + z) ≤ 1 / 8 := by
        rcases le_total (1 / 2) |z| with h4 | h4
        · rw [midCut_of_ge h4]
          norm_num
        · have h5 := (abs_le.1 h4).1
          constructor <;> nlinarith
      have h6 : (-1 : ℝ) < a := by linarith
      have h7 : (a : ℝ) < 0 := by linarith
      norm_cast at h6 h7
      omega
  rw [turn_of_le hz] at h
  obtain ⟨h1, h2⟩ := abs_le.1 hz
  have h6 : (-1 : ℝ) < a := by linarith
  have h7 : (a : ℝ) < 2 := by linarith
  norm_cast at h6 h7
  have h8 : a = 0 ∨ a = 1 := by omega
  rcases h8 with rfl | rfl
  · rw [show z = -(1 / 4) by push_cast at h; linarith]
    norm_num
  · rw [show z = 1 / 4 by push_cast at h; linarith]
    norm_num

/-- At the heights of the crossings the turning strand is in the dent. -/
theorem dent_of_abs_eq (h : |z| = 1 / 4) : dent z = 15 / 64 := by
  rcases (abs_eq (by norm_num)).1 h with rfl | rfl
  · rw [dent_of_near (by norm_num)]
    norm_num [hill_zero]
  · rw [dent_of_near_neg (by norm_num)]
    norm_num [hill_zero]

/-- The first coordinate of the smoothed strand in the lower half. -/
theorem sway_of_nonpos (h : z ≤ 0) :
    sway z = midCut z * (1 / 4 - smoothAbs (64 * (z + 1 / 4)) / 64) := by
  rw [sway, smoothAbs_eq_abs_of_le (u := 64 * z - 16) (by rw [abs_of_neg (by linarith)]; linarith),
    abs_of_neg (by linarith)]
  ring_nf

/-- The first coordinate of the smoothed strand in the upper half. -/
theorem sway_of_nonneg (h : 0 ≤ z) :
    sway z = midCut z * (smoothAbs (64 * (z - 1 / 4)) / 64 - 1 / 4) := by
  rw [sway, smoothAbs_eq_abs_of_le (u := 64 * z + 16) (by rw [abs_of_pos (by linarith)]; linarith),
    abs_of_pos (by linarith)]
  ring_nf

/-- The smoothed strand moves by less than a quarter of the torus in the first direction. -/
theorem abs_sway_lt (z : ℝ) : |sway z| < 1 / 4 := by
  rcases le_total (1 / 2) |z| with h | h
  · rw [sway, midCut_of_ge h]
    norm_num
  · obtain ⟨h1, h2⟩ := abs_le.1 h
    have key : ∀ w s : ℝ, |w| ≤ 1 / 4 → s = 1 / 4 - smoothAbs (64 * w) / 64 →
        |midCut z * s| < 1 / 4 ∧ |midCut z * -s| < 1 / 4 := by
      intro w s hw hs
      have h3 := one_le_smoothAbs (64 * w)
      have h4 := smoothAbs_le (64 * w)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 64)] at h4
      have h5 : |s| ≤ 15 / 64 := abs_le.2 ⟨by linarith, by linarith⟩
      have h6 : |midCut z * s| < 1 / 4 := by
        rw [abs_mul, abs_of_nonneg (midCut_nonneg z)]
        nlinarith [midCut_nonneg z, midCut_le_one z, abs_nonneg s]
      exact ⟨h6, by rwa [mul_neg, abs_neg]⟩
    rcases le_total z 0 with h3 | h3
    · rw [sway_of_nonpos h3]
      exact (key (z + 1 / 4) _ (abs_le.2 ⟨by linarith, by linarith⟩) rfl).1
    · rw [sway_of_nonneg h3]
      have h4 := (key (z - 1 / 4) _ (abs_le.2 ⟨by linarith, by linarith⟩) rfl).2
      rwa [neg_sub] at h4

/-- Near the ends the smoothed strand is vertical. -/
theorem sway_of_ge (h : 1 / 2 ≤ |z|) : sway z = 0 := by
  rw [sway, midCut_of_ge h, zero_mul]

end FurtherProofs.SkeinFloer
