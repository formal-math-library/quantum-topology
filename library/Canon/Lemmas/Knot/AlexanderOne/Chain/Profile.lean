/-
Offsets and heights along the chains of movies.
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Offsets and heights along chains

A chain runs through its movies with time `c = cos (π a)` at offset `a`; `timeOffset` inverts this
for times away from `1` and `-1`.  Its height is an increasing function of time, affine up to
`1 / 2` and raised by `K` at time one, so that of two pieces with nested offsets the higher has
always the larger offset at equal height.

## Main definitions

* `Knot.AlexanderOne.Chain.timeOffset`, `Knot.AlexanderOne.Chain.height`,
  `Knot.AlexanderOne.Chain.capFactor`

## Main results

* `Knot.AlexanderOne.Chain.mul_abs_lt_of_height_eq`
-/

open scoped ContDiff Topology
open Set Real Filter

noncomputable section

namespace Knot.AlexanderOne.Chain

/-- The time itself up to `3 / 4` in absolute value, always less than one in absolute value. -/
def clampTime (c : ℝ) : ℝ := c * smoothTransition ((81 / 100 - c ^ 2) / (81 / 100 - 9 / 16))

/-- Clamped times stay inside the interval. -/
theorem abs_clampTime_lt_one (c : ℝ) : |clampTime c| < 1 := by
  rcases le_or_gt (81 / 100) (c ^ 2) with h | h
  · have h0 : (81 / 100 - c ^ 2) / (81 / 100 - 9 / 16) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
    simp [clampTime, smoothTransition.zero_of_nonpos h0]
  · rw [clampTime, abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
    refine lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg c) (smoothTransition.le_one _)) ?_
    refine abs_lt.2 ⟨?_, ?_⟩ <;> nlinarith

/-- Times up to `3 / 4` are not moved. -/
theorem clampTime_of_abs_le {c : ℝ} (h : |c| ≤ 3 / 4) : clampTime c = c := by
  rw [clampTime, smoothTransition.one_of_one_le, mul_one]
  rw [one_le_div (by norm_num)]
  nlinarith [sq_abs c, abs_nonneg c]

/-- The offset at which a chain is at time `c`. -/
def timeOffset (c : ℝ) : ℝ := arccos (clampTime c) / π

/-- The offset depends smoothly on time. -/
theorem contDiff_timeOffset : ContDiff ℝ ∞ timeOffset := by
  refine (contDiff_iff_contDiffAt.2 fun c => ?_).div_const π
  have h := abs_lt.1 (abs_clampTime_lt_one c)
  refine (contDiffAt_arccos h.1.ne' h.2.ne).comp c ?_
  exact (contDiff_id.mul (smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.pow 2)).div_const _))).contDiffAt

/-- The offset inverts the cosine. -/
theorem timeOffset_cos {a : ℝ} (ha : |a| ≤ 1) (hc : |cos (π * a)| ≤ 3 / 4) :
    timeOffset (cos (π * a)) = |a| := by
  rw [timeOffset, clampTime_of_abs_le hc, show cos (π * a) = cos (π * |a|) by
    rw [← cos_abs (π * a), abs_mul, abs_of_pos pi_pos], arccos_cos (by positivity)
    (by nlinarith [pi_pos, abs_nonneg a]), mul_div_cancel_left₀ _ pi_ne_zero]

/-- The offset of a time lies in the unit interval. -/
theorem timeOffset_mem_Icc (c : ℝ) : timeOffset c ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (arccos_nonneg _) pi_pos.le, (div_le_one pi_pos).2 (arccos_le_pi _)⟩

/-- Up to `3 / 4` the cosine of the offset is the time. -/
theorem cos_timeOffset {c : ℝ} (h : |c| ≤ 3 / 4) : cos (π * timeOffset c) = c := by
  rw [timeOffset, mul_div_cancel₀ _ pi_ne_zero, clampTime_of_abs_le h]
  exact cos_arccos (by linarith [(abs_le.1 h).1]) (by linarith [(abs_le.1 h).2])

/-- The offset at time zero. -/
theorem timeOffset_zero : timeOffset 0 = 1 / 2 := by
  rw [timeOffset, clampTime_of_abs_le (by norm_num), arccos_zero, div_div, mul_comm,
    ← div_div, div_self pi_ne_zero]

/-- The height at time `c`: affine up to `1 / 2`, raised by `K` at time one. -/
def height (m A K c : ℝ) : ℝ := m + A * c + K * smoothTransition (2 * c - 1)

variable {m A K K' c c' : ℝ}

/-- The height is smooth. -/
theorem contDiff_height : ContDiff ℝ ∞ (height m A K) :=
  (contDiff_const.add (contDiff_const.mul contDiff_id)).add
    (contDiff_const.mul (smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)))

/-- The height is affine up to `1 / 2`. -/
theorem height_of_le (h : c ≤ 1 / 2) : height m A K c = m + A * c := by
  simp [height, smoothTransition.zero_of_nonpos (show 2 * c - 1 ≤ 0 by linarith)]

/-- The height at time one. -/
theorem height_one : height m A K 1 = m + A + K := by
  norm_num [height, smoothTransition.one]

/-- The height grows. -/
theorem deriv_height_pos (hA : 0 < A) (hK : 0 ≤ K) : 0 < deriv (height m A K) c := by
  have hs : HasDerivAt (fun u => smoothTransition (2 * u - 1))
      (deriv smoothTransition (2 * c - 1) * 2) c :=
    ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp c
      (by simpa using ((hasDerivAt_id c).const_mul (2 : ℝ)).sub_const 1)
  have hd : HasDerivAt (height m A K) (A + K * (deriv smoothTransition (2 * c - 1) * 2)) c := by
    have := (((hasDerivAt_id c).const_mul A).const_add m).add (hs.const_mul K)
    simp only [mul_one] at this
    exact this
  rw [hd.deriv]
  have : 0 ≤ deriv smoothTransition (2 * c - 1) := smoothTransition.monotone.deriv_nonneg
  positivity

/-- The height is strictly increasing. -/
theorem strictMono_height (hA : 0 < A) (hK : 0 ≤ K) : StrictMono (height m A K) := fun x y h => by
  have := mul_lt_mul_of_pos_left h hA
  have := mul_le_mul_of_nonneg_left
    (smoothTransition.monotone (show 2 * x - 1 ≤ 2 * y - 1 by linarith)) hK
  simp only [height]
  linarith

/-- Heights agree only at one time as long as one of the times is at most `1 / 2`. -/
theorem eq_of_height_eq (hA : 0 < A) (hK' : 0 ≤ K') (hc : c ≤ 1 / 2)
    (h : height m A K c = height m A K' c') : c = c' := by
  rw [height_of_le hc] at h
  rcases le_or_gt c' (1 / 2) with hc' | hc'
  · rw [height_of_le hc'] at h
    nlinarith
  · have h1 := mul_lt_mul_of_pos_left (show c < c' by linarith) hA
    have h2 := mul_nonneg hK' (smoothTransition.nonneg (2 * c' - 1))
    simp only [height] at h
    linarith

/-- **Nesting.** At equal height the piece raised higher, with the larger scale, has the larger
offset. -/
theorem mul_abs_lt_of_height_eq (hA : 0 < A) (hK : 0 ≤ K) (hKK : K < K') {e e' a a' : ℝ}
    (he : 0 < e) (hee : e < e') (ha : |a| ≤ 1) (ha' : |a'| ≤ 1)
    (h : height m A K (cos (π * a)) = height m A K' (cos (π * a'))) : e * |a| < e' * |a'| := by
  have hcos : ∀ x : ℝ, cos (π * |x|) = cos (π * x) := fun x => by
    rw [← cos_abs (π * x), abs_mul, abs_of_pos pi_pos]
  have hmem : ∀ x : ℝ, |x| ≤ 1 → π * |x| ∈ Icc 0 π := fun x hx =>
    ⟨by positivity, by nlinarith [pi_pos]⟩
  rcases le_or_gt (cos (π * a)) (1 / 2) with hc | hc
  · have e1 := eq_of_height_eq hA (hK.trans hKK.le) hc h
    rw [← hcos a, ← hcos a'] at e1
    have hpos : a ≠ 0 := fun h0 => by simp [h0] at hc; linarith
    rw [show |a'| = |a| from mul_left_cancel₀ pi_ne_zero (injOn_cos (hmem a' ha') (hmem a ha)
      e1.symm)]
    exact mul_lt_mul_of_pos_right hee (abs_pos.2 hpos)
  · have hlt : cos (π * a') < cos (π * a) := by
      by_contra hle
      push Not at hle
      have h1 := (strictMono_height (m := m) hA (hK.trans hKK.le)).monotone hle
      have h2 : 0 < smoothTransition (2 * cos (π * a) - 1) :=
        smoothTransition.pos_of_pos (by linarith)
      have h3 := mul_lt_mul_of_pos_right hKK h2
      simp only [height] at h h1
      linarith
    rw [← hcos a, ← hcos a'] at hlt
    have hab : |a| < |a'| := lt_of_mul_lt_mul_left
      ((strictAntiOn_cos.lt_iff_gt (hmem a' ha') (hmem a ha)).1 hlt) pi_pos.le
    nlinarith [abs_nonneg a]

/-- The factor turning the horizontal part of a point of the unit sphere into a point of the unit
circle, as long as its height is at most `b₀` in absolute value. -/
def capFactor (b₀ b z : ℝ) : ℝ :=
  (√(1 - z ^ 2 * smoothTransition ((b ^ 2 - z ^ 2) / (b ^ 2 - b₀ ^ 2))))⁻¹

variable {b₀ b : ℝ}

/-- The radicand of the factor is positive. -/
theorem capFactor_radicand_pos (h0 : 0 ≤ b₀) (h : b₀ < b) (hb : b < 1) (z : ℝ) :
    0 < 1 - z ^ 2 * smoothTransition ((b ^ 2 - z ^ 2) / (b ^ 2 - b₀ ^ 2)) := by
  have hd : 0 < b ^ 2 - b₀ ^ 2 := by nlinarith
  rcases le_or_gt (b ^ 2) (z ^ 2) with hz | hz
  · simp [smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (show b ^ 2 - z ^ 2 ≤ 0 by linarith) hd.le)]
  · have := mul_le_of_le_one_right (sq_nonneg z)
      (smoothTransition.le_one ((b ^ 2 - z ^ 2) / (b ^ 2 - b₀ ^ 2)))
    nlinarith

/-- The factor is positive. -/
theorem capFactor_pos (h0 : 0 ≤ b₀) (h : b₀ < b) (hb : b < 1) (z : ℝ) : 0 < capFactor b₀ b z :=
  inv_pos.2 (sqrt_pos.2 (capFactor_radicand_pos h0 h hb z))

/-- The factor is smooth. -/
theorem contDiff_capFactor (h0 : 0 ≤ b₀) (h : b₀ < b) (hb : b < 1) :
    ContDiff ℝ ∞ (capFactor b₀ b) :=
  ((contDiff_const.sub ((contDiff_id.pow 2).mul (smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)))).sqrt
      fun z => (capFactor_radicand_pos h0 h hb z).ne').inv
        fun z => (sqrt_pos.2 (capFactor_radicand_pos h0 h hb z)).ne'

/-- The factor up to `b₀`. -/
theorem capFactor_of_abs_le (h0 : 0 ≤ b₀) (h : b₀ < b) {z : ℝ} (hz : |z| ≤ b₀) :
    capFactor b₀ b z = (√(1 - z ^ 2))⁻¹ := by
  rw [capFactor, smoothTransition.one_of_one_le, mul_one]
  rw [one_le_div (by nlinarith)]
  nlinarith [sq_abs z, abs_nonneg z]

/-- The derivative of the factor below `b₀`. -/
theorem hasDerivAt_capFactor (h0 : 0 ≤ b₀) (h : b₀ < b) (hb : b < 1) {z : ℝ} (hz : |z| < b₀) :
    HasDerivAt (capFactor b₀ b) (z * capFactor b₀ b z / (1 - z ^ 2)) z := by
  have hpos : 0 < 1 - z ^ 2 := by nlinarith [sq_abs z, abs_nonneg z]
  have heq : capFactor b₀ b =ᶠ[𝓝 z] fun u => (√(1 - u ^ 2))⁻¹ := by
    filter_upwards [(continuous_abs.tendsto z).eventually (eventually_le_nhds hz)] with u hu
    exact capFactor_of_abs_le h0 h hu
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hd := ((((hasDerivAt_id z).pow 2).const_sub 1).sqrt hpos.ne').inv
    (sqrt_pos.2 hpos).ne'
  rw [capFactor_of_abs_le h0 h hz.le]
  refine hd.congr_deriv ?_
  have hs := mul_self_sqrt hpos.le
  have hne := (sqrt_pos.2 hpos).ne'
  simp only [Pi.pow_apply, id_eq, Nat.add_one_sub_one, pow_one, mul_one, Nat.cast_ofNat]
  field_simp
  rw [sq_sqrt hpos.le]

end Knot.AlexanderOne.Chain
