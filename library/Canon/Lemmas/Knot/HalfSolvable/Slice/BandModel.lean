/-
The planar model of a band that ends on the boundary circle of a tube.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The planar model of a band

In the coordinates `x + i y` of the discs of a tube of radius `r` about the boundary of a surface,
the surface is the half-line `y = 0 ≤ x`.  A band about the part of the surface outside the tube is
given by two homeomorphisms: `Knot.SliceBand.tilt μ`, of the line onto `(-1, 1)`, which goes from
`sin ∘ arctan` at `μ = 0` to `s ↦ s / (1 + |s|)` at `μ = 1`, and, at each level `r u`, the shift
`Knot.SliceBand.shift b r` of the half-line onto the part outside the tube, the identity from `b`
on.
-/

open Set

noncomputable section

namespace Knot.SliceBand

/-- The family of homeomorphisms of the line onto `(-1, 1)`. -/
def tilt (μ s : ℝ) : ℝ := s / √(1 + 2 * μ * |s| + s ^ 2)

/-- The inverse of the family. -/
def untilt (μ u : ℝ) : ℝ := u * (μ * |u| + √((μ * u) ^ 2 + (1 - u ^ 2))) / (1 - u ^ 2)

/-- The number under the root is positive. -/
theorem tilt_den_pos {μ : ℝ} (hμ : 0 ≤ μ) (s : ℝ) : 0 < 1 + 2 * μ * |s| + s ^ 2 := by
  positivity

/-- The family is continuous. -/
theorem continuousOn_tilt :
    ContinuousOn (fun q : ℝ × ℝ => tilt q.1 q.2) (Ici 0 ×ˢ univ) := by
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq => ?_
  exact (Real.sqrt_pos.2 (tilt_den_pos hq.1 q.2)).ne'

/-- The family takes its values in `(-1, 1)`. -/
theorem abs_tilt_lt_one {μ : ℝ} (hμ : 0 ≤ μ) (s : ℝ) : |tilt μ s| < 1 := by
  have h := Real.sqrt_pos.2 (tilt_den_pos hμ s)
  rw [tilt, abs_div, abs_of_pos h, div_lt_one h, Real.lt_sqrt (abs_nonneg s), sq_abs]
  have : 0 ≤ μ * |s| := by positivity
  linarith

/-- The family has the inverse `untilt`. -/
theorem untilt_tilt {μ : ℝ} (hμ : 0 ≤ μ) (s : ℝ) : untilt μ (tilt μ s) = s := by
  have hD := tilt_den_pos hμ s
  set d := √(1 + 2 * μ * |s| + s ^ 2) with hd
  have hd0 : 0 < d := Real.sqrt_pos.2 hD
  have hd2 : d ^ 2 = 1 + 2 * μ * |s| + s ^ 2 := Real.sq_sqrt hD.le
  have h1 : (μ * (s / d)) ^ 2 + (1 - (s / d) ^ 2) = ((1 + μ * |s|) / d) ^ 2 := by
    field_simp
    rw [hd2]
    have := sq_abs s
    ring_nf
    nlinarith [this]
  have h2 : (1 : ℝ) - (s / d) ^ 2 = (1 + 2 * μ * |s|) / d ^ 2 := by
    field_simp
    linarith
  have h3 : (0 : ℝ) < 1 + 2 * μ * |s| := by positivity
  rw [untilt, tilt, ← hd, h1, Real.sqrt_sq (by positivity), abs_div, abs_of_pos hd0, h2]
  field_simp
  ring

/-- The family is injective. -/
theorem injective_tilt {μ : ℝ} (hμ : 0 ≤ μ) : Function.Injective (tilt μ) :=
  Function.LeftInverse.injective (untilt_tilt hμ)

/-- The family maps onto `(-1, 1)`. -/
theorem tilt_untilt {μ u : ℝ} (hμ : 0 ≤ μ) (hu : |u| < 1) : tilt μ (untilt μ u) = u := by
  have hu2 : 0 < 1 - u ^ 2 := by
    nlinarith [sq_abs u, abs_nonneg u]
  set e := √((μ * u) ^ 2 + (1 - u ^ 2)) with he
  have he2 : e ^ 2 = (μ * u) ^ 2 + (1 - u ^ 2) := Real.sq_sqrt (by positivity)
  have he0 : 0 < e := Real.sqrt_pos.2 (by positivity)
  have hA : 0 < μ * |u| + e := by positivity
  have habs : |untilt μ u| = |u| * (μ * |u| + e) / (1 - u ^ 2) := by
    rw [untilt, ← he, abs_div, abs_mul, abs_of_pos hA, abs_of_pos hu2]
  have hD : 1 + 2 * μ * |untilt μ u| + untilt μ u ^ 2 =
      ((μ * |u| + e) / (1 - u ^ 2)) ^ 2 := by
    rw [← sq_abs (untilt μ u), habs]
    field_simp
    have := sq_abs u
    ring_nf
    ring_nf at he2
    rw [this]
    have h4 : |u| ^ 3 = |u| * u ^ 2 := by rw [pow_succ' |u| 2, this]
    have h5 : |u| ^ 4 = u ^ 2 * u ^ 2 := by rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, this]
    rw [h4]
    nlinarith [he2]
  rw [tilt, hD, Real.sqrt_sq (by positivity), untilt, ← he]
  field_simp

/-- The inverse is continuous. -/
theorem continuousOn_untilt :
    ContinuousOn (fun q : ℝ × ℝ => untilt q.1 q.2) {q | |q.2| < 1} := by
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq => ?_
  have : 0 < 1 - q.2 ^ 2 := by nlinarith [sq_abs q.2, abs_nonneg q.2, show |q.2| < 1 from hq]
  exact this.ne'

/-- At the parameter `0` the family is the sine of the arc tangent. -/
theorem tilt_zero (s : ℝ) : tilt 0 s = Real.sin (Real.arctan s) := by
  simp [tilt, Real.sin_arctan]

/-- The cosine of the angle of the band on the tube. -/
theorem sqrt_one_sub_tilt_zero_sq (s : ℝ) :
    √(1 - tilt 0 s ^ 2) = Real.cos (Real.arctan s) := by
  rw [tilt_zero, ← Real.cos_sq', Real.sqrt_sq (Real.cos_arctan_pos s).le]

/-- At the parameter `1` the family is `s ↦ s / (1 + |s|)`. -/
theorem tilt_one (s : ℝ) : tilt 1 s = s / (1 + |s|) := by
  rw [tilt, show 1 + 2 * 1 * |s| + s ^ 2 = (1 + |s|) ^ 2 by rw [← sq_abs s]; ring,
    Real.sqrt_sq (by positivity)]

/-- The weight that falls from `1` at `0` to `0` at `b`. -/
def fade (b x : ℝ) : ℝ := max 0 (1 - x / b)

/-- The shift of the half-line at level `u` out of the disc of radius `r`. -/
def shift (b r x u : ℝ) : ℝ := x + fade b x * (r * √(1 - u ^ 2))

/-- The weight is continuous. -/
theorem continuous_fade (b : ℝ) : Continuous (fade b) := by
  unfold fade
  fun_prop

/-- The weight is one at `0`. -/
theorem fade_zero (b : ℝ) : fade b 0 = 1 := by simp [fade]

/-- The weight vanishes from `b` on. -/
theorem fade_of_le {b x : ℝ} (hb : 0 < b) (h : b ≤ x) : fade b x = 0 :=
  max_eq_left (by rw [sub_nonpos, one_le_div hb]; exact h)

/-- The weight is not negative. -/
theorem fade_nonneg (b x : ℝ) : 0 ≤ fade b x := le_max_left _ _

/-- The weight is at most one on the half-line. -/
theorem fade_le_one {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) : fade b x ≤ 1 :=
  max_le zero_le_one (by linarith [div_nonneg hx hb.le])

/-- The weight below `b`. -/
theorem fade_of_lt {b x : ℝ} (hb : 0 < b) (h : x < b) : fade b x = 1 - x / b :=
  max_eq_right (by rw [sub_nonneg, div_le_one hb]; exact h.le)

/-- The shift is continuous. -/
theorem continuous_shift (b r : ℝ) : Continuous fun q : ℝ × ℝ => shift b r q.1 q.2 :=
  continuous_fst.add (((continuous_fade b).comp continuous_fst).mul (by fun_prop))

variable {b r : ℝ} (hr : 0 < r) (hb : r < b)

/-- The shift fixes the points from `b` on. -/
theorem shift_of_le {b r x u : ℝ} (hb : 0 < b) (h : b ≤ x) : shift b r x u = x := by
  rw [shift, fade_of_le hb h, zero_mul, add_zero]

/-- The shift of `0` is the point of the circle. -/
theorem shift_zero (b r u : ℝ) : shift b r 0 u = r * √(1 - u ^ 2) := by
  rw [shift, fade_zero, one_mul, zero_add]

omit hb in
/-- The shift does not decrease. -/
theorem le_shift (hr : 0 ≤ r) (x u : ℝ) : x ≤ shift b r x u :=
  le_add_of_nonneg_right (mul_nonneg (fade_nonneg b x) (by positivity))

omit hb in
/-- The height of the circle is at most the radius. -/
theorem radius_mul_sqrt_le (hr : 0 ≤ r) (u : ℝ) : r * √(1 - u ^ 2) ≤ r :=
  mul_le_of_le_one_right hr (Real.sqrt_le_one.2 (by nlinarith))

include hr hb

/-- The shift below `b`. -/
theorem shift_of_lt {x : ℝ} (h : x < b) (u : ℝ) :
    shift b r x u = x * (1 - r * √(1 - u ^ 2) / b) + r * √(1 - u ^ 2) := by
  rw [shift, fade_of_lt (hr.trans hb) h]
  ring

/-- The shift keeps the side of `b`. -/
theorem shift_lt_iff {x : ℝ} (u : ℝ) : shift b r x u < b ↔ x < b := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra h'
    rw [shift_of_le (hr.trans hb) (not_lt.1 h')] at h
    exact h' h
  · have hA := radius_mul_sqrt_le hr.le u
    have hb0 := hr.trans hb
    have h1 : (0 : ℝ) < 1 - r * √(1 - u ^ 2) / b := by
      rw [sub_pos, div_lt_one hb0]
      linarith
    rw [shift_of_lt hr hb h]
    calc _ < b * (1 - r * √(1 - u ^ 2) / b) + r * √(1 - u ^ 2) := by
          linarith [mul_lt_mul_of_pos_right h h1]
      _ = b := by field_simp; ring

/-- The shift is injective. -/
theorem shift_injective (u : ℝ) : Function.Injective fun x => shift b r x u := by
  intro x y h
  simp only at h
  have hb0 := hr.trans hb
  by_cases hx : x < b
  · have hy : y < b := by rwa [← shift_lt_iff hr hb u, ← h, shift_lt_iff hr hb u]
    rw [shift_of_lt hr hb hx, shift_of_lt hr hb hy, add_left_inj] at h
    refine mul_right_cancel₀ (ne_of_gt ?_) h
    rw [sub_pos, div_lt_one hb0]
    linarith [radius_mul_sqrt_le hr.le u]
  · have hy : ¬y < b := by rwa [← shift_lt_iff hr hb u, ← h, shift_lt_iff hr hb u]
    rwa [shift_of_le hb0 (not_lt.1 hx), shift_of_le hb0 (not_lt.1 hy)] at h

/-- The shift lands outside the disc. -/
theorem radius_mul_sqrt_le_shift {x : ℝ} (hx : 0 ≤ x) (u : ℝ) :
    r * √(1 - u ^ 2) ≤ shift b r x u := by
  have hA := radius_mul_sqrt_le hr.le u
  by_cases h : x < b
  · rw [shift_of_lt hr hb h]
    refine le_add_of_nonneg_left (mul_nonneg hx ?_)
    rw [sub_nonneg, div_le_one (hr.trans hb)]
    linarith
  · rw [shift_of_le (hr.trans hb) (not_lt.1 h)]
    linarith [not_lt.1 h]

/-- Only `0` lands on the circle. -/
theorem radius_mul_sqrt_lt_shift {x : ℝ} (hx : 0 < x) (u : ℝ) :
    r * √(1 - u ^ 2) < shift b r x u := by
  have hA := radius_mul_sqrt_le hr.le u
  by_cases h : x < b
  · rw [shift_of_lt hr hb h]
    refine lt_add_of_pos_left _ (mul_pos hx ?_)
    rw [sub_pos, div_lt_one (hr.trans hb)]
    linarith
  · rw [shift_of_le (hr.trans hb) (not_lt.1 h)]
    linarith [not_lt.1 h]

/-- Every point outside the disc is a shift. -/
theorem exists_shift_eq {x' : ℝ} (u : ℝ) (h : r * √(1 - u ^ 2) ≤ x') :
    ∃ x, 0 ≤ x ∧ shift b r x u = x' := by
  have hb0 := hr.trans hb
  have hA := radius_mul_sqrt_le hr.le u
  have hA0 : 0 ≤ r * √(1 - u ^ 2) := by positivity
  by_cases h' : x' < b
  · have h1 : (0 : ℝ) < 1 - r * √(1 - u ^ 2) / b := by
      rw [sub_pos, div_lt_one hb0]
      linarith
    set c := r * √(1 - u ^ 2) with hc
    refine ⟨(x' - c) / (1 - c / b), div_nonneg (by linarith) h1.le, ?_⟩
    have hlt : (x' - c) / (1 - c / b) < b := by
      rw [div_lt_iff₀ h1]
      field_simp
      linarith
    rw [shift_of_lt hr hb hlt, ← hc, div_mul_cancel₀ _ h1.ne', sub_add_cancel]
  · exact ⟨x', hA0.trans h, shift_of_le hb0 (not_lt.1 h')⟩

end Knot.SliceBand
