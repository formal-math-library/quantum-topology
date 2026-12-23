/-
The change of coordinates at the corners of the cut.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The corners of the cut

Near the least radius the region is a triangle in the coordinates `(q, X)`, `q + |X| ≤ 1`, with the
edge `|X| = 1 - q`, and the cut is a trapezoid in the coordinates `(r, u)`, `0 ≤ r ≤ c`,
`0 ≤ u ≤ 1`, whose bottom has the length `l`.  The triangle is mapped onto the trapezoid along the
lines `X = const`, the middle of the edge onto the bottom, which is a point if `l = 0`.

## Main definitions and results

* `FarFloer.Sutured.cornerRadius`, `FarFloer.Sutured.cornerPos`: the map.
* `FarFloer.Sutured.exists_corner_eq`, `FarFloer.Sutured.eq_of_corner_eq`: it is bijective off the
  degenerate point.
-/

open Set

namespace FarFloer.Sutured

/-- The height in the trapezoid. -/
noncomputable def cornerRadius (c l q X : ℝ) : ℝ := c * (1 - q / max (1 - |X|) (c / (c + l)))

/-- The position on the horizontal of the trapezoid. -/
noncomputable def cornerPos (c l q X : ℝ) : ℝ :=
  1 / 2 + X * (c + l) / (2 * (l + cornerRadius c l q X))

variable {c l q X : ℝ} (hc : 0 < c) (hl : 0 ≤ l) (hq : 0 ≤ q) (hX : q + |X| ≤ 1)

include hc hl in
theorem corner_max_pos : 0 < max (1 - |X|) (c / (c + l)) :=
  lt_max_of_lt_right (div_pos hc (by linarith))

include hc hl hq hX

theorem cornerRadius_mem : cornerRadius c l q X ∈ Icc 0 c := by
  have hm := corner_max_pos (X := X) hc hl
  have h1 : q / max (1 - |X|) (c / (c + l)) ≤ 1 :=
    (div_le_one hm).2 (by linarith [le_max_left (1 - |X|) (c / (c + l))])
  constructor
  · exact mul_nonneg hc.le (by linarith)
  · exact mul_le_of_le_one_right hc.le (by linarith [div_nonneg hq hm.le])

/-- The horizontal coordinate fits the trapezoid. -/
theorem abs_mul_le_width : |X| * (c + l) ≤ l + cornerRadius c l q X := by
  have hs : 0 < c + l := by linarith
  have hm := corner_max_pos (X := X) hc hl
  rcases le_total (c / (c + l)) (1 - |X|) with h | h
  · have h0 : |X| * (c + l) ≤ l := by
      rw [div_le_iff₀ hs] at h
      linarith
    linarith [(cornerRadius_mem hc hl hq hX).1]
  · rw [cornerRadius, max_eq_right h]
    have e : c * (1 - q / (c / (c + l))) = c - q * (c + l) := by field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_right hX hs.le
    linarith

theorem cornerPos_mem : cornerPos c l q X ∈ Icc 0 1 := by
  have hle := abs_mul_le_width hc hl hq hX
  have hd : 0 ≤ l + cornerRadius c l q X := add_nonneg hl (cornerRadius_mem hc hl hq hX).1
  have hb : |X * (c + l) / (2 * (l + cornerRadius c l q X))| ≤ 1 / 2 := by
    rcases hd.eq_or_lt with h | h
    · rw [← h]
      norm_num
    · rw [abs_div, abs_mul, abs_of_pos (show 0 < c + l by linarith),
        abs_of_pos (show 0 < 2 * (l + cornerRadius c l q X) by linarith),
        div_le_iff₀ (by linarith)]
      linarith
  obtain ⟨h1, h2⟩ := abs_le.1 hb
  constructor <;> rw [cornerPos] <;> linarith

omit hq in
/-- The bottom comes from the middle of the edge. -/
theorem cornerRadius_eq_zero_iff :
    cornerRadius c l q X = 0 ↔ max (1 - |X|) (c / (c + l)) ≤ q := by
  have hm := corner_max_pos (X := X) hc hl
  rw [cornerRadius, mul_eq_zero, or_iff_right hc.ne', sub_eq_zero, eq_comm,
    div_eq_one_iff_eq hm.ne']
  exact ⟨fun h => h.ge, fun h => le_antisymm (by linarith [le_max_left (1 - |X|) (c / (c + l))]) h⟩

omit hq in
/-- Off the bottom the edge goes to the sides. -/
theorem cornerPos_of_edge (he : q + |X| = 1) (hr : cornerRadius c l q X ≠ 0) :
    (0 < X → cornerPos c l q X = 1) ∧ (X < 0 → cornerPos c l q X = 0) := by
  have hs : 0 < c + l := by linarith
  have hlt : q < c / (c + l) := by
    by_contra h
    exact hr ((cornerRadius_eq_zero_iff hc hl hX).2 (max_le (by linarith) (not_lt.1 h)))
  have hwidth : l + cornerRadius c l q X = |X| * (c + l) := by
    rw [cornerRadius, max_eq_right (by linarith)]
    rw [show |X| = 1 - q by linarith]
    field_simp
    ring
  constructor <;> intro h <;> rw [cornerPos, hwidth]
  · rw [abs_of_pos h, mul_comm 2 (X * (c + l)), ← div_div, div_self (mul_ne_zero h.ne' hs.ne')]
    norm_num
  · rw [abs_of_neg h, neg_mul, mul_neg, div_neg, mul_comm 2 (X * (c + l)), ← div_div,
      div_self (mul_ne_zero h.ne hs.ne')]
    norm_num

omit hq hX in
/-- At the top of the trapezoid. -/
theorem corner_of_zero (h0 : q = 0) :
    cornerRadius c l q X = c ∧ cornerPos c l q X = (1 + X) / 2 := by
  have hs : 0 < c + l := by linarith
  have h : cornerRadius c l q X = c := by rw [cornerRadius, h0]; ring
  refine ⟨h, ?_⟩
  rw [cornerPos, h, add_comm l c]
  field_simp

/-- **The map is injective off the degenerate point.** -/
theorem eq_of_corner_eq {q' X' : ℝ} (hq' : 0 ≤ q') (hX' : q' + |X'| ≤ 1)
    (hr : cornerRadius c l q X = cornerRadius c l q' X')
    (hu : 0 < l + cornerRadius c l q X → cornerPos c l q X = cornerPos c l q' X') :
    q = q' ∧ X = X' := by
  have hs : 0 < c + l := by linarith
  rcases (add_nonneg hl (cornerRadius_mem hc hl hq hX).1).eq_or_lt with h | h
  · have hl0 : l = 0 := by linarith [(cornerRadius_mem hc hl hq hX).1]
    have h0 : cornerRadius c l q X = 0 := by linarith
    have h1 := abs_mul_le_width hc hl hq hX
    have h1' := abs_mul_le_width hc hl hq' hX'
    rw [← h, hl0, add_zero] at h1
    rw [← hr, ← h, hl0, add_zero] at h1'
    have hX0 : X = 0 := abs_nonpos_iff.1 (nonpos_of_mul_nonpos_left h1 hc)
    have hX0' : X' = 0 := abs_nonpos_iff.1 (nonpos_of_mul_nonpos_left h1' hc)
    have h2 := (cornerRadius_eq_zero_iff hc hl hX).1 h0
    have h2' := (cornerRadius_eq_zero_iff hc hl hX').1 (hr ▸ h0)
    rw [hX0, abs_zero, sub_zero] at h2
    rw [hX0', abs_zero, sub_zero] at h2'
    rw [hX0, abs_zero] at hX
    rw [hX0', abs_zero] at hX'
    exact ⟨by linarith [le_max_left (1 : ℝ) (c / (c + l))], hX0.trans hX0'.symm⟩
  · have hXX : X = X' := by
      have := hu h
      rw [cornerPos, cornerPos, ← hr] at this
      have h2 := add_left_cancel this
      rw [div_left_inj' (by positivity)] at h2
      exact mul_right_cancel₀ hs.ne' h2
    subst hXX
    refine ⟨?_, rfl⟩
    have hm := corner_max_pos (X := X) hc hl
    have h1 := mul_left_cancel₀ hc.ne' hr
    field_simp at h1
    linarith

omit hq hX in
/-- **The map is surjective.** -/
theorem exists_corner_eq {r u : ℝ} (hr : r ∈ Icc 0 c) (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ q X, 0 ≤ q ∧ q + |X| ≤ 1 ∧ cornerRadius c l q X = r ∧
      (0 < l + r → cornerPos c l q X = u) := by
  have hs : 0 < c + l := by linarith
  set X := (2 * u - 1) * (l + r) / (c + l)
  have hX : |X| ≤ (l + r) / (c + l) := by
    rw [abs_div, abs_of_pos hs, abs_mul, abs_of_nonneg (show 0 ≤ l + r by linarith [hr.1])]
    refine div_le_div_of_nonneg_right (mul_le_of_le_one_left (by linarith [hr.1]) ?_) hs.le
    exact abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hm := corner_max_pos (X := X) hc hl
  set m := max (1 - |X|) (c / (c + l))
  have hrc : 0 ≤ 1 - r / c := by
    rw [sub_nonneg, div_le_one hc]
    exact hr.2
  refine ⟨(1 - r / c) * m, X, mul_nonneg hrc hm.le, ?_, ?_, ?_⟩
  · rw [← le_sub_iff_add_le, mul_max_of_nonneg _ _ hrc, max_le_iff]
    constructor
    · refine mul_le_of_le_one_left ?_ (by linarith [div_nonneg hr.1 hc.le])
      have : (l + r) / (c + l) ≤ 1 := (div_le_one hs).2 (by linarith [hr.2])
      linarith
    · have e : (1 - r / c) * (c / (c + l)) = 1 - (l + r) / (c + l) := by
        field_simp
        ring
      rw [e]
      linarith
  · show c * (1 - (1 - r / c) * m / m) = r
    rw [mul_div_cancel_right₀ _ hm.ne']
    field_simp
    ring
  · intro hlr
    have e : cornerRadius c l ((1 - r / c) * m) X = r := by
      show c * (1 - (1 - r / c) * m / m) = r
      rw [mul_div_cancel_right₀ _ hm.ne']
      field_simp
      ring
    rw [cornerPos, e]
    simp only [X]
    field_simp
    ring

end FarFloer.Sutured
