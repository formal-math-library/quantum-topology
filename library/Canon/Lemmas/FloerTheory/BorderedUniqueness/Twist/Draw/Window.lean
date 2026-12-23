/-
The period to the right of the copy in a fingered twisted collar.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Draw.Parameters

/-!
# The window to the right of the copy

Above the loop every point off the copy has a unique translate `(t, y)` with
`turned y < t < 1 + turned y`.  The only new curve in this window is the finger, between its far
side and its near one.  Over the interval from `1` to `2` the two sides are the graphs of `farH`
and `nearH`.

## Main results

* `FloerTheory.BorderedUniqueness.FingerDrawing.existsUnique_window`: the translates.
* `FloerTheory.BorderedUniqueness.FingerDrawing.IsKnots.mem_lowerCurves_window`: the curves there.
-/

open Set

noncomputable section

namespace FloerTheory.BorderedUniqueness.FingerDrawing

/-- The window above the loop. -/
def window : Set (ℝ × ℝ) :=
  {p | 0 < p.2 ∧ turned p.2 < p.1 ∧ p.1 < 1 + turned p.2}

/-- Off the copy, a point has one translate in the window. -/
theorem existsUnique_window {t y : ℝ} (hy : 0 < y) (h : ∀ i : ℤ, t + i ≠ turned y) :
    ∃! i : ℤ, (t + i, y) ∈ window := by
  have h1 := Int.floor_le (turned y - t)
  have h2 := Int.lt_floor_add_one (turned y - t)
  refine ⟨⌊turned y - t⌋ + 1, ⟨hy, ?_, ?_⟩, fun j hj => ?_⟩
  · simp only [Int.cast_add, Int.cast_one]
    linarith
  · simp only [Int.cast_add, Int.cast_one]
    refine lt_of_le_of_ne (by linarith) fun e => h ⌊turned y - t⌋ (by linarith)
  · obtain ⟨-, a, b⟩ := hj
    simp only at a b
    have : ⌊turned y - t⌋ = j - 1 := Int.floor_eq_iff.2
      ⟨by push_cast; linarith, by push_cast; linarith⟩
    omega

/-- Two translates in the window are equal. -/
theorem eq_zero_of_mem_window {t y : ℝ} {i : ℤ} (h : (t, y) ∈ window)
    (h' : (t + i, y) ∈ window) : i = 0 := by
  obtain ⟨-, a, b⟩ := h
  obtain ⟨-, a', b'⟩ := h'
  simp only at a b a' b'
  have : |(i : ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  exact Int.abs_lt_one_iff.1 (mod_cast this)

variable {n R : ℕ} {θ : ℕ → ℝ}

/-- The translates of the finger are on the new curves. -/
theorem mem_lowerCurves_of_mem_raisedFinger {t y : ℝ} {i : ℤ}
    (h : (t + i, y) ∈ raisedFinger n R θ) : (t, y) ∈ lowerCurves n R θ :=
  ⟨i, .inr (.inr h)⟩

namespace IsKnots

variable (h : IsKnots n R θ)
include h

/-- The finger is not left of its far side. -/
theorem farT_le_of_mem {t y : ℝ} (hp : (t, y) ∈ raisedFinger n R θ) : farT n R θ y ≤ t := by
  rcases hp with ⟨-, hy, e | e⟩ | ⟨-, hl, -⟩
  · exact e.ge
  · exact (h.farT_lt_nearT hy).le.trans e.ge
  · exact hl

/-- The finger is not right of its near side. -/
theorem le_nearT_of_mem {t y : ℝ} (hp : (t, y) ∈ raisedFinger n R θ) : t ≤ nearT n R θ y := by
  rcases hp with ⟨-, hy, e | e⟩ | ⟨-, -, hr⟩
  · exact e.le.trans (h.farT_lt_nearT hy).le
  · exact e.le
  · exact hr

/-- In the window the new curves are the finger. -/
theorem mem_lowerCurves_window {t y : ℝ} (hw : (t, y) ∈ window) :
    (t, y) ∈ lowerCurves n R θ ↔ (t, y) ∈ raisedFinger n R θ := by
  refine ⟨?_, fun hp => mem_lowerCurves_of_mem_raisedFinger (i := 0) (by simpa using hp)⟩
  obtain ⟨hy, a, b⟩ := hw
  simp only at hy a b
  rintro ⟨i, ⟨e, -⟩ | e | e⟩
  · exact absurd e hy.ne'
  · simp only at e
    have h1 : (-1 : ℝ) < i := by linarith
    have h2 : (i : ℝ) < 0 := by linarith
    norm_cast at h1 h2
    omega
  · simp only at e
    obtain ⟨he, -⟩ := h.mem_Icc_of_mem_raisedFinger e
    have hf := h.farT_le_of_mem e
    have hn := h.le_nearT_of_mem e
    have hf' := (h.lt_farT hy.le).1
    have hn' := h.nearT_lt hy.le
    have h1 : (-1 : ℝ) < i := by linarith
    have h2 : (i : ℝ) < 1 := by linarith
    norm_cast at h1 h2
    obtain rfl : i = 0 := by omega
    simpa using e

/-- A point of the window off the finger, above it or beside it. -/
theorem notMem_raisedFinger {t y : ℝ}
    (hp : top n R θ < y ∨ t < farT n R θ y ∨ nearT n R θ y < t) :
    (t, y) ∉ raisedFinger n R θ := fun hm => by
  rcases hp with hp | hp | hp
  · exact hp.not_ge (h.mem_Icc_of_mem_raisedFinger hm).2.2
  · exact hp.not_ge (h.farT_le_of_mem hm)
  · exact hp.not_ge (h.le_nearT_of_mem hm)

omit h in
/-- Inside the finger there are no curves. -/
theorem notMem_raisedFinger_inside {t y : ℝ} (hy : y < top n R θ) (hl : farT n R θ y < t)
    (hr : t < nearT n R θ y) : (t, y) ∉ raisedFinger n R θ := by
  rintro (⟨-, -, e | e⟩ | ⟨e, -, -⟩)
  · exact hl.ne' e
  · exact hr.ne e
  · exact hy.ne e

theorem lean_lt_one : lean n R θ < 1 := by
  linarith [h.lean_le, h.margins.1, h.margins.2.1, h.margins.2.2.1, h.margins.2.2.2.2.2.2.1]

theorem farH_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    farH n R θ t ∈ Ioo (1 / 4 : ℝ) 1 := by
  obtain ⟨hw, h1, h2, -, -, -, h6, -⟩ := h.margins
  have := h.lean_pos
  have := h.lean_le
  unfold farH
  constructor
  · rw [lt_div_iff₀ (by linarith)]
    linarith [ht.1]
  · rw [div_lt_one (by linarith)]
    linarith [ht.2]

theorem monotone_nearH : Monotone (nearH n R θ) := fun s t hst =>
  div_le_div_of_nonneg_right (by linarith) (by linarith [h.lean_lt_one])

/-- The far side over `t + 1`. -/
theorem farT_farH {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hy : farH n R θ t ≤ 1 / 2) :
    farT n R θ (farH n R θ t) = t + 1 := by
  rw [farT, turned_of_mem ⟨(h.farH_mem ht).1.le, hy⟩]
  have e : farH n R θ t * (4 + lean n R θ) = t + 2 - root n θ + 2 * width n R θ :=
    div_mul_cancel₀ _ (by linarith [h.lean_pos])
  linarith

/-- The far side is to the right of a point above it. -/
theorem lt_farT_of_farH_lt {t y : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hy : farH n R θ t ≤ 1 / 2)
    (hlt : farH n R θ t < y) : t + 1 < farT n R θ y :=
  h.farT_farH ht hy ▸ h.strictMono_farT hlt

/-- The far side is to the left of a point below it. -/
theorem farT_lt_of_lt_farH {t y : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hy : y ≤ 1 / 2)
    (hlt : y < farH n R θ t) : farT n R θ y < t + 1 := by
  by_contra! hc
  have hl := h.lean_pos
  have e : farH n R θ t * (4 + lean n R θ) = t + 2 - root n θ + 2 * width n R θ :=
    div_mul_cancel₀ _ (by linarith)
  have := mul_lt_mul_of_pos_right hlt (show (0 : ℝ) < 4 + lean n R θ by linarith)
  rcases le_total y (1 / 4) with h1 | h1
  · rw [farT, turned_of_le h1] at hc
    obtain ⟨hw, -, h2, -⟩ := h.margins
    linarith [mul_le_mul_of_nonneg_left h1 hl.le, h.lean_le, ht.1]
  · rw [farT, turned_of_mem ⟨h1, hy⟩] at hc
    linarith

/-- The near side is to the left of a point below it. -/
theorem nearT_lt_of_lt_nearH {t y : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h0 : 0 ≤ y) (hy : y ≤ 1 / 2)
    (hlt : y < nearH n R θ t) : nearT n R θ y < t + 1 := by
  by_contra! hc
  have hl := h.lean_lt_one
  have e : nearH n R θ t * (4 - lean n R θ) = t + 2 - root n θ - 2 * width n R θ :=
    div_mul_cancel₀ _ (by linarith)
  have := mul_lt_mul_of_pos_right hlt (show (0 : ℝ) < 4 - lean n R θ by linarith)
  rcases le_or_gt y (1 / 4) with h1 | h1
  · rw [nearT, turned_of_le h1] at hc
    obtain ⟨hw, -, h2, -⟩ := h.margins
    linarith [mul_nonneg h.lean_pos.le h0, ht.1]
  · rw [nearT, turned_of_mem ⟨h1.le, hy⟩] at hc
    linarith

/-- The near side is to the right of a point above it. -/
theorem lt_nearT_of_nearH_lt {t y : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hy : y ≤ 1 / 2)
    (hlt : nearH n R θ t < y) : t + 1 < nearT n R θ y := by
  have hl := h.lean_lt_one
  have hy4 : 1 / 4 < y := by
    have := (h.copyH_lt_nearH_lt_farH ht).1
    rw [copyH] at this
    linarith [ht.1]
  have e : nearH n R θ t * (4 - lean n R θ) = t + 2 - root n θ - 2 * width n R θ :=
    div_mul_cancel₀ _ (by linarith)
  have := mul_lt_mul_of_pos_right hlt (show (0 : ℝ) < 4 - lean n R θ by linarith)
  rw [nearT, turned_of_mem ⟨hy4.le, hy⟩]
  linarith

end IsKnots

end FloerTheory.BorderedUniqueness.FingerDrawing

end
