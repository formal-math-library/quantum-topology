/-
The legs of a row of feet, one by one.
-/
import Canon.Lemmas.FurtherNotions.KirbyFullness.FootFrames
import Canon.Lemmas.FurtherNotions.KirbyStack.Slab
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardLegs

/-!
# The legs of a row of feet, one by one

The handles of a row of feet are numbered from left to right, and so are the legs of a foot.

## Main definitions

* `FurtherNotions.RelativeHandlebody.rowHandle r z i`: the handle `i` of a row.
* `FurtherNotions.RelativeHandlebody.legNumber r k i top`: the number of legs above or below its feet.

## Main results

* `FurtherNotions.RelativeHandlebody.mem_rowLegs_iff`: the points of the legs.
-/

open Set Metric
open RibbonGraphB (outward)

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The first `r` handles of a row stand at its height, the others higher. -/
def rowLift (r i : ℕ) : ℝ :=
  if i < r then 0 else 1 / 2

/-- A handle of a row stands at most `1 / 2` above the height of the row. -/
theorem rowLift_mem (r i : ℕ) : rowLift r i ∈ Icc (0 : ℝ) (1 / 2) := by
  rw [rowLift]
  split_ifs <;> norm_num

/-- The handle `i` of a row of feet at the height `z`. -/
def rowHandle (r : ℕ) (z : ℝ) (i : ℕ) : AttachingMap :=
  standardFoot i (z + rowLift r i)

/-- The handles of a row are numbered by the numbers less than `r + m`. -/
theorem mem_rowFeet_iff {r m : ℕ} {z : ℝ} {φ : AttachingMap} :
    φ ∈ rowFeet r m z ↔ ∃ i < r + m, φ = rowHandle r z i := by
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨i, by omega, by rw [rowHandle, rowLift, if_pos hi, add_zero]⟩
    · exact ⟨r + i, by omega, by rw [rowHandle, rowLift, if_neg (by omega)]⟩
  · rintro ⟨i, hi, rfl⟩
    rw [rowHandle, rowLift]
    split_ifs with h
    · exact Or.inl ⟨i, h, by rw [add_zero]⟩
    · exact Or.inr ⟨i - r, by omega, by rw [show r + (i - r) = i by omega]⟩

/-- The number of legs above (`top = true`) or below each foot of the handle `i` of a row. -/
def legNumber (r : ℕ) (k : ℕ → ℕ) (i : ℕ) (top : Bool) : ℕ :=
  if i < r then 1 else if top then k (i - r) else 0

/-- The place of the leg `j` above or below a foot `e`, measured from the middle of this foot. -/
def legPlace (n : ℕ) (e : Bool) (j : ℕ) : ℝ :=
  (if e then -1 else 1) * offset n j

/-- The legs lie within `3 / 16` of the middle of their foot. -/
theorem abs_legPlace_lt {n j : ℕ} (e : Bool) (hj : j < n) : |legPlace n e j| < 3 / 16 := by
  have h := abs_offset_lt hj
  cases e <;> simpa [legPlace] using h

/-- Different legs of a foot have different places. -/
theorem legPlace_injective {n i j : ℕ} {e : Bool} (h : legPlace n e i = legPlace n e j) :
    i = j := by
  refine offset_injective (n := n) ?_
  cases e <;> simpa [legPlace] using h

/-- The horizontal coordinate of a standard foot. -/
def footPlace (i : ℕ) (e : Bool) : ℝ :=
  ((2 * i + e.toNat : ℕ) : ℝ) + 1 / 2

/-- The points inside the unit sphere of a standard foot. -/
theorem mem_standardFoot_image_ball_iff {i : ℕ} {z : ℝ} {e : Bool} {p : Space} :
    p ∈ standardFoot i z e '' ball 0 1 ↔
      (p 0 - footPlace i e) ^ 2 + p 1 ^ 2 + (p 2 - z) ^ 2 < 1 / 64 := by
  have key : ∀ v : Space, ‖v‖ ^ 2 = 64 * distSq (2 * i + e.toNat) z (standardFoot i z e v) :=
    fun v => by
      rw [← norm_footCoord_sq]
      congr 2
      ext l
      cases e <;> fin_cases l <;> simp [standardFoot, footCoord] <;> ring
  have h1 : ∀ v : Space, v ∈ ball (0 : Space) 1 ↔ ‖v‖ ^ 2 < 1 := fun v => by
    rw [mem_ball_zero_iff, sq_lt_one_iff₀ (norm_nonneg v)]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [h1, key, distSq] at hv
    rw [footPlace]
    linarith
  · intro h
    refine ⟨footCoord i z e p, ?_, standardFoot_footCoord i z e p⟩
    rw [h1, norm_footCoord_sq, distSq]
    rw [footPlace] at h
    linarith

/-- **The legs of a row**, one by one. -/
theorem mem_rowLegs_iff {r m : ℕ} {k : ℕ → ℕ} {z : ℝ} {p : Space} (hp : |p 2 - z| ≤ 1) :
    p ∈ rowLegs r m k z ↔ ∃ i < r + m, ∃ e top, ∃ j < legNumber r k i top, p 1 = 0 ∧
      0 < outward top * (p 2 - z - rowLift r i) ∧ p 0 = footPlace i e +
        legPlace (legNumber r k i top) e j * spread (outward top * (p 2 - z - rowLift r i)) := by
  have hlegs : ∀ {i n : ℕ} {q : Space}, q ∈ legs i n 0 ↔ ∃ e, ∃ j < n, q 1 = 0 ∧ 0 < q 2 ∧
      q 0 = footPlace i e + legPlace n e j * spread (q 2) := fun {i n q} => by
    simp only [mem_legs_iff, zero_mul, abs_nonpos_iff, legPlace, footPlace, mul_assoc]
    exact ⟨fun ⟨j, e, h1, h2, h3⟩ => ⟨e, j, j.2, h2, h1, h3⟩,
      fun ⟨e, j, hj, h2, h1, h3⟩ => ⟨⟨j, hj⟩, e, h1, h2, h3⟩⟩
  rw [abs_le] at hp
  constructor
  · rintro (⟨q, ⟨-, ⟨i, hi, hq⟩ | ⟨i, hi, hq⟩⟩, rfl⟩ | ⟨-, i, hi, hq⟩)
    · obtain ⟨e, j, hj, h1, h2, h3⟩ := hlegs.1 hq
      refine ⟨i, by omega, e, true, j, ?_⟩
      simpa [legNumber, rowLift, hi, outward, hj, h1, h2] using h3
    · obtain ⟨e, j, hj, h1, h2, h3⟩ := hlegs.1 hq
      refine ⟨r + i, by omega, e, true, j, ?_⟩
      simp only [raise_apply_zero, raise_apply_one, raise_apply_two] at h1 h2 h3
      have h4 : q 2 + -1 / 2 = q 2 - 1 / 2 := by ring
      rw [h4] at h2 h3
      simpa [legNumber, rowLift, outward, hj, h1, -one_div] using ⟨by linarith, h3⟩
    · obtain ⟨e, j, hj, h1, h2, h3⟩ := hlegs.1 hq
      refine ⟨i, by omega, e, false, j, ?_⟩
      simp only [Matrix.cons_val] at h1 h2 h3
      have h4 : -(p 2 - z) = z - p 2 := by ring
      simpa [legNumber, rowLift, hi, outward, hj, h1, h4] using ⟨by linarith, h3⟩
  · rintro ⟨i, hi, e, top, j, hj, h1, h2, h3⟩
    by_cases hir : i < r
    · simp only [legNumber, rowLift, if_pos hir, sub_zero] at hj h2 h3
      cases top
      · refine Or.inr ⟨by linarith, i, hir, hlegs.2 ⟨e, j, hj, ?_⟩⟩
        have h4 : outward false * (p 2 - z) = z - p 2 := by simp [outward]
        rw [h4] at h2 h3
        exact ⟨h1, h2, h3⟩
      · have h4 : outward true * (p 2 - z) = p 2 - z := by simp [outward]
        rw [h4] at h2 h3
        refine Or.inl ⟨raise (-z) p, ⟨?_, Or.inl ⟨i, hir, hlegs.2 ⟨e, j, hj, ?_⟩⟩⟩, ?_⟩
        · rw [raise_apply_two]
          linarith
        · rw [raise_apply_zero, raise_apply_one, raise_apply_two, ← sub_eq_add_neg]
          exact ⟨h1, h2, h3⟩
        · rw [raise_raise, neg_add_cancel, raise_zero, id]
    · cases top
      · simp [legNumber, hir] at hj
      have h4 : outward true * (p 2 - z - rowLift r i) = p 2 + -z + -1 / 2 := by
        rw [rowLift, if_neg hir]
        simp [outward]
        ring
      rw [h4] at h2 h3
      simp only [legNumber, if_neg hir, if_true] at hj h3
      refine Or.inl ⟨raise (-z) p, ⟨?_, Or.inr ⟨i - r, by omega, hlegs.2 ⟨e, j, hj, ?_⟩⟩⟩, ?_⟩
      · rw [raise_apply_two]
        linarith
      · rw [show r + (i - r) = i by omega]
        simp only [raise_apply_zero, raise_apply_one, raise_apply_two]
        exact ⟨h1, h2, h3⟩
      · rw [raise_raise, neg_add_cancel, raise_zero, id]

end FurtherNotions.RelativeHandlebody

end
