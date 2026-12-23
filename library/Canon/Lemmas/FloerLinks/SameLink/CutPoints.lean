/-
Neighbouring cuts of the unit interval.
-/
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Defs

/-!
# Cuts of the unit interval

A finite set of parameters that holds `0` and `1` cuts the unit interval into intervals; after a
parameter comes the next cut, and before it the last one.

## Main definitions

* `FloerLinks.SameLink.nextCut`, `FloerLinks.SameLink.lastCut`: the neighbours.
-/

open Set

noncomputable section

namespace FloerLinks.SameLink

/-- The least cut above `x`; `1` when there is none. -/
def nextCut (A : Finset ℝ) (x : ℝ) : ℝ :=
  if h : (A.filter (x < ·)).Nonempty then (A.filter (x < ·)).min' h else 1

/-- The greatest cut below `s`; `0` when there is none. -/
def lastCut (A : Finset ℝ) (s : ℝ) : ℝ :=
  if h : (A.filter (· < s)).Nonempty then (A.filter (· < s)).max' h else 0

variable {A : Finset ℝ} {x s : ℝ}

/-- Below one there is a next cut, and none between. -/
theorem nextCut_spec (h1 : (1 : ℝ) ∈ A) (hx : x < 1) :
    nextCut A x ∈ A ∧ x < nextCut A x ∧ ∀ y ∈ A, y ≤ x ∨ nextCut A x ≤ y := by
  have h : (A.filter (x < ·)).Nonempty := ⟨1, Finset.mem_filter.2 ⟨h1, hx⟩⟩
  obtain ⟨hm, hl⟩ := Finset.mem_filter.1 ((A.filter (x < ·)).min'_mem h)
  rw [nextCut, dif_pos h]
  exact ⟨hm, hl, fun y hy => (le_or_gt y x).imp_right fun hxy =>
    Finset.min'_le _ y (Finset.mem_filter.2 ⟨hy, hxy⟩)⟩

/-- Above zero there is a last cut, and none between. -/
theorem lastCut_spec (h0 : (0 : ℝ) ∈ A) (hs : 0 < s) :
    lastCut A s ∈ A ∧ lastCut A s < s ∧ ∀ y ∈ A, y ≤ lastCut A s ∨ s ≤ y := by
  have h : (A.filter (· < s)).Nonempty := ⟨0, Finset.mem_filter.2 ⟨h0, hs⟩⟩
  obtain ⟨hm, hl⟩ := Finset.mem_filter.1 ((A.filter (· < s)).max'_mem h)
  rw [lastCut, dif_pos h]
  exact ⟨hm, hl, fun y hy => (lt_or_ge y s).imp_left fun hys =>
    Finset.le_max' _ y (Finset.mem_filter.2 ⟨hy, hys⟩)⟩

/-- The next cut above a cut `x` is `y` when none lies between. -/
theorem nextCut_eq {y : ℝ} (h1 : (1 : ℝ) ∈ A) (hy : y ∈ A) (hxy : x < y) (hx : x < 1)
    (hbet : ∀ z ∈ A, z ≤ x ∨ y ≤ z) : nextCut A x = y := by
  obtain ⟨hm, hl, hb⟩ := nextCut_spec h1 hx
  exact le_antisymm ((hb y hy).resolve_left (not_le.2 hxy))
    ((hbet _ hm).resolve_left (not_le.2 hl))

end FloerLinks.SameLink
