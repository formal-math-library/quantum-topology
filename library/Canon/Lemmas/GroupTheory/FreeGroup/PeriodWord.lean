/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.List.Rotate
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Words of periodic sequences

A sequence of letters that is indexed by the integers and periodic has a word: the letters of one
period. This file compares the sequence with its word.

## Main statements

* `FreeGroup.isCyclicallyReduced_map_range`: the word is cyclically reduced if no two neighbours in
  the sequence cancel each other.
* `List.IsRotated.exists_shift`: sequences whose words are rotations of each other differ by a
  shift.
-/

/-- The word of a period of a sequence of letters is cyclically reduced if no two neighbours cancel
each other. -/
theorem FreeGroup.isCyclicallyReduced_map_range {α : Type*} {w : ℤ → α × Bool} {m : ℕ}
    (hm : 0 < m) (hw : Function.Periodic w (m : ℤ))
    (hr : ∀ i, (w (i + 1)).1 = (w i).1 → (w (i + 1)).2 = (w i).2) :
    FreeGroup.IsCyclicallyReduced ((List.range m).map fun i : ℕ => w i) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  refine ⟨List.isChain_iff_getElem.2 fun r hr' h => ?_, fun a ha b hb h => ?_⟩
  · simp only [List.getElem_map, List.getElem_range] at h ⊢
    push_cast at h ⊢
    exact (hr r h.symm).symm
  · rw [List.range_succ, List.map_append] at ha
    rw [List.range_succ_eq_map] at hb
    obtain rfl : w n = a := by simpa using ha
    obtain rfl : w 0 = b := by simpa using hb
    have h0 := hw 0
    push_cast at h0
    rw [zero_add] at h0
    rw [← h0] at h ⊢
    exact (hr n h.symm).symm

/-- If the words of the periods of two sequences are rotations of each other, then the sequences
differ by a shift. -/
theorem List.IsRotated.exists_shift {β : Type*} {w w' : ℤ → β} {m m' : ℕ} (hm : 0 < m)
    (hw : Function.Periodic w (m : ℤ)) (hw' : Function.Periodic w' (m' : ℤ))
    (h : ((List.range m).map fun i : ℕ => w i).IsRotated ((List.range m').map fun i : ℕ => w' i)) :
    m' = m ∧ ∃ s, ∀ i, w' i = w (i + s) := by
  obtain rfl : m' = m := by simpa using h.perm.length_eq.symm
  obtain ⟨n, hn⟩ := h
  refine ⟨rfl, n, fun i => ?_⟩
  have h0 : 0 ≤ i % m' := Int.emod_nonneg _ (by omega)
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le h0
  have hrm : r < m' := by
    have := Int.emod_lt_of_pos i (b := m') (by omega)
    omega
  have h1 := List.getElem_of_eq hn (i := r) (by simpa using hrm)
  simp only [List.getElem_rotate, List.getElem_map, List.getElem_range, List.length_map,
    List.length_range] at h1
  have h2 (v : ℤ → β) (hv : Function.Periodic v (m' : ℤ)) (j : ℤ) : v (j % m') = v j := by
    rw [Int.emod_def, mul_comm]
    exact hv.sub_int_mul_eq (j / m')
  rw [← h2 w' hw', hr, ← h1]
  push_cast
  rw [h2 w hw, ← hr, ← h2 w hw, Int.emod_add_emod, h2 w hw]
