/-
Lists that follow the cycles of a permutation.
-/
import Mathlib.Data.List.Rotate
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Lists that follow the cycles of a permutation

A list without repetition that the permutation `σ` shifts by one place is the cycle of `σ`
through each of its members: its length is their period, and it consists of the elements in
their cycle.

## Main results

* `List.minimalPeriod_of_map_eq_rotate`, `List.mem_iff_sameCycle_of_map_eq_rotate`.
-/

namespace List

variable {α : Type*} {σ : Equiv.Perm α} {l : List α}

/-- A permutation that shifts a list by one place carries the member number `j` to the member
number `j + m` under its `m`th iterate. -/
theorem iterate_getElem_of_map_eq_rotate (h : l.map σ = l.rotate 1) {j : ℕ} (hj : j < l.length)
    (m : ℕ) : σ^[m] l[j] = l[(j + m) % l.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj)) := by
  induction m with
  | zero => simp [Nat.mod_eq_of_lt hj]
  | succ m ih =>
    have hlt : (j + m) % l.length < l.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hj)
    rw [Function.iterate_succ_apply', ih]
    have e := List.getElem_of_eq h (i := (j + m) % l.length) (by rwa [List.length_map])
    rw [List.getElem_map, List.getElem_rotate] at e
    rw [e]
    congr 1
    rw [Nat.mod_add_mod, add_assoc]

/-- The period of a member of a list without repetition that a permutation shifts by one place is
the length of the list. -/
theorem minimalPeriod_of_map_eq_rotate (h : l.map σ = l.rotate 1) (hl : l.Nodup) {a : α}
    (ha : a ∈ l) : Function.minimalPeriod σ a = l.length := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  have hper : Function.IsPeriodicPt σ l.length l[j] := by
    show σ^[l.length] l[j] = l[j]
    rw [iterate_getElem_of_map_eq_rotate h hj]
    simp [Nat.mod_eq_of_lt hj]
  refine le_antisymm (hper.minimalPeriod_le (Nat.zero_lt_of_lt hj)) ?_
  by_contra hlt
  rw [not_le] at hlt
  have hpos := hper.minimalPeriod_pos (Nat.zero_lt_of_lt hj)
  have e := Function.iterate_minimalPeriod (f := σ) (x := l[j])
  rw [iterate_getElem_of_map_eq_rotate h hj, hl.getElem_inj_iff] at e
  rcases lt_or_ge (j + Function.minimalPeriod σ l[j]) l.length with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at e
    omega
  · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)] at e
    omega

/-- A list without repetition that a permutation shifts by one place consists of the elements in
the cycle of any of its members. -/
theorem mem_iff_sameCycle_of_map_eq_rotate [Finite α] (h : l.map σ = l.rotate 1) {a : α}
    (ha : a ∈ l) (b : α) : b ∈ l ↔ σ.SameCycle a b := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  constructor
  · intro hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    refine ⟨((l.length - j + i : ℕ) : ℤ), ?_⟩
    rw [zpow_natCast, Equiv.Perm.coe_pow, iterate_getElem_of_map_eq_rotate h hj]
    congr 1
    rw [show j + (l.length - j + i) = i + l.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hi]
  · intro hb
    obtain ⟨m, rfl⟩ := hb.exists_nat_pow_eq
    rw [Equiv.Perm.coe_pow, iterate_getElem_of_map_eq_rotate h hj]
    exact List.getElem_mem _

end List
