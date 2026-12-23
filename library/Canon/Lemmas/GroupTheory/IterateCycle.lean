/-
The list of the images of a point under the powers of a permutation.
-/
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.List.Iterate
import Mathlib.Data.List.Rotate

/-!
# The list of the images of a point under the powers of a permutation

For a permutation `π` of a finite type `ι` and a point `x₀`, the list
`List.iterate π x₀ (Fintype.card ι)` is `[x₀, π x₀, π (π x₀), …]`, of length the number of points.
When `π` is one cycle this list enumerates `ι` without repetition, in the cyclic order of `π`.

* `Equiv.Perm.mem_iterate_of_sameCycle`, `Equiv.Perm.sameCycle_of_mem_iterate`: the list contains
  every point exactly when every point lies in the cycle of `x₀`.
* `Equiv.Perm.nodup_iterate_of_mem`: then the list has no repetition.
* `Equiv.Perm.idxOf_iterate_inv_apply`: the position of `π⁻¹ a` is the position of `a` minus
  one, cyclically.
* `Equiv.Perm.exists_iterate_eq_rotate`: changing the starting point rotates the list.
* `Equiv.Perm.map_symm_iterate`: the list of a conjugate permutation.
-/

namespace Equiv.Perm

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- If every point lies in the cycle of `x₀` under `π`, then every point occurs in the list
`[x₀, π x₀, π (π x₀), …]` whose length is the number of points. -/
theorem mem_iterate_of_sameCycle {π : Equiv.Perm ι} {x₀ : ι} (h : ∀ x, π.SameCycle x₀ x) (s : ι) :
    s ∈ List.iterate π x₀ (Fintype.card ι) := by
  rw [List.mem_iterate]
  by_cases hx : π x₀ = x₀
  · refine ⟨0, Fintype.card_pos_iff.2 ⟨x₀⟩, ?_⟩
    obtain ⟨i, hi⟩ := h s
    rw [← hi]
    exact (zpow_apply_eq_self_of_apply_eq_self hx i)
  · have hc : π.IsCycle := ⟨x₀, hx, fun y _ => h y⟩
    obtain ⟨i, hi, his⟩ := (h s).exists_pow_eq'
    refine ⟨i, lt_of_lt_of_le hi ?_, ?_⟩
    · rw [hc.orderOf]
      exact Finset.card_le_univ _
    · rw [← his, iterate_eq_pow]

omit [DecidableEq ι] in
/-- If every point occurs in the list `[x₀, π x₀, π (π x₀), …]` whose length is the number of
points, then every point lies in the cycle of `x₀` under `π`. -/
theorem sameCycle_of_mem_iterate {π : Equiv.Perm ι} {x₀ : ι}
    (h : ∀ s, s ∈ List.iterate π x₀ (Fintype.card ι)) (x : ι) : π.SameCycle x₀ x := by
  obtain ⟨m, -, hm⟩ := List.mem_iterate.1 (h x)
  exact ⟨(m : ℤ), by rw [zpow_natCast, hm, iterate_eq_pow]⟩

/-- If every point occurs in the list `[x₀, π x₀, π (π x₀), …]` whose length is the number of
points, then no point occurs twice. -/
theorem nodup_iterate_of_mem {π : Equiv.Perm ι} {x₀ : ι}
    (h : ∀ s, s ∈ List.iterate π x₀ (Fintype.card ι)) :
    (List.iterate π x₀ (Fintype.card ι)).Nodup := by
  rw [← Multiset.coe_nodup, ← Multiset.toFinset_card_eq_card_iff_nodup, Multiset.coe_card,
    List.length_iterate]
  have : (↑(List.iterate π x₀ (Fintype.card ι)) : Multiset ι).toFinset = Finset.univ := by
    ext s
    simpa using h s
  rw [this, Finset.card_univ]

/-- If every point occurs in the list `[x₀, π x₀, π (π x₀), …]` whose length `n` is the number
of points, then applying `π` `n` times to `x₀` gives `x₀` back. -/
theorem iterate_card_apply_of_mem {π : Equiv.Perm ι} {x₀ : ι}
    (h : ∀ s, s ∈ List.iterate π x₀ (Fintype.card ι)) : π^[Fintype.card ι] x₀ = x₀ := by
  obtain ⟨j, hj, hjn⟩ := List.mem_iterate.1 (h (π^[Fintype.card ι] x₀))
  have hd : π^[Fintype.card ι - j] x₀ = x₀ := by
    have h1 : π^[j] (π^[Fintype.card ι - j] x₀) = π^[j] x₀ := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hj.le, hjn]
    exact (π.injective.iterate j) h1
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simpa using hd
  · exfalso
    have hnd := nodup_iterate_of_mem h
    have hlt : Fintype.card ι - j < (List.iterate π x₀ (Fintype.card ι)).length := by
      rw [List.length_iterate]
      omega
    have h0 : 0 < (List.iterate π x₀ (Fintype.card ι)).length := by
      rw [List.length_iterate]
      omega
    have := (hnd.getElem_inj_iff (hi := hlt) (hj := h0)).1 (by
      rw [List.getElem_iterate, List.getElem_iterate, hd]
      rfl)
    omega

/-- If every point occurs in the list `[x₀, π x₀, π (π x₀), …]` whose length `n` is the number
of points, then the position of `π⁻¹ a` in the list is the position of `a` minus one, and
`n - 1` if `a` is the first entry. -/
theorem idxOf_iterate_inv_apply {π : Equiv.Perm ι} {x₀ : ι}
    (h : ∀ s, s ∈ List.iterate π x₀ (Fintype.card ι)) (a : ι) :
    (List.iterate π x₀ (Fintype.card ι)).idxOf (π⁻¹ a)
      = if (List.iterate π x₀ (Fintype.card ι)).idxOf a = 0 then Fintype.card ι - 1
        else (List.iterate π x₀ (Fintype.card ι)).idxOf a - 1 := by
  have hnd := nodup_iterate_of_mem h
  have hper := iterate_card_apply_of_mem h
  have hlen : (List.iterate π x₀ (Fintype.card ι)).length = Fintype.card ι :=
    List.length_iterate _ _ _
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨x₀⟩
  set L := List.iterate π x₀ (Fintype.card ι) with hL
  have hj : L.idxOf a < L.length := List.idxOf_lt_length_of_mem (h a)
  have ha : π^[L.idxOf a] x₀ = a := by
    have := List.getElem_idxOf hj
    rwa [List.getElem_iterate] at this
  have key : ∀ i (hi : i < L.length), π^[i] x₀ = π⁻¹ a → L.idxOf (π⁻¹ a) = i := by
    intro i hi hia
    have := hnd.idxOf_getElem i hi
    rwa [List.getElem_iterate, hia] at this
  split_ifs with h0
  · refine key _ (by omega) ?_
    rw [h0, Function.iterate_zero, id] at ha
    rw [eq_inv_iff_eq, ← ha, ← Function.iterate_succ_apply' π, Nat.succ_eq_add_one,
      Nat.sub_add_cancel hpos, hper]
  · refine key _ (by omega) ?_
    rw [eq_inv_iff_eq, ← Function.iterate_succ_apply' π, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (Nat.pos_of_ne_zero h0), ha]

/-- If every point occurs in the list `[x₀, π x₀, π (π x₀), …]` whose length is the number of
points, then the list that starts at another point `x₁` is a rotation of it. -/
theorem exists_iterate_eq_rotate {π : Equiv.Perm ι} {x₀ : ι}
    (h : ∀ s, s ∈ List.iterate π x₀ (Fintype.card ι)) (x₁ : ι) :
    ∃ j, List.iterate π x₁ (Fintype.card ι) = (List.iterate π x₀ (Fintype.card ι)).rotate j := by
  have hper : Function.IsPeriodicPt π (Fintype.card ι) x₀ := iterate_card_apply_of_mem h
  obtain ⟨j, -, rfl⟩ := List.mem_iterate.1 (h x₁)
  refine ⟨j, List.ext_getElem (by simp) fun i h₁ h₂ => ?_⟩
  rw [List.getElem_rotate, List.getElem_iterate, List.getElem_iterate, List.length_iterate,
    hper.iterate_mod_apply, Function.iterate_add_apply]

omit [DecidableEq ι] [Fintype ι] in
/-- The list `[x₀, π x₀, π (π x₀), …]` mapped by the inverse of a permutation `σ` is the list
of the conjugate permutation `σ⁻¹ π σ` that starts at `σ⁻¹ x₀`. -/
theorem map_symm_iterate (σ π : Equiv.Perm ι) (x₀ : ι) (n : ℕ) :
    (List.iterate π x₀ n).map σ.symm = List.iterate (σ⁻¹ * π * σ) (σ.symm x₀) n := by
  induction n generalizing x₀ with
  | zero => rfl
  | succ n ih =>
    rw [List.iterate, List.iterate, List.map_cons, ih]
    simp

end Equiv.Perm
