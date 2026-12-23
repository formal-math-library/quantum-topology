/-
The discs and boundary circles of a surface in terms of permutations of its slots.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Collar
import Mathlib.Data.Set.Finite.Lattice

/-!
# The permutations of a surface

The cycles of the next slot are the components of a surface, the opposite slot is an involution, and
all cycles are finite.

## Main results

* `FurtherNotions.CircleCap.sameCycle_next_iff`: slots of one component.
* `FurtherNotions.CircleCap.opposite_opposite`: the opposite slot is an involution.
* `FurtherNotions.CircleCap.exists_pow_eq`, `FurtherNotions.CircleCap.finite_sameCycle`: finite cycles.
-/

universe u

namespace FurtherNotions.CircleCap

open Equiv Perm ChainFactorization ChainFactorization.CellItem

section Finite

variable {g : Perm ℕ} {S : Set ℕ}

/-- A permutation that moves only finitely many numbers has finite cycles. -/
theorem exists_pow_eq (hS : S.Finite) (h : ∀ x ∉ S, g x = x) (x : ℕ) :
    ∃ n : ℕ, (g ^ (n + 1)) x = x := by
  by_cases hx : g x = x
  · exact ⟨0, by simpa using hx⟩
  have mem (n : ℕ) : (g ^ n) x ∈ S := by
    by_contra hn
    have := h _ hn
    rw [← Perm.mul_apply, ← pow_succ', pow_succ, Perm.mul_apply] at this
    exact hx ((g ^ n).injective this)
  obtain ⟨a, b, hab, e⟩ := hS.exists_lt_map_eq_of_forall_mem mem
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hab
  refine ⟨n, (g ^ a).injective ?_⟩
  rw [← Perm.mul_apply, ← pow_add, ← add_assoc, ← e]

/-- The cycles of a permutation that moves only finitely many numbers are finite. -/
theorem finite_sameCycle (hS : S.Finite) (h : ∀ x ∉ S, g x = x) (x : ℕ) :
    {y | g.SameCycle x y}.Finite := by
  refine (hS.insert x).subset fun y hy => ?_
  by_cases hyS : y ∈ S
  · exact Or.inr hyS
  · exact Or.inl (SameCycle.eq_of_right hy (h y hyS)).symm

end Finite

variable {L : Type u} {α β : OpenClosedBoundary L} {l : CellList α β} {a b : ℕ}

/-- **Two slots are on one cycle** of the next slot if and only if they are on one component. -/
theorem sameCycle_next_iff (h : l.slots.Nodup) {x : CellItem L _ _ _ _} (hx : x ∈ l)
    (ha : a ∈ x.word.map Prod.fst) : l.next.SameCycle a b ↔ b ∈ x.word.map Prod.fst := by
  have hn : (x.word.map Prod.fst).Nodup := by
    rw [CellList.slots_eq_flatten] at h
    exact (List.nodup_flatten.1 h).1 _ (List.mem_map.2 ⟨x, hx, rfl⟩)
  have hw {y : ℕ} (hy : y ∈ x.word.map Prod.fst) : l.next y = (x.word.map Prod.fst).formPerm y :=
    CellList.next_apply_of_mem_word h hx hy
  constructor
  · intro hab
    have hR : Equivalence fun y z => y ∈ x.word.map Prod.fst ↔ z ∈ x.word.map Prod.fst :=
      ⟨fun _ => Iff.rfl, fun h => h.symm, fun h h' => h.trans h'⟩
    refine (rel_of_sameCycle hR (fun y => ⟨fun hy => ?_, fun hy => ?_⟩) hab).1 ha
    · rw [hw hy]
      exact List.formPerm_apply_mem_of_mem hy
    · have hz := prod_formPerm_symm_apply_of_mem (CellList.slots_eq_flatten l ▸ h)
        (List.mem_map.2 ⟨x, hx, rfl⟩) hy
      rw [← CellList.next_eq, symm_apply_apply, eq_symm_apply] at hz
      exact List.mem_of_formPerm_apply_mem (hz ▸ hy)
  · intro hb
    have hc := (hn.isCycleOn_formPerm).2 ha hb
    refine rel_of_sameCycle (R := l.next.SameCycle) ⟨fun _ => .refl _ _, fun h => h.symm,
      fun h h' => h.trans h'⟩ (fun y => ?_) hc
    by_cases hy : y ∈ x.word.map Prod.fst
    · rw [← hw hy]
      exact sameCycle_apply_right.2 (.refl _ _)
    · rw [List.formPerm_apply_of_notMem hy]

/-- The next slot has finite cycles. -/
theorem exists_next_pow_eq (l : CellList α β) (a : ℕ) : ∃ n : ℕ, (l.next ^ (n + 1)) a = a :=
  exists_pow_eq l.slots.finite_toSet (fun _ h => CellList.next_apply_of_notMem h) a

/-- The components are finite. -/
theorem finite_next (l : CellList α β) (a : ℕ) : {b | l.next.SameCycle a b}.Finite :=
  finite_sameCycle l.slots.finite_toSet (fun _ h => CellList.next_apply_of_notMem h) a

/-- The opposite slot fixes the numbers that are no slots. -/
theorem opposite_apply_of_notMem (hl : l.IsNodal) (ha : a ∉ l.slots) : l.opposite a = a :=
  CellList.opposite_apply_of_notMem fun h => ha (hl.ends_perm.mem_iff.1 (by rwa [List.flatMap_def]))

/-- **The opposite slot is an involution.** -/
theorem opposite_opposite (hl : l.IsNodal) (a : ℕ) : l.opposite (l.opposite a) = a := by
  by_cases ha : a ∈ l.slots
  · obtain ⟨x, hx, hax⟩ := hl.exists_end ha
    have key {c : ℕ} (h : x.ends = [c]) : l.opposite (l.opposite a) = a := by
      have ha := hl.opposite_eq_self hx (a := a) (by simpa [h, eq_comm] using hax)
      rw [ha, ha]
    cases x with
    | edge p q =>
      obtain ⟨h₁, h₂⟩ := hl.opposite_edge hx
      rcases List.mem_pair.1 hax with rfl | rfl
      · rw [h₁, h₂]
      · rw [h₂, h₁]
    | closedIn | openIn | openOut => exact key rfl
    | _ => simp [ends] at hax
  · rw [opposite_apply_of_notMem hl ha, opposite_apply_of_notMem hl ha]

/-- The walk around the boundary circles fixes the numbers that are no slots. -/
theorem walk_apply_of_notMem (hl : l.IsNodal) (ha : a ∉ l.slots) :
    (l.next * l.opposite) a = a := by
  rw [Perm.mul_apply, opposite_apply_of_notMem hl ha, CellList.next_apply_of_notMem ha]

/-- The boundary circles are finite. -/
theorem exists_walk_pow_eq (hl : l.IsNodal) (a : ℕ) :
    ∃ n : ℕ, ((l.next * l.opposite) ^ (n + 1)) a = a :=
  exists_pow_eq l.slots.finite_toSet (fun _ h => walk_apply_of_notMem hl h) a

/-- The boundary circles are finite. -/
theorem finite_rim (hl : l.IsNodal) (a : ℕ) : (rim l.next l.opposite a).Finite :=
  finite_sameCycle l.slots.finite_toSet (fun _ h => walk_apply_of_notMem hl h) a

end FurtherNotions.CircleCap
