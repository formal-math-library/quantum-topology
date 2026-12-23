/-
Just right standard vectors with the first indices of their supports.
-/
import Canon.Lemmas.Greene.JustRightBridge
import Canon.Published3.Changemaker.StandardBasis

/-!
# Just right standard vectors

The proofs say that the standard vectors of index `1, …, m` of a changemaker are just right and give
with them the first index `low j` of each set of smaller coins.

## Main results

* `Published3.Links.JustRightVectors.maxSet_eq_changeSet`: the sets of smaller coins agree.
* `Published3.Links.JustRightVectors.isJustRightUpTo_iff`: these are the official just right
  vectors, with the least elements of their sets of coins.
-/

open Finset Greene

namespace Published3.Links.JustRightVectors

variable {n m : ℕ} {σ : Fin (n + 1) → ℤ} {low : ℕ → ℕ}

/-- The smaller coins that make up a coin. -/
theorem maxSet_eq_changeSet (σ : Fin (n + 1) → ℤ) (j : Fin (n + 1)) :
    maxSet σ j = Changemaker.changeSet σ j := by
  refine congrArg ofColex ?_
  change _ = (changeSets σ j).sup toColex
  rcases (changeSets σ j).eq_empty_or_nonempty with h | h
  · rw [h, image_empty, max_empty, WithBot.unbotD_bot, sup_empty]
  · rw [← coe_max' (h.image _), WithBot.unbotD_coe, max'_eq_sup', sup'_eq_sup, sup_image]
    rfl

/-- **Just right vectors.**  The standard vectors of index `1, …, m` of a changemaker are just right
with supports beginning at `low` exactly when they are just right in the official sense and `low j`
is the least element of the set of smaller coins that make up the coin of index `j`. -/
theorem isJustRightUpTo_iff (h : Greene.IsChangemaker σ) : IsJustRightUpTo σ low m ↔
    m ≤ n ∧ ∀ j : Fin (n + 1), j ≠ 0 → (j : ℕ) ≤ m → Changemaker.IsJustRight σ j ∧
      IsLeast ((fun i : Fin (n + 1) => (i : ℕ)) '' Changemaker.changeSet σ j) (low j) := by
  refine and_congr_right fun hm => forall₃_congr fun j hj _ => ?_
  rw [Changemaker.IsJustRight, and_assoc, ← maxSet_eq_changeSet]
  refine and_congr_right fun ht => ?_
  constructor
  · rintro ⟨hlt, hmem⟩
    refine ⟨⟨fun x hx y hy z hz => ?_⟩, ⟨⟨low j, hlt.trans j.2⟩, (hmem _).2 ⟨le_rfl, hlt⟩, rfl⟩, ?_⟩
    · exact (hmem z).2 ⟨((hmem x).1 hx).1.trans hz.1, lt_of_le_of_lt hz.2 ((hmem y).1 hy).2⟩
    · rintro _ ⟨i, hi, rfl⟩
      exact ((hmem i).1 hi).1
  · rintro ⟨hS, ⟨i₀, hi₀, e⟩, hlow⟩
    have hlt : low j < j := e ▸ lt_of_mem_maxSet hi₀
    refine ⟨hlt, fun i => ⟨fun hi => ⟨hlow ⟨i, hi, rfl⟩, lt_of_mem_maxSet hi⟩, fun hi => ?_⟩⟩
    have hp := h.mem_maxSet_of_succ (i := ⟨j - 1, by omega⟩) (j := j) (by simp; omega) ht
    exact hS.out hi₀ hp ⟨e.trans_le hi.1, Nat.le_sub_one_of_lt hi.2⟩

end Published3.Links.JustRightVectors
