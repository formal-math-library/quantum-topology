import Canon.Lemmas.Combinatorics.WordsSwap
import Canon.LMO.Tree
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Fin

/-!
# Permutations of `k` points as arrangements of the points

The sum defining the elements `T_m` of Le, Murakami and Ohtsuki runs over the permutations of
`k` points, with coefficients given by the number of descents. This file passes to words: the
descents of a permutation are the descents of the word of its values, and a sum over the
permutations is a sum over the arrangements of the points.
-/

namespace LMO

open EulerianWords

open tree forest

/-- The number of descents of the word of the values of a function on `k` points is the number
of places `j` where the value at `j + 1` is smaller than the value at `j`. -/
theorem card_filter_lt_eq_des {α : Type*} [LinearOrder α] : ∀ (k : ℕ) (f : Fin k → α),
    (Finset.univ.filter fun j : Fin k => ∃ h : (j : ℕ) + 1 < k, f ⟨j + 1, h⟩ < f j).card =
      des (List.ofFn f)
  | 0, f => by simp
  | 1, f => by
    rw [List.ofFn_succ, List.ofFn_zero, des_singleton, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    rintro j - ⟨h, -⟩
    omega
  | k + 2, f => by
    have ih := card_filter_lt_eq_des (k + 1) fun i => f i.succ
    rw [List.ofFn_succ] at ih
    rw [List.ofFn_succ, List.ofFn_succ, des_cons_cons, ← ih, Finset.card_filter,
      Finset.card_filter, Fin.sum_univ_succ]
    congr 1
    · refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨_, h⟩
        exact h
      · intro h
        exact ⟨by simp, h⟩
    · refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
      constructor
      · rintro ⟨h, h'⟩
        exact ⟨by simpa using h, h'⟩
      · rintro ⟨h, h'⟩
        exact ⟨by simpa using h, h'⟩

/-- The descents of a permutation are the descents of its word. -/
theorem descents_eq_des {k : ℕ} (τ : Equiv.Perm (Fin k)) : descents τ = des (List.ofFn τ) :=
  card_filter_lt_eq_des k τ

/-- A sum over the permutations of `k` points, as a sum over the arrangements of the points. -/
theorem sum_perm_eq_sum_words {M : Type*} [AddCommMonoid M] (k : ℕ) (F : List (Fin k) → M) :
    ∑ τ : Equiv.Perm (Fin k), F (List.ofFn τ) = ∑ W ∈ words (List.finRange k), F W := by
  refine Finset.sum_bij (fun τ _ => List.ofFn τ) ?_ ?_ ?_ fun _ _ => rfl
  · intro τ _
    rw [mem_words, List.ofFn_eq_map]
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange k).map τ.injective)
      (List.nodup_finRange k)).2 fun a => ?_
    simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
    exact ⟨τ.symm a, τ.apply_symm_apply a⟩
  · intro τ _ σ _ h
    exact Equiv.coe_fn_injective (List.ofFn_injective h)
  · intro W hW
    rw [mem_words] at hW
    have hlen : W.length = k := by rw [hW.length_eq, List.length_finRange]
    have hnd : W.Nodup := hW.nodup_iff.2 (List.nodup_finRange k)
    have hinj : Function.Injective fun i : Fin k => W[(i : ℕ)]'(by rw [hlen]; exact i.2) := by
      intro i j hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hij)
    refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj), Finset.mem_univ _, ?_⟩
    refine List.ext_getElem (by rw [List.length_ofFn, hlen]) fun i h₁ h₂ => ?_
    rw [List.getElem_ofFn]
    rfl

end LMO
