/-
Alternating sums over the faces of a list of vertices.
-/
import Canon.Lemmas.SimplicialComplex.ChainReorder
import Mathlib.Tactic.LinearCombination

/-!
# Alternating functions of lists and their faces

An alternating function of lists of `n + 1` vertices has, at a list of `n + 2` vertices, an
alternating sum over the faces.  This sum is alternating again, and it vanishes when a vertex
appears twice.
-/

open Equiv

namespace Published2.OrderedChains

variable {V A : Type*} [AddCommGroup A] {n : ℕ} {h : (Fin (n + 1) → V) → A}

/-- A permutation of `n + 2` places takes the places other than `i` to those other than the image of
`i`, by a permutation of `n + 1` places. -/
theorem exists_succAbove (σ : Perm (Fin (n + 2))) (i : Fin (n + 2)) :
    ∃ τ : Perm (Fin (n + 1)), ∀ j, σ (i.succAbove j) = (σ i).succAbove (τ j) := by
  refine ⟨(finSuccAboveEquiv i).trans ((σ.subtypeEquiv (p := (· ≠ i)) (q := (· ≠ σ i)) fun _ =>
    σ.injective.ne_iff.symm).trans (finSuccAboveEquiv (σ i)).symm), fun j => ?_⟩
  exact (congrArg Subtype.val ((finSuccAboveEquiv (σ i)).apply_symm_apply
    ⟨σ (i.succAbove j), σ.injective.ne (i.succAbove_ne j)⟩)).symm

/-- A permutation of the list changes the alternating sum over the faces by its sign. -/
theorem sum_comp_perm (hs : ∀ v (π : Perm (Fin (n + 1))), h (v ∘ π) = (Perm.sign π : ℤ) • h v)
    (σ : Perm (Fin (n + 2))) (v : Fin (n + 2) → V) :
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • h ((v ∘ σ) ∘ i.succAbove) =
      (Perm.sign σ : ℤ) • ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • h (v ∘ i.succAbove) := by
  rw [← Equiv.sum_comp σ fun i => (-1 : ℤ) ^ (i : ℕ) • h (v ∘ i.succAbove), Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨τ, hτ⟩ := exists_succAbove σ i
  have e : (v ∘ σ) ∘ i.succAbove = (v ∘ (σ i).succAbove) ∘ τ := funext fun j => congrArg v (hτ j)
  rw [e, hs, smul_smul, smul_smul]
  congr 1
  have h2 : (-1 : ℤ) ^ (i : ℕ) * (-1) ^ (i : ℕ) = 1 := by rw [← mul_pow]; norm_num
  rw [Perm.sign_eq_of_succAbove σ i τ hτ]
  push_cast
  rw [pow_add]
  linear_combination ((-1 : ℤ) ^ (σ i : ℕ) * (Perm.sign σ : ℤ)) * h2

/-- Two different places are the images of the first two under a permutation. -/
theorem exists_perm_zero_one {i j : Fin (n + 2)} (hij : i ≠ j) :
    ∃ σ : Perm (Fin (n + 2)), σ 0 = i ∧ σ 1 = j := by
  have h0 : swap 0 i j ≠ 0 := fun h =>
    hij ((swap 0 i).injective ((swap_apply_right 0 i).trans h.symm))
  refine ⟨swap 0 i * swap 1 (swap 0 i j), ?_, by simp⟩
  rw [Perm.mul_apply, swap_apply_of_ne_of_ne zero_ne_one h0.symm, swap_apply_left]

/-- The alternating sum over the faces vanishes if the list has a repetition. -/
theorem sum_eq_zero_of_not_injective
    (hs : ∀ v (π : Perm (Fin (n + 1))), h (v ∘ π) = (Perm.sign π : ℤ) • h v)
    (h0 : ∀ v, ¬ Function.Injective v → h v = 0) {v : Fin (n + 2) → V}
    (hv : ¬ Function.Injective v) :
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • h (v ∘ i.succAbove) = 0 := by
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, v i = v j ∧ i ≠ j := by simpa [Function.Injective] using hv
  obtain ⟨σ, rfl, rfl⟩ := exists_perm_zero_one hne
  have key : ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • h ((v ∘ σ) ∘ i.succAbove) = 0 := by
    have e : (v ∘ σ) ∘ (0 : Fin (n + 2)).succAbove = (v ∘ σ) ∘ (1 : Fin (n + 2)).succAbove := by
      refine funext fun k => ?_
      cases k using Fin.cases with
      | zero => exact hij.symm
      | succ k => rfl
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => ?_]
    · change (-1 : ℤ) ^ 0 • _ + ((-1 : ℤ) ^ (0 + 1) • _ + 0) = (0 : A)
      rw [e]
      simp
    · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
        subst h
        exact i.elim0
      rw [h0 _ fun hi => ?_, smul_zero]
      exact zero_ne_one (@hi 0 1 hij)
  rw [sum_comp_perm hs] at key
  rcases Int.units_eq_one_or (Perm.sign σ) with h1 | h1 <;> simpa [h1] using key

end Published2.OrderedChains
