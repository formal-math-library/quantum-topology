import Canon.Lemmas.Braid.PlatOrientation
import Canon.Lemmas.JonesApproximation.QueryWord
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Subgroup

/-!
# Words whose strands come back to their positions

The plat closure of a braid word whose strands come back to their positions is oriented by the
parity of the position of a strand at the top (`Braid.platOrientation`). This file gives the
words of the reduction to which this applies, in terms of the permutation `Braid.platPerm` of
the indices of the letters of a word.

* `JonesApproximation.platPerm_queryWordNat`: the strands of the word `P⁻¹ L P` come back to
  their positions when those of `L` do.
* `JonesApproximation.platPerm_flatten_replicate`: `N` copies of a word induce the `N`-th power
  of its permutation.
* `JonesApproximation.platPerm_pow_factorial`: the power with exponent `(n + 1)!` of the
  permutation of a word on `n + 1` strands is the identity.
-/

namespace JonesApproximation

open Braid

/-- The indices of the letters of the inverse word are those of the word in the opposite
order. -/
theorem map_fst_invNat (u : List (ℕ × Bool)) :
    (invNat u).map Prod.fst = (u.map Prod.fst).reverse := by
  simp [invNat, Function.comp_def]

/-- The strands of the word `P⁻¹ L P` come back to their positions when those of the word `L`
do. -/
theorem platPerm_queryWordNat {ι : Type*} (bw : ι → List (ℕ × Bool)) {lw : List (ℕ × Bool)}
    (h : platPerm (lw.map Prod.fst) = 1) (c : List (ι × ℕ)) :
    platPerm ((queryWordNat bw lw c).map Prod.fst) = 1 := by
  rw [queryWordNat, List.map_append, List.map_append, platPerm_append, platPerm_append,
    map_fst_invNat, platPerm_reverse, h, one_mul, inv_mul_cancel]

/-- The word made of `N` copies of a word induces the `N`-th power of its permutation. -/
theorem platPerm_flatten_replicate (N : ℕ) (is : List ℕ) :
    platPerm (List.replicate N is).flatten = platPerm is ^ N := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.replicate_succ, List.flatten_cons, platPerm_append, ih, pow_succ']

/-- The permutation of a word on the generators of indices below `n` comes from a permutation of
the positions `0, …, n`. -/
theorem exists_ofSubtype_eq_platPerm {n : ℕ} (w : List (Fin n × Bool)) :
    ∃ σ : Equiv.Perm {x : ℕ // x ∈ Finset.range (n + 1)},
      Equiv.Perm.ofSubtype σ = platPerm (w.map fun x => x.1.val) := by
  induction w with
  | nil => exact ⟨1, by simp⟩
  | cons a w ih =>
    obtain ⟨σ, hσ⟩ := ih
    refine ⟨Equiv.swap ⟨a.1, Finset.mem_range.2 (by omega)⟩
      ⟨a.1 + 1, Finset.mem_range.2 (by omega)⟩ * σ, ?_⟩
    rw [List.map_cons, platPerm_cons, map_mul, hσ, Equiv.Perm.ofSubtype_swap_eq]

/-- **A power of the permutation of a word is the identity.** For a word on the generators of
indices below `n`, that is on `n + 1` strands, the power of its permutation with exponent
`(n + 1)!` is the identity. -/
theorem platPerm_pow_factorial {n : ℕ} (w : List (Fin n × Bool)) :
    platPerm (w.map fun x => x.1.val) ^ (n + 1).factorial = 1 := by
  obtain ⟨σ, hσ⟩ := exists_ofSubtype_eq_platPerm w
  have h := pow_card_eq_one (x := σ)
  rw [Fintype.card_perm, Fintype.card_coe, Finset.card_range] at h
  rw [← hσ, ← map_pow, h, map_one]

end JonesApproximation
