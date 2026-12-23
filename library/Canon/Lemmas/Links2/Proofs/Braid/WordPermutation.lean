import Canon.Braid.Perm
import Canon.Lemmas.Braid.PlatExterior.TubeChain

/-!
# The permutation of a braid word and of its braid

`Braid.PlatExterior.wordPerm w` is a permutation of the natural numbers, a product of transpositions
of neighbours read off the word `w`. It is the permutation `Braid.BraidGroup.toPerm` of the braid of
the word on the places `0, …, n - 1` and leaves the other numbers where they are.

## Main results

* `Published2.Links.WordPermutation.wordPerm_eq_extendDomain`: the two permutations agree.
* `Published2.Links.WordPermutation.wordPerm_apply`: the same for the single places.
-/

namespace Published2.Links.WordPermutation

open Braid (BraidGroup)
open Braid.PlatExterior (wordPerm)

variable {n : ℕ}

/-- A transposition of neighbours among `n` places, extended to all natural numbers. -/
theorem extendDomain_adjSwap (i : Fin (n - 1)) :
    (BraidGroup.adjSwap n i).extendDomain Fin.equivSubtype = Equiv.swap (i : ℕ) (i + 1) := by
  ext k
  by_cases hk : k < n
  · rw [Equiv.Perm.extendDomain_apply_subtype (p := (· < n)) _ _ hk]
    simp only [BraidGroup.adjSwap, Equiv.swap_apply_def, Fin.equivSubtype, Equiv.coe_fn_mk,
      Equiv.coe_fn_symm_mk, Fin.ext_iff, apply_ite Fin.val]
  · rw [Equiv.Perm.extendDomain_apply_not_subtype (p := (· < n)) _ _ hk,
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

/-- **The permutations agree.** For every word `w` in the generators of the braid group on `n`
strands and their inverses, `wordPerm w` is the permutation of the braid of `w`, extended by the
identity to the numbers from `n` on. -/
theorem wordPerm_eq_extendDomain (w : List (Fin (n - 1) × Bool)) :
    wordPerm w =
      (BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w))).extendDomain Fin.equivSubtype := by
  rw [BraidGroup.toPerm, BraidGroup.lift_mk, FreeGroup.lift_mk]
  refine Eq.trans ?_ (map_list_prod (Equiv.Perm.extendDomainHom Fin.equivSubtype) _).symm
  rw [wordPerm, Braid.hurwitzPerm, List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun a _ => ?_)
  have h : (cond a.2 (BraidGroup.adjSwap n a.1) (BraidGroup.adjSwap n a.1)⁻¹) =
      BraidGroup.adjSwap n a.1 := by
    cases a.2
    · exact Equiv.swap_inv _ _
    · rfl
  exact ((congrArg (Equiv.Perm.extendDomainHom Fin.equivSubtype) h).trans
    (extendDomain_adjSwap a.1)).symm

/-- The permutation of a word sends each place where the permutation of its braid sends it. -/
theorem wordPerm_apply (w : List (Fin (n - 1) × Bool)) (k : Fin n) :
    wordPerm w k = BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w)) k := by
  rw [wordPerm_eq_extendDomain]
  exact Equiv.Perm.extendDomain_apply_image _ Fin.equivSubtype k

end Published2.Links.WordPermutation
