import Canon.Braid.Perm
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CableFormula.Decomposition

/-!
# The permutation of a braid word in two versions

`Canon.CableFormula.letterPerm` reads a word in the Artin generators and their inverses on `m + 1`
strands as the permutation that takes the position of each strand at the top to its position at the
bottom. `Braid.BraidGroup.toPerm` takes the positions at the bottom to those at the top. So for
every word the first permutation is the inverse of the second one at the braid of the word.

## Main results

* `Published2.Links.Braid.letterPerm_eq_toPerm_inv`: the two permutations of a word are inverse to
  each other.
* `Published2.Links.Braid.letterPerm_reverse`: read backwards, the word gives the permutation of
  its braid itself.
-/

namespace Published2.Links.Braid

variable {m : ℕ}

/-- The permutation `Braid.BraidGroup.toPerm` of the braid of a word is the product of the
transpositions of its letters, in their order. -/
theorem toPerm_mk_eq_prod (w : List (Fin m × Bool)) :
    _root_.Braid.BraidGroup.toPerm (m + 1)
        (_root_.Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)) =
      (w.map fun a => Equiv.swap a.1.castSucc a.1.succ).prod := by
  refine (_root_.Braid.BraidGroup.lift_mk _ _ _ _).trans (FreeGroup.lift_mk.trans ?_)
  refine congrArg List.prod (List.map_congr_left fun a _ => ?_)
  obtain ⟨i, b⟩ := a
  cases b
  · exact Equiv.swap_inv _ _
  · rfl

/-- **The permutations of a braid word agree up to inversion.** For every word `w` in the Artin
generators of the braid group on `m + 1` strands and their inverses, `letterPerm w` is the inverse
of the permutation `Braid.BraidGroup.toPerm` of the braid of `w`. -/
theorem letterPerm_eq_toPerm_inv (w : List (Fin m × Bool)) :
    Canon.CableFormula.letterPerm w =
      (_root_.Braid.BraidGroup.toPerm (m + 1)
        (_root_.Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)))⁻¹ := by
  rw [toPerm_mk_eq_prod]
  induction w with
  | nil => exact inv_one.symm
  | cons a w ih =>
    rw [Canon.CableFormula.letterPerm, ih, List.map_cons, List.prod_cons, mul_inv_rev,
      Equiv.swap_inv]

/-- For every word `w` in the Artin generators and their inverses, `letterPerm` of the reversed word
is the permutation `Braid.BraidGroup.toPerm` of the braid of `w`. -/
theorem letterPerm_reverse (w : List (Fin m × Bool)) :
    Canon.CableFormula.letterPerm w.reverse =
      _root_.Braid.BraidGroup.toPerm (m + 1)
        (_root_.Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)) := by
  rw [letterPerm_eq_toPerm_inv, toPerm_mk_eq_prod, toPerm_mk_eq_prod, List.prod_inv_reverse,
    List.map_reverse, List.map_reverse, List.reverse_reverse, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun a _ => Equiv.swap_inv _ _)

end Published2.Links.Braid
