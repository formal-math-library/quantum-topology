import Canon.Lemmas.Burau.BigelowKernel
import Canon.Published.Burau.BigelowBraids

/-!
# Bigelow's braids and their words

`Burau.bigelowA` and `Burau.bigelowB` are words in the four Artin generators of the braid group on
five strands, lists of generators with signs. They represent Bigelow's braids
`Published.Burau.bigelowA` and `Published.Burau.bigelowB`.

## Main results

* `Published.Links.BigelowBraids.mk_bigelowA`, `Published.Links.BigelowBraids.mk_bigelowB`: the
  words represent the braids.
-/

namespace Published.Links.BigelowBraids

open Braid.BraidGroup

/-- The braid of a word is the product of its letters. -/
private theorem mk_eq_prod (w : List (Fin 4 × Bool)) :
    mk 5 (FreeGroup.mk w) = (w.map fun a => bif a.2 then σ a.1 else (σ a.1)⁻¹).prod := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    exact _root_.Burau.mk_mk_cons (n := 5) a.1 a.2 w

/-- The word `Burau.bigelowA` in the generators and their inverses represents Bigelow's braid
`Published.Burau.bigelowA` on five strands. -/
theorem mk_bigelowA : mk 5 (FreeGroup.mk _root_.Burau.bigelowA) = Published.Burau.bigelowA := by
  rw [mk_eq_prod]
  simp only [_root_.Burau.bigelowA, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    cond_true, cond_false, Published.Burau.bigelowA, Published.Burau.straightenA, pow_succ,
    pow_zero, one_mul, mul_one, mul_inv_rev, inv_inv, mul_assoc]

/-- The word `Burau.bigelowB` in the generators and their inverses represents Bigelow's braid
`Published.Burau.bigelowB` on five strands. -/
theorem mk_bigelowB : mk 5 (FreeGroup.mk _root_.Burau.bigelowB) = Published.Burau.bigelowB := by
  rw [mk_eq_prod]
  simp only [_root_.Burau.bigelowB, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    cond_true, cond_false, Published.Burau.bigelowB, Published.Burau.straightenB, pow_succ,
    pow_zero, one_mul, mul_one, mul_inv_rev, inv_inv, mul_assoc]

end Published.Links.BigelowBraids
