import Canon.Bridge.Proofs.Braid.Group
import Canon.Lemmas.Braid.Pure
import Canon.Other.Proofs.Lemmas.Braid.Artin.Combing

/-!
# The loops of the last strand and the standard generators of the pure braid group

`Canon.BraidGroup.lastLoop n k` is the braid on `n + 1` strands in which the last strand makes a
loop around the strand `k`. Under the isomorphism `Bridge.Braid.groupEquiv` of the two
presentations of the braid group it is the official pure braid `Braid.PureBraidGroup.A k n`, the
full twist of the strand `k` and the last one.

## Main results

* `Published3.Links.groupEquiv_A_eq_lastLoop`: the two braids correspond.
-/

namespace Published3.Links

open Braid.PureBraidGroup (generators)

/-- The product of the generators from `σ (n - 1)` down to `σ j` is the same in both
presentations. -/
private theorem groupEquiv_prod_generators (n j : ℕ) :
    Bridge.Braid.groupEquiv (n + 1) (((generators (n + 1)).take n).drop j).reverse.prod =
      Canon.BraidGroup.toLast n j := by
  rw [map_list_prod, Canon.BraidGroup.toLast]
  congr 1
  refine List.ext_getElem (by simp) fun k h₁ h₂ => ?_
  have hk : k < n - j := by simpa using h₂
  simp only [List.getElem_map, List.getElem_reverse, List.getElem_drop, List.getElem_take,
    Braid.PureBraidGroup.getElem_generators, Bridge.Braid.groupEquiv_σ, List.getElem_ofFn,
    List.length_drop, List.length_take, Braid.PureBraidGroup.length_generators]
  rw [Canon.BraidGroup.natGen_of_lt (by omega)]
  congr 2
  omega

/-- The isomorphism of the two presentations of the braid group on `n + 1` strands carries the
pure braid `A k n`, the full twist of the strand `k` and the last strand, to the loop
`Canon.BraidGroup.lastLoop n k` of the last strand around the strand `k`. -/
theorem groupEquiv_A_eq_lastLoop (n : ℕ) (k : Fin n) :
    Bridge.Braid.groupEquiv (n + 1) (Braid.PureBraidGroup.A k.castSucc (Fin.last n)) =
      Canon.BraidGroup.lastLoop n k := by
  rw [Braid.PureBraidGroup.A_of_lt k.castSucc_lt_last, map_mul, map_mul, map_inv, map_pow,
    Bridge.Braid.groupEquiv_σ, Canon.BraidGroup.lastLoop,
    Canon.BraidGroup.natGen_of_lt (show (k : ℕ) < n + 1 - 1 by omega)]
  simp only [Fin.val_last, Fin.val_castSucc, groupEquiv_prod_generators]

end Published3.Links
