/-
The crossing of two cables as the cable of a generator.
-/
import Canon.Lemmas.FoamCategories.KRSS.CableBraid

/-!
# The crossing of two adjacent cables

`ArtinFamily.cableGen s m k` crosses two adjacent cables of `m` strands in any family `s` of
elements of a group, in the place of Artin generators. It is the product of the family over the
official cabled word of the letter `k`, and for the Artin generators it is the braid of this word.

## Main results

* `Published3.Links.CableGen.cableGen_eq_prod`
* `Published3.Links.CableGen.cableGen_eq_mk`
-/

namespace Published3.Links.CableGen

open ArtinFamily Braid KnotsQuivers

variable {n : ℕ}

/-- The cable of a letter. -/
theorem cableWord_singleton (m : ℕ) (i : Fin (n - 1)) :
    cableWord m [(i, true)] = cableLetter m n i := by
  simp [cableWord]

/-- **The crossing of two cables** is the product of the family over the cabled word of a
generator. -/
theorem cableGen_eq_prod {G : Type*} [Group G] (s : ℕ → G) (m : ℕ) (i : Fin (n - 1)) :
    cableGen s m i = ((cableWord m [(i, true)]).map fun x => s x.1).prod := by
  rw [cableWord_singleton, cableLetter, cableGen_def, blockProd, List.map_flatMap,
    List.flatMap_def, List.prod_flatten, ← List.map_coe_finRange_eq_range, List.map_map,
    List.map_map]
  refine congrArg List.prod (List.map_congr_left fun a _ => ?_)
  simp only [Function.comp_apply, descProd_eq_prod, List.map_map]
  rw [← List.map_coe_finRange_eq_range, ← List.map_reverse, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun b _ => ?_)
  simp only [Function.comp_apply, shift_apply, Nat.add_assoc, mul_comm m i.val]

/-- The crossing of two cables in the braid group is the cable of a generator. -/
theorem cableGen_eq_mk (m : ℕ) (i : Fin (n - 1)) :
    cableGen (BraidGroup.σNat (n * m)) m i =
      BraidGroup.mk (n * m) (FreeGroup.mk (cableWord m [(i, true)])) := by
  rw [cableWord_singleton, FoamCat.mk_cableLetter]

end Published3.Links.CableGen
