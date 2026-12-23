import Canon.Lemmas.Links2.Proofs.Braid.BandGenerator
import Canon.Other.Proofs.Lemmas.FiniteType.BraidClosure.CycleBraid

/-!
# The dual Garside element in two versions

The proofs close a braid to a knot after a braid whose permutation is one cycle, defined by
recursion on the number of strands. It is the dual Garside element.

## Main results

* `Published2.Links.DualGarside.mulEquiv_dualGarside`: the two elements agree.
-/

namespace Published2.Links.DualGarside

open Canon.BraidGroup (cycleBraid natGen_of_lt natBand_succ_self)
open Canon.TracedBraid (path gen gen_of_lt path_succ)

variable {n : ℕ}

/-- The path of a strand is the product of the generators in decreasing order. -/
theorem prod_finRange_gen (n m : ℕ) :
    ((List.finRange m).map fun i => gen n i.rev).prod = path n 0 m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map, path_succ m.zero_le, ← ih]
    simp [Function.comp_def]

/-- **The dual Garside elements agree.** For every number of strands, an isomorphism of the two
braid groups that keeps the Artin generators sends the dual Garside element to the braid of the
proofs. -/
theorem mulEquiv_dualGarside (e : BraidGroup n ≃* Canon.BraidGroup n)
    (he : ∀ i, e (BraidGroup.sigma i) = Canon.BraidGroup.σ i) :
    e (BraidGroup.dualGarside n) = cycleBraid n := by
  rw [BraidGroup.dualGarside, map_list_prod, List.map_map, cycleBraid, ← prod_finRange_gen]
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  refine (BandGenerator.mulEquiv_bandGenerator e he _).trans ((natBand_succ_self _).trans ?_)
  exact (natGen_of_lt i.rev.isLt).trans (gen_of_lt (by omega)).symm

end Published2.Links.DualGarside
