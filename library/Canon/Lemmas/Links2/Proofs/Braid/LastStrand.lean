import Canon.Bridge.Proofs.Braid.Group
import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.CommutatorLevels
import Canon.Published2.PureBraid.Loops

/-!
# The free subgroup of the last strand

The proofs send the free generators to the loops of an added last strand around the other strands
(`Canon.BraidGroup.lastLoops`); the official homomorphism sends them to the pure braids `A_{k, n}`
(`Published2.PureBraid.lastStrandHom`).  Under the isomorphism of the two braid groups that keeps
Artin's generators these are the same braids, for every number of strands.

## Main results

* `groupEquiv_lastStrandHom`: the two homomorphisms agree.
-/

namespace Published2.Links.LastStrand

open Canon.BraidGroup

variable {n : ℕ}

/-- The loop of the last strand around the strand `k` is the pure braid `A_{k, n}`. -/
theorem groupEquiv_A_last (k : Fin n) :
    Bridge.Braid.groupEquiv (n + 1) (_root_.Braid.PureBraidGroup.A k.castSucc (Fin.last n)) =
      lastLoop n k := by
  have hk : (k : ℕ) < n := k.2
  have e : (((_root_.Braid.PureBraidGroup.generators (n + 1)).take n).drop (k + 1)).reverse.map
      (Bridge.Braid.groupEquiv (n + 1)) =
      List.ofFn fun i : Fin (n - (k + 1)) => natGen (n + 1) (n - 1 - i) := by
    refine List.ext_getElem (by simp [_root_.Braid.PureBraidGroup.generators]) fun i hi hi' => ?_
    rw [List.length_ofFn] at hi'
    have hlt : n - 1 - i < n + 1 - 1 := by omega
    simp only [_root_.Braid.PureBraidGroup.generators, List.getElem_map, List.getElem_reverse,
      List.getElem_drop, List.getElem_take, List.getElem_ofFn, natGen_of_lt hlt,
      Bridge.Braid.groupEquiv_σ]
    exact congrArg σ (Fin.ext (by simp; omega))
  rw [_root_.Braid.PureBraidGroup.A_of_lt (Fin.castSucc_lt_last k), lastLoop, toLast, ← e]
  simp only [map_mul, map_inv, map_pow, map_list_prod, Bridge.Braid.groupEquiv_σ]
  rw [natGen_of_lt (show (k : ℕ) < n + 1 - 1 from hk)]
  rfl

/-- **The free subgroup of the last strand.**  The homomorphism of the proofs and the official one
send each element of the free group to the same braid. -/
theorem groupEquiv_lastStrandHom (x : FreeGroup (Fin n)) :
    Bridge.Braid.groupEquiv (n + 1)
      (PureBraid.lastStrandHom n x : _root_.Braid.BraidGroup (n + 1)) = lastLoops n x :=
  DFunLike.congr_fun (f := (Bridge.Braid.groupEquiv (n + 1)).toMonoidHom.comp
    ((Subgroup.subtype _).comp (PureBraid.lastStrandHom n))) (g := lastLoops n)
    (FreeGroup.ext_hom _ _ fun k => by
      simp [PureBraid.lastStrandHom, lastLoops, groupEquiv_A_last]) x

end Published2.Links.LastStrand
