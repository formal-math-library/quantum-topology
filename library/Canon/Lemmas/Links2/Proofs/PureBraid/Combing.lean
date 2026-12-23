/-
The combing of pure braids in the two presentations of the braid group.
-/
import Canon.Bridge.Proofs.Braid.Pure
import Canon.Other.Proofs.FiniteType.Magnus
import Canon.Published2.PureBraid.Combing

/-!
# The combing of pure braids

The isomorphism of the two presentations of the braid group that keeps the Artin generators keeps
the pure braids.  It takes the official action of pure braids on the loops of one more strand to
the action of the proofs, and the official combing to the inverse of the one of the proofs.

## Main definitions and results

* `Published2.Links.PureBraid.pureGroupEquiv`: the two pure braid groups.
* `Published2.Links.PureBraid.pureLoopAction_pureGroupEquiv`: the actions agree.
* `Published2.Links.PureBraid.combingEquiv_pureGroupEquiv`: the combings agree.
-/

namespace Published2.Links.PureBraid

open _root_.Braid _root_.Braid.BraidGroup _root_.Braid.Combing Bridge.Braid
open Canon.BraidGroup (pureBraidGroup toLast lastLoop natGen)

variable {n : ℕ}

/-- The pure braid groups of the two presentations, with the same Artin generators. -/
def pureGroupEquiv (n : ℕ) : ↥(PureBraidGroup n) ≃* ↥(pureBraidGroup n) :=
  ((groupEquiv n).subgroupMap (PureBraidGroup n)).trans
    (MulEquiv.subgroupCongr (map_groupEquiv_pureBraidGroup n))

/-- The two presentations of a pure braid are those of a braid. -/
theorem coe_pureGroupEquiv (p : ↥(PureBraidGroup n)) :
    (pureGroupEquiv n p : Canon.BraidGroup n) = groupEquiv n p := rfl

/-- The actions of the braid group on the loops of one more strand agree. -/
theorem loopAction_groupEquiv (β : BraidGroup n) :
    Canon.BraidGroup.loopAction (groupEquiv n β) = artin n β := by
  refine DFunLike.congr_fun (BraidGroup.hom_ext
    (φ := Canon.BraidGroup.loopAction.comp (groupEquiv n).toMonoidHom) (ψ := artin n) fun i =>
      MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun k => ?_)) β
  show Canon.BraidGroup.loopAction (groupEquiv n (σ i)) (FreeGroup.of k) =
    artin n (σ i) (FreeGroup.of k)
  rw [groupEquiv_σ, artin_σ, Canon.BraidGroup.loopAction_σ_of, swapAut_of (by simp)]
  rfl

/-- **The actions of pure braids on loops agree.**  A pure braid acts on the loops of one more
strand in the proofs as it does officially. -/
theorem pureLoopAction_pureGroupEquiv (p : ↥(PureBraidGroup n)) :
    Canon.pureLoopAction n (pureGroupEquiv n p) = Published2.PureBraid.loopAction n p :=
  loopAction_groupEquiv (p : BraidGroup n)

/-- The generators with natural numbers as indices agree. -/
theorem groupEquiv_gen (i : ℕ) : groupEquiv n (gen n i) = natGen n i := by
  by_cases h : i < n - 1
  · rw [gen_of_lt h, Canon.BraidGroup.natGen_of_lt h, groupEquiv_σ]
  · rw [gen, natGen, dif_neg h, dif_neg h, map_one]

/-- The braids that carry a strand to the last place agree. -/
theorem groupEquiv_descProd {j : ℕ} (hj : j ≤ n) :
    groupEquiv (n + 1) (descProd (gen (n + 1)) j (n - j)) = toLast n j := by
  induction hj using Nat.decreasingInduction with
  | self => simp [Canon.BraidGroup.toLast_of_le]
  | of_succ j hj ih =>
    rw [Canon.BraidGroup.toLast_succ n hj, ← ih, show n - j = n - (j + 1) + 1 by omega,
      descProd_succ', map_mul, groupEquiv_gen]

/-- The braids in which only the last strand moves agree. -/
theorem groupEquiv_freeToBraid (x : FreeGroup (Fin n)) :
    groupEquiv (n + 1) (freeToBraid n x) = FreeGroup.lift (lastLoop n) x := by
  refine DFunLike.congr_fun (f := (groupEquiv (n + 1)).toMonoidHom.comp (freeToBraid n))
    (FreeGroup.ext_hom _ _ fun k => ?_) x
  have hk := groupEquiv_descProd (n := n) k.isLt
  show groupEquiv (n + 1) (freeToBraid n (FreeGroup.of k)) = _
  rw [freeToBraid_of, pureGen_eq, map_mul, map_mul, map_inv, map_mul, groupEquiv_gen,
    Nat.sub_sub, hk, FreeGroup.lift_apply_of, lastLoop, pow_two]

/-- The additions of a straight last strand agree. -/
theorem groupEquiv_inclSucc (β : BraidGroup n) :
    groupEquiv (n + 1) (inclSucc n β) =
      Canon.BraidGroup.inclusion n.le_succ (groupEquiv n β) :=
  DFunLike.congr_fun (BraidGroup.hom_ext
    (φ := (groupEquiv (n + 1)).toMonoidHom.comp (inclSucc n))
    (ψ := (Canon.BraidGroup.inclusion n.le_succ).comp (groupEquiv n).toMonoidHom) fun i => by
      show groupEquiv (n + 1) (inclSucc n (σ i)) =
        Canon.BraidGroup.inclusion n.le_succ (groupEquiv n (σ i))
      rw [inclSucc_σ, groupEquiv_σ, groupEquiv_σ, Canon.BraidGroup.inclusion_σ]) β

/-- **The combings of pure braids agree.**  The isomorphism of the proofs takes a word in the loops
of the last strand and a pure braid to the pure braid whose official combing they are. -/
theorem combingEquiv_pureGroupEquiv (x : FreeGroup (Fin n)) (p : ↥(PureBraidGroup n)) :
    Canon.combingEquiv n ⟨x, pureGroupEquiv n p⟩ =
      pureGroupEquiv (n + 1) ((Published2.PureBraid.combingEquiv n).symm ⟨x, p⟩) := by
  refine Subtype.ext (.symm ?_)
  refine (congrArg (groupEquiv (n + 1)) (combing_symm_apply n ⟨x, p⟩)).trans ?_
  rw [map_mul, groupEquiv_freeToBraid, groupEquiv_inclSucc]
  rfl

end Published2.Links.PureBraid
