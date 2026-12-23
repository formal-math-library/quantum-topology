import Canon.Lemmas.Links3.Proofs.Braid.LastLoop
import Canon.Lemmas.Links3.Proofs.Braid.TracedEquivalence
import Canon.Published3.Braid.LoopExtension

/-!
# Combed braids

The proofs about combing describe the braids on `n + 1` strands that leave the last strand in its
place by a semidirect product `Canon.BraidGroup.CombedBraid n` of a free group and the braid group
on `n` strands. The official description is about the braids that leave the first strand in its
place. The semidirect products are isomorphic by the isomorphism of the two presentations of the
braid group, and the braids given by an element differ by the conjugation with the braid
`δ = σ (n - 1) * ⋯ * σ 0`, which carries the last strand to the front.

## Main definitions

* `Published3.Links.CombedBraid.combedEquiv`: the isomorphism of the semidirect products.

## Main results

* `Published3.Links.CombedBraid.loopAction_groupEquiv`: the actions on the free group agree.
* `Published3.Links.CombedBraid.combedEquiv_inl`, `combedEquiv_inr`: the isomorphism keeps the
  loops and matches the generators of the braid groups.
* `Published3.Links.CombedBraid.groupEquiv_toBraid`: the braids of an element are conjugate by `δ`.
-/

open Published3.Braid SemidirectProduct

namespace Published3.Links.CombedBraid

variable {n : ℕ}

/-- The two actions of the braid group on the free group of the loops of one strand around the `n`
others agree. -/
theorem loopAction_groupEquiv (β : Braid.BraidGroup n) :
    Canon.BraidGroup.loopAction (Bridge.Braid.groupEquiv n β) = loopAction n β := by
  refine DFunLike.congr_fun (f := Canon.BraidGroup.loopAction.comp
    (Bridge.Braid.groupEquiv n).toMonoidHom) (g := loopAction n)
    (Braid.BraidGroup.hom_ext fun i => Canon.BraidGroup.mulAut_ext fun c => ?_) β
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Bridge.Braid.groupEquiv_σ,
    Canon.BraidGroup.loopAction_σ_of, loopAction, Braid.BraidGroup.artin_σ,
    Braid.Combing.swapAut_of (by simp [Fin.ext_iff])]
  rfl

/-- **Combed braids.** The official semidirect product of the free group of loops and the braid
group is isomorphic to the one of the proofs. -/
def combedEquiv (n : ℕ) : LoopExtension n ≃* Canon.BraidGroup.CombedBraid n :=
  SemidirectProduct.congr (MulEquiv.refl _) (Bridge.Braid.groupEquiv n) fun β => by
    rw [loopAction_groupEquiv]
    rfl

/-- The isomorphism of the two semidirect products keeps the free group. -/
@[simp]
theorem combedEquiv_inl (x : FreeGroup (Fin n)) : combedEquiv n (inl x) = inl x :=
  SemidirectProduct.ext rfl (map_one _)

/-- On the braid group the isomorphism of the two semidirect products is that of the two
presentations. -/
@[simp]
theorem combedEquiv_inr (β : Braid.BraidGroup n) :
    combedEquiv n (inr β) = inr (Bridge.Braid.groupEquiv n β) :=
  rfl

/-- The loops of the last strand are the same braids in the two presentations. -/
theorem groupEquiv_freeToBraid (x : FreeGroup (Fin n)) :
    Bridge.Braid.groupEquiv (n + 1) (Braid.Combing.freeToBraid n x) =
      FreeGroup.lift (Canon.BraidGroup.lastLoop n) x := by
  refine DFunLike.congr_fun (f := (Bridge.Braid.groupEquiv (n + 1)).toMonoidHom.comp
    (Braid.Combing.freeToBraid n)) (FreeGroup.ext_hom _ _ fun k => ?_) x
  rw [MonoidHom.comp_apply, ← Braid.PureBraidGroup.lift_A_last_eq_freeToBraid,
    FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
  exact groupEquiv_A_eq_lastLoop n k

/-- **The braid of a combed braid.** Let `δ` be the braid on `n + 1` strands that carries the last
strand to the front. An element of the semidirect product gives a braid `β` that leaves the last
strand in its place for the proofs, and officially the braid `δ⁻¹ * β * δ`, which leaves the first
strand in its place. -/
theorem groupEquiv_toBraid (x : LoopExtension n) :
    Bridge.Braid.groupEquiv (n + 1) (LoopExtension.toBraid n x) =
      (Bridge.Braid.groupEquiv (n + 1) (Braid.dualGarside (n + 1)))⁻¹ *
        Canon.BraidGroup.ofCombed n (combedEquiv n x) *
          Bridge.Braid.groupEquiv (n + 1) (Braid.dualGarside (n + 1)) := by
  rw [← inl_left_mul_inr_right x, map_mul, map_mul, map_mul, map_mul, combedEquiv_inl,
    combedEquiv_inr, Canon.BraidGroup.ofCombed_inl, Canon.BraidGroup.ofCombed_inr,
    LoopExtension.toBraid, lift_inl, lift_inr, loopToBraid_eq, afterFirst_eq]
  simp only [map_mul, map_inv, groupEquiv_freeToBraid, TracedEquivalence.groupEquiv_inclSucc]
  simp only [Canon.TracedBraid.widen]
  group

end Published3.Links.CombedBraid
