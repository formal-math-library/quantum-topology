/-
Full twists of two strands, loops of the last strand and braids of the last strands in the two
presentations of the braid group.
-/
import Canon.Lemmas.Links2.Proofs.PureBraid.Combing
import Canon.Lemmas.Links3.Braid.ParabolicSubgroup
import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.Bands
import Canon.Published2.PureBraid.Loops

/-!
# Conjugates of squares, loops of the last strand and parabolic subgroups

The isomorphism of the two presentations of the braid group that keeps the Artin generators takes

* the official pure braid `u σᵢ² u⁻¹` to the one of the proofs;
* the official braids in which only the last strand moves to those of the proofs;
* the official parabolic subgroup of the generators `σⱼ` with `d ≤ j` to the one of the proofs.

## Main results

* `Published2.Links.PureBraid.pureGroupEquiv_conjSquare`
* `Published2.Links.PureBraid.pureGroupEquiv_lastStrandHom`
* `Published2.Links.PureBraid.map_groupEquiv_artinParabolicSubgroup`
-/

namespace Published2.Links.PureBraid

open _root_.Braid Bridge.Braid

variable {n : ℕ}

/-- **Conjugates of squares of generators.**  The isomorphism takes the official braid `u σᵢ² u⁻¹`
to the braid of the proofs for the image of `u`. -/
theorem pureGroupEquiv_conjSquare (u : Braid.BraidGroup n) (i : Fin (n - 1)) :
    pureGroupEquiv n (Published2.PureBraid.conjSquare u i) =
      Canon.bandElement (groupEquiv n u) i :=
  Subtype.ext (by
    rw [coe_pureGroupEquiv, Published2.PureBraid.conjSquare, map_mul, map_mul, map_inv, map_pow,
      groupEquiv_σ]
    rfl)

/-- **Loops of the last strand.**  The isomorphism takes the official homomorphism from the free
group to the pure braids in which only the last strand moves to the one of the proofs. -/
theorem pureGroupEquiv_lastStrandHom (x : FreeGroup (Fin n)) :
    pureGroupEquiv (n + 1) (Published2.PureBraid.lastStrandHom n x) = Canon.pureLoop n x := by
  refine DFunLike.congr_fun (f := (pureGroupEquiv (n + 1)).toMonoidHom.comp
    (Published2.PureBraid.lastStrandHom n)) (FreeGroup.ext_hom _ _ fun k => ?_) x
  have h := combingEquiv_pureGroupEquiv (FreeGroup.of k) (1 : ↥(PureBraidGroup n))
  rw [map_one] at h
  refine (congrArg (pureGroupEquiv (n + 1)) (Subtype.ext ?_)).trans h.symm
  rw [Published2.PureBraid.lastStrandHom, FreeGroup.lift_apply_of]
  exact (combing_symm_inl_of n k).symm

/-- **Parabolic subgroups.**  The isomorphisms take the official parabolic subgroup of the
generators `σⱼ` with `d ≤ j`, in the Artin group of type `A`, onto the subgroup of the proofs. -/
theorem map_groupEquiv_artinParabolicSubgroup (d : ℕ) :
    ((Published3.artinParabolicSubgroup (CoxeterMatrix.A (n - 1)) {j | d ≤ j}).map
      (_root_.BraidGroup.artinEquiv n).toMonoidHom).map (groupEquiv n).toMonoidHom =
        Canon.upperSubgroup n d := by
  rw [Published3.map_artinEquiv_artinParabolicSubgroup, MonoidHom.map_closure, ← Set.image_comp,
    Canon.upperSubgroup]
  refine congrArg _ (Set.ext fun x => exists_congr fun j => and_congr_right fun _ => ?_)
  exact Eq.congr_left (groupEquiv_σ j)

end Published2.Links.PureBraid
