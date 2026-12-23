import Canon.Lemmas.GroupTheory.FreeGroupHopfian
import Canon.Published2.GroupTheory.FreePairs
import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Two elements of a torsion-free group

## Main results

* `Published2.Links.injective_lift_of_closure_eq_top`: two elements that generate a free group and
  do not commute are a basis of it.
* `Published2.Links.hasFreePairs_iff`: all subgroups with two generators are free abelian or free if
  and only if the group has no torsion and two elements that do not commute are a basis of a free
  subgroup.
-/

namespace Published2.Links

open FreeGroup
open scoped IsMulCommutative

/-- Two elements that generate a free group and do not commute are a basis of it. -/
theorem injective_lift_of_closure_eq_top {H : Type*} [Group H] [IsFreeGroup H] {a b : H}
    (hab : ¬ Commute a b) (h : Subgroup.closure {a, b} = ⊤) :
    Function.Injective (lift ![a, b]) := by
  let e := IsFreeGroup.toFreeGroup H
  let f : FreeGroup (Fin 2) →* FreeGroup (IsFreeGroup.Generators H) :=
    e.toMonoidHom.comp (lift ![a, b])
  have hf : Function.Surjective f := e.surjective.comp <| MonoidHom.range_eq_top.1 <| by
    rw [range_lift_eq_closure, Matrix.range_cons_cons_empty, h]
  have hg : Function.Injective fun u : IsFreeGroup.Generators H → Multiplicative (ZMod 2) =>
      lift.symm ((lift u).comp f) := fun u v huv =>
    lift.injective ((MonoidHom.cancel_right hf).1 (lift.symm.injective huv))
  have hfun := Finite.of_injective _ hg
  have hfin : Finite (IsFreeGroup.Generators H) := not_infinite_iff_finite.1 fun _ =>
    not_finite (IsFreeGroup.Generators H → Multiplicative (ZMod 2))
  have h₂ : Nat.card (IsFreeGroup.Generators H) = 2 := by
    refine le_antisymm ?_ (not_lt.1 fun hlt => hab ?_)
    · refine (Nat.pow_le_pow_iff_right one_lt_two).1 ?_
      simpa [Nat.card_fun] using Nat.card_le_card_of_injective _ hg
    · have hs : Subsingleton (IsFreeGroup.Generators H) :=
        Finite.card_le_one_iff_subsingleton.1 (Nat.lt_succ_iff.1 hlt)
      have hc : IsMulCommutative
          (Subgroup.closure (Set.range (of (α := IsFreeGroup.Generators H)))) :=
        Subgroup.isMulCommutative_closure <| by
          rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
          rw [Subsingleton.elim x y]
      rw [closure_range_of] at hc
      exact e.injective <| (map_mul e a b).trans <|
        (congrArg Subtype.val (hc.is_comm.comm ⟨e a, trivial⟩ ⟨e b, trivial⟩)).trans
          (map_mul e b a).symm
  let c := freeGroupCongr (Finite.equivFinOfCardEq h₂)
  exact (c.injective.comp e.injective).of_comp_iff _ |>.1 <|
    injective_of_surjective_endomorphism (f := c.toMonoidHom.comp f) (c.surjective.comp hf)

variable {G : Type*} [Group G]

/-- These are the groups without torsion in which two elements that do not commute are a basis of a
free subgroup. -/
theorem hasFreePairs_iff : HasFreePairs G ↔
    IsMulTorsionFree G ∧ ∀ a b : G, ¬ Commute a b → Function.Injective (lift ![a, b]) := by
  have hmem (a b : G) : a ∈ Subgroup.closure {a, b} ∧ b ∈ Subgroup.closure {a, b} :=
    ⟨Subgroup.subset_closure (.inl rfl), Subgroup.subset_closure (.inr rfl)⟩
  refine ⟨fun h => ⟨⟨fun n hn a b hab => ?_⟩, fun a b hab => ?_⟩, fun ⟨h, h'⟩ a b => ?_⟩
  · obtain ⟨ha, hb⟩ := hmem a b
    have hH : IsMulTorsionFree (Subgroup.closure {a, b}) := by
      obtain h | ⟨X, ⟨e⟩⟩ := h a b
      · let e := IsFreeGroup.toFreeGroup (Subgroup.closure {a, b})
        exact e.injective.isMulTorsionFree e.toMonoidHom
      · have h0 : IsAddTorsionFree (FreeAbelianGroup X) :=
          (FreeAbelianGroup.equivFinsupp X).injective.isAddTorsionFree
            (FreeAbelianGroup.equivFinsupp X).toAddMonoidHom
        exact e.injective.isMulTorsionFree e.toMonoidHom
    exact congrArg Subtype.val (hH.pow_left_injective hn (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩)
      (Subtype.ext hab))
  · obtain ⟨ha, hb⟩ := hmem a b
    obtain h | ⟨X, ⟨e⟩⟩ := h a b
    · have h1 := injective_lift_of_closure_eq_top (H := Subgroup.closure {a, b}) (a := ⟨a, ha⟩)
        (b := ⟨b, hb⟩) (fun hc => hab (congrArg Subtype.val hc)) <| by
          convert Subgroup.closure_closure_coe_preimage (k := {a, b}) using 2
          ext x
          simp [Subtype.ext_iff]
      have h2 : (Subgroup.closure {a, b}).subtype.comp (lift ![⟨a, ha⟩, ⟨b, hb⟩]) = lift ![a, b] :=
        FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp
      rw [← h2]
      exact Subtype.val_injective.comp h1
    · have h1 : (⟨a, ha⟩ * ⟨b, hb⟩ : Subgroup.closure {a, b}) = ⟨b, hb⟩ * ⟨a, ha⟩ :=
        e.injective (by rw [_root_.map_mul, _root_.map_mul, mul_comm])
      exact absurd (congrArg Subtype.val h1) hab
  · by_cases hab : Commute a b
    · have hc : IsMulCommutative (Subgroup.closure {a, b}) := by
        refine Subgroup.isMulCommutative_closure ?_
        rintro x (rfl | rfl) y (rfl | rfl)
        exacts [rfl, hab, hab.symm, rfl]
      have hf : Module.Finite ℤ (Additive (Subgroup.closure {a, b})) :=
        Module.Finite.iff_addGroup_fg.2 inferInstance
      have ht : IsMulTorsionFree (Subgroup.closure {a, b}) :=
        Subtype.val_injective.isMulTorsionFree (Subgroup.closure {a, b}).subtype
      have hfree : Module.Free ℤ (Additive (Subgroup.closure {a, b})) :=
        Module.free_of_finite_type_torsion_free'
      let e := (Module.finBasis ℤ (Additive (Subgroup.closure {a, b}))).repr.toAddEquiv.trans
        (FreeAbelianGroup.equivFinsupp _).symm
      exact .inr ⟨_, ⟨e.toMultiplicativeRight⟩⟩
    · have := MonoidHom.ofInjective (h' a b hab)
      rw [range_lift_eq_closure, show Set.range ![a, b] = {a, b} by simp [Set.pair_comm]] at this
      exact .inl (IsFreeGroup.ofMulEquiv this)

end Published2.Links
