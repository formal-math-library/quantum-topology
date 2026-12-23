/-
A map of free groups that is injective on first homology is injective.
-/
import Canon.Lemmas.GroupTheory.FreeGroupHopfian
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

/-!
# Maps of free groups and first homology

The image of a finitely generated free group in a free group is free.  If the map is injective on
abelianisations the image has as many free generators, so by the Hopf property the map is
injective.

## Main results

* `MonoidHom.injective_of_abelianization_of_eq_one`: the criterion.
-/

/-- A homomorphism from a finitely generated free group to a free group is injective if only
elements of the commutator subgroup go to the commutator subgroup. -/
theorem MonoidHom.injective_of_abelianization_of_eq_one {α : Type*} [Finite α] {H : Type*}
    [Group H] [IsFreeGroup H] (f : FreeGroup α →* H)
    (hf : ∀ x, Abelianization.of (f x) = 1 → Abelianization.of x = 1) :
    Function.Injective f := by
  have : IsFreeGroup f.range := subgroupIsFreeOfIsFree f.range
  let e : f.range ≃* FreeGroup (IsFreeGroup.Generators f.range) := IsFreeGroup.toFreeGroup f.range
  let g : FreeGroup α →* FreeGroup (IsFreeGroup.Generators f.range) :=
    e.toMonoidHom.comp f.rangeRestrict
  have hg : Function.Surjective g := e.surjective.comp f.rangeRestrict_surjective
  have hb : Function.Bijective (Abelianization.map g) := by
    refine ⟨?_, fun y => ?_⟩
    · rw [injective_iff_map_eq_one]
      intro a ha
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
      refine hf x ?_
      have h : Abelianization.map (f.range.subtype.comp e.symm.toMonoidHom)
          (Abelianization.map g (Abelianization.of x)) = Abelianization.of (f x) := by
        simp [g]
      rw [← h]
      exact (congrArg _ ha).trans (map_one _)
    · obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective y
      obtain ⟨x, rfl⟩ := hg z
      exact ⟨Abelianization.of x, Abelianization.map_of _ _⟩
  let eβ : α ≃ IsFreeGroup.Generators f.range :=
    Equiv.ofFreeAbelianGroupEquiv (MulEquiv.toAdditive (MulEquiv.ofBijective _ hb))
  have hinj : Function.Injective g := by
    have h := FreeGroup.injective_of_surjective_endomorphism
      (f := (FreeGroup.freeGroupCongr eβ.symm).toMonoidHom.comp g)
      ((FreeGroup.freeGroupCongr eβ.symm).surjective.comp hg)
    exact fun x y hxy => h (congrArg (FreeGroup.freeGroupCongr eβ.symm) hxy)
  exact fun x y hxy => hinj (congrArg e (Subtype.ext hxy))
