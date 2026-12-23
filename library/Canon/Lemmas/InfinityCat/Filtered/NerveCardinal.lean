import Canon.Lemmas.InfinityCat.Filtered.LexElements
import Canon.Lemmas.SSet.FilteredNerveHomotopy
import Canon.Lemmas.SSet.NerveSmall

/-!
# Nerves of small filtered categories

The nerve of a filtered category is a filtered quasicategory, and the nerve of the copy of a small
category in the next universe has small sets of simplices.

## Main results

* `SSet.isCardinalFiltered_aleph0_nerve`: filtered categories.
* `SSet.small_nerve_asSmall`: small categories.
-/

universe v u

open CategoryTheory

namespace SSet

/-- The nerve of a filtered category is filtered. -/
theorem isCardinalFiltered_aleph0_nerve {C : Type v} [Category.{v} C] [IsFiltered C] :
    SSet.IsCardinalFiltered.{u} Cardinal.aleph0 (nerve C) := by
  refine ⟨inferInstance, fun A p hA => ?_⟩
  have : A.Finite := finite_of_lift_mk_lt hA
  obtain ⟨v, H, h₀, h₁⟩ := exists_homotopy_const_nerve_of_isFiltered A p
  obtain ⟨c, -, -⟩ := exists_coconeCylinder_eq H v h₀ h₁
  exact ⟨c⟩

/-- The nerve of a small category has small sets of simplices. -/
theorem small_nerve_asSmall (J : Type u) [SmallCategory J] (n : SimplexCategoryᵒᵖ) :
    Small.{u} ((nerve (AsSmall.{u + 1} J)).obj n) :=
  have : Small.{u} (AsSmall.{u + 1} J) :=
    small_of_injective (f := (AsSmall.down (C := J)).obj) fun _ _ h => ULift.ext _ _ h
  have : LocallySmall.{u} (AsSmall.{u + 1} J) := ⟨fun a b =>
    small_of_injective (f := fun g : a ⟶ b => (AsSmall.down (C := J)).map g)
      fun _ _ h => ULift.ext _ _ h⟩
  small_nerve_obj_of_locallySmall _ n

end SSet
