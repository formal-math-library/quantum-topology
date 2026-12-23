/-
Rows of morphisms in a strict monoidal category.
-/
import Canon.Lemmas.Kirby.Handlebody.Bundle
import Canon.Lemmas.FurtherNotions.KirbyPlug.Used
import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Rows of morphisms

In a monoidal category whose associators and unitors are equalities of objects, the morphisms
between arbitrary objects form a monoid: the product puts them side by side.  So a row of morphisms
is the product of a list.  Kirby tangles form such a category, and so do Kirby tangles with the feet
of 1-handles.

## Main definitions

* `FurtherNotions.KirbyPlug.IsStrict`: the associators and unitors are equalities of objects.
* `FurtherNotions.KirbyPlug.arrowMonoid`: the monoid of morphisms.
* `FurtherNotions.KirbyPlug.usedArrow J f`: a morphism made with the handles of `J`.

## Main results

* `FurtherNotions.KirbyPlug.prod_map_usedArrow`: a row of morphisms, each made with handles of its own.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace FurtherNotions.KirbyPlug

/-- The associators and unitors of the monoidal category `V` are equalities of objects. -/
class IsStrict (V : Type u) [Category.{v} V] [MonoidalCategory V] : Prop where
  exists_associator_eq (X Y Z : V) : ∃ h, α_ X Y Z = eqToIso h
  exists_leftUnitor_eq (X : V) : ∃ h, λ_ X = eqToIso h
  exists_rightUnitor_eq (X : V) : ∃ h, ρ_ X = eqToIso h

instance isStrict_kirbyTangleCat : IsStrict Kirby.KirbyTangleCat where
  exists_associator_eq X Y Z := ⟨_, Kirby.KirbyTangleCat.associator_eq X Y Z⟩
  exists_leftUnitor_eq X := ⟨_, Kirby.KirbyTangleCat.leftUnitor_eq X⟩
  exists_rightUnitor_eq X := ⟨_, Kirby.KirbyTangleCat.rightUnitor_eq X⟩

section

open Enlargement

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {R : Rings θ} {E : Enlargement.{w} R}

/-- The inclusion of an equality of objects is an equality of objects. -/
theorem inclIso_eqToIso {X Y : C} (h : X = Y) :
    (inclIso (eqToIso h) : (⟨X⟩ : E.Obj) ≅ ⟨Y⟩) = eqToIso (congrArg Obj.mk h) := by
  subst h
  rfl

/-- An enlargement of a strict category is strict. -/
instance isStrict_obj [IsStrict C] : IsStrict E.Obj where
  exists_associator_eq X Y Z := by
    obtain ⟨h, e⟩ := IsStrict.exists_associator_eq X.base Y.base Z.base
    exact ⟨_, (congrArg inclIso e).trans (inclIso_eqToIso h)⟩
  exists_leftUnitor_eq X := by
    obtain ⟨h, e⟩ := IsStrict.exists_leftUnitor_eq X.base
    exact ⟨_, (congrArg inclIso e).trans (inclIso_eqToIso h)⟩
  exists_rightUnitor_eq X := by
    obtain ⟨h, e⟩ := IsStrict.exists_rightUnitor_eq X.base
    exact ⟨_, (congrArg inclIso e).trans (inclIso_eqToIso h)⟩

end

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [IsStrict V]

/-- The morphisms of a strict monoidal category form a monoid: the product of two morphisms is their
tensor product. -/
@[reducible] def arrowMonoid : Monoid (Arrow V) where
  one := Arrow.mk (𝟙 (𝟙_ V))
  mul f g := Arrow.mk (f.hom ⊗ₘ g.hom)
  mul_assoc f g k := by
    obtain ⟨h, e⟩ := IsStrict.exists_associator_eq f.left g.left k.left
    obtain ⟨h', e'⟩ := IsStrict.exists_associator_eq f.right g.right k.right
    have n := associator_naturality f.hom g.hom k.hom
    rw [e, e', eqToIso.hom, eqToIso.hom, comp_eqToHom_iff, Category.assoc] at n
    exact (Arrow.mk_eq_mk_iff _ _).2 ⟨h, h', n⟩
  one_mul f := by
    obtain ⟨h, e⟩ := IsStrict.exists_leftUnitor_eq f.left
    obtain ⟨h', e'⟩ := IsStrict.exists_leftUnitor_eq f.right
    have n := leftUnitor_naturality f.hom
    rw [e, e', eqToIso.hom, eqToIso.hom, comp_eqToHom_iff, Category.assoc, ← id_tensorHom] at n
    exact (Arrow.mk_eq_mk_iff _ _).2 ⟨h, h', n⟩
  mul_one f := by
    obtain ⟨h, e⟩ := IsStrict.exists_rightUnitor_eq f.left
    obtain ⟨h', e'⟩ := IsStrict.exists_rightUnitor_eq f.right
    have n := rightUnitor_naturality f.hom
    rw [e, e', eqToIso.hom, eqToIso.hom, comp_eqToHom_iff, Category.assoc, ← tensorHom_id] at n
    exact (Arrow.mk_eq_mk_iff _ _).2 ⟨h, h', n⟩

omit [MonoidalCategory V] [IsStrict V] in
/-- Composites of equal arrows are equal. -/
theorem arrow_mk_comp_congr {X Y Z X' Y' Z' : V} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'}
    {g' : Y' ⟶ Z'} (hf : Arrow.mk f = Arrow.mk f') (hg : Arrow.mk g = Arrow.mk g') :
    Arrow.mk (f ≫ g) = Arrow.mk (f' ≫ g') := by
  obtain ⟨rfl, rfl, rfl⟩ := (Arrow.mk_eq_mk_iff _ _).1 hf
  obtain ⟨-, rfl, rfl⟩ := (Arrow.mk_eq_mk_iff _ _).1 hg
  simp

attribute [local instance] arrowMonoid

/-- A morphism from the unit, put beside a morphism. -/
theorem arrow_mk_comp_whiskerLeft {X Z B : V} (g : X ⟶ Z) (c : 𝟙_ V ⟶ B) :
    Arrow.mk (g ≫ (ρ_ Z).inv ≫ Z ◁ c) = Arrow.mk g * Arrow.mk c := by
  obtain ⟨h, e⟩ := IsStrict.exists_rightUnitor_eq X
  have key : g ≫ (ρ_ Z).inv ≫ Z ◁ c = (ρ_ X).inv ≫ (g ⊗ₘ c) := by
    rw [tensorHom_def, rightUnitor_inv_naturality_assoc]
  rw [key, e, eqToIso.inv, Arrow.arrow_mk_eqToHom_comp]
  rfl

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [IsStrict C] {θ : 𝟭 C ≅ 𝟭 C} {hθ : TensorCat.IsRibbon θ} {R : Rings θ}
  {N : ℕ}

/-- An arrow of `C`, made with the feet of the handles of `J`. -/
noncomputable def usedArrow (J : Set (Fin N)) (f : Arrow C) : Arrow (handles hθ R N).Obj :=
  Arrow.mk (used J f.hom : (⟨f.left⟩ : (handles hθ R N).Obj) ⟶ ⟨f.right⟩)

/-- Two morphisms side by side, made with different handles, are made with all of these handles. -/
theorem usedArrow_mul {J J' : Set (Fin N)} (h : Disjoint J J') (f g : Arrow C) :
    usedArrow (hθ := hθ) (R := R) J f * usedArrow J' g = usedArrow (J ∪ J') (f * g) :=
  congrArg Arrow.mk (used_tensorHom (W := ⟨f.left⟩) (X := ⟨f.right⟩) (Y := ⟨g.left⟩)
    (Z := ⟨g.right⟩) h f.hom g.hom)

/-- The unit of the monoid of morphisms is made without handles. -/
theorem usedArrow_one : usedArrow (hθ := hθ) (R := R) (N := N) ∅ 1 = 1 :=
  congrArg Arrow.mk (used_empty _)

/-- A row of arrows, each made with handles of its own. -/
theorem prod_map_usedArrow {ι : Type*} (L : List ι) (J : ι → Set (Fin N)) (f : ι → Arrow C)
    (h : L.Pairwise fun i j => Disjoint (J i) (J j)) :
    (L.map fun i => usedArrow (hθ := hθ) (R := R) (J i) (f i)).prod =
      usedArrow (⋃ i ∈ L, J i) (L.map f).prod := by
  induction L with
  | nil =>
    simp
    exact usedArrow_one.symm
  | cons i L ih =>
    rw [List.pairwise_cons] at h
    rw [List.map_cons, List.prod_cons, ih h.2, usedArrow_mul]
    · simp
    · simpa using h.1

end

end FurtherNotions.KirbyPlug
