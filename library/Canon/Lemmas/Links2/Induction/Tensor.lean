/-
Induction to the equivariantization of a monoidal category as a lax monoidal functor.
-/
import Canon.Lemmas.TensorCat.EquivariantObject
import Canon.Published2.Induction
import Canon.Published2.Induction.TensorMap
import Canon.TensorCat.Equivariantization.Monoidal

/-!
# Induction as a lax monoidal functor

For an action `T` of a finite group on a monoidal category, the morphism from the tensor product of
two induced objects to the induced object of the tensor product and the morphism from the unit object
to its induced object are morphisms of equivariant objects. They make the induction functor lax
monoidal.

* `Published2.Induction.toEquivariant T`: the induction functor to `TensorCat.Equivariant T`.
* `Published2.Induction.unitMap T`: the morphism from the unit object to its induced object.
* `Published2.Induction.laxMonoidal T`: the lax monoidal structure of the induction functor.
-/

noncomputable section

namespace Published2.Induction

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

universe w v u

/-- The isomorphism of the induced object for `h`, followed by the projection to a summand. -/
theorem structureIso_comp_π {G : Type w} [Group G] [Finite G] {C : Type u} [Category.{v} C]
    [Preadditive C] [HasFiniteBiproducts C] (T : CategoryGroupAction G C) (X : C) (h g : G) :
    (structureIso T X h).hom ≫ biproduct.π (fun g => (T.F g).obj X) (h * g) =
      (T.F h).map (biproduct.π (fun g => (T.F g).obj X) g) ≫ (T.γ h g).hom.app X := by
  refine hom_ext_map fun k => ?_
  rw [reassoc_of% map_ι_structureIso, ← Functor.map_comp_assoc]
  by_cases hk : k = g
  · subst hk
    simp
  · rw [biproduct.ι_π_ne _ hk, biproduct.ι_π_ne _ fun e => hk (mul_left_cancel e)]
    simp

variable {G : Type w} [Group G] [Finite G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [HasFiniteBiproducts C] (T : GroupAction G C)

/-- The induction functor of an action on a monoidal category, with values in the monoidal category
of equivariant objects. -/
def toEquivariant : C ⥤ Equivariant T :=
  functor T.toCategoryGroupAction ⋙ (EquivariantObject.equivalenceEquivariant T).inverse

/-- The isomorphism that permutes the summands, for the functors of the action on the monoidal
category. -/
def permuteIso (X : C) (h : G) :
    (T.F h).obj (⨁ fun g => (T.F g).obj X) ≅ ⨁ fun g => (T.F g).obj X :=
  structureIso T.toCategoryGroupAction X h

/-- This isomorphism, followed by the projection to a summand. -/
theorem permuteIso_comp_π (X : C) (h g : G) :
    (permuteIso T X h).hom ≫ biproduct.π (fun g => (T.F g).obj X) (h * g) =
      (T.F h).map (biproduct.π (fun g => (T.F g).obj X) g) ≫ (T.γ h g).hom.app X :=
  structureIso_comp_π T.toCategoryGroupAction X h g

/-- The product of induced objects commutes with the isomorphisms that permute the summands. -/
theorem map_tensorMap (X Y : C) (h : G) :
    (T.F h).map (tensorMap T X Y) ≫ (permuteIso T (X ⊗ Y) h).hom =
      (δ (T.F h) _ _ ≫ ((permuteIso T X h).hom ⊗ₘ (permuteIso T Y h).hom)) ≫ tensorMap T X Y := by
  refine biproduct.hom_ext _ _ fun j => ?_
  obtain ⟨g, rfl⟩ : ∃ g, h * g = j := ⟨h⁻¹ * j, mul_inv_cancel_left h j⟩
  have h2 := NatTrans.IsMonoidal.tensor (τ := (T.γ h g).hom) (X := X) (Y := Y)
  rw [Category.assoc, permuteIso_comp_π, tensorMap, ← Functor.map_comp_assoc,
    Category.assoc, Category.assoc, biproduct.lift_π, biproduct.lift_π, tensorHom_comp_tensorHom_assoc,
    permuteIso_comp_π, permuteIso_comp_π, ← tensorHom_comp_tensorHom_assoc, ← h2]
  simp

/-- The morphism from the unit object to the induced object of the unit. -/
def unitMap : 𝟙_ C ⟶ ⨁ fun g => (T.F g).obj (𝟙_ C) :=
  biproduct.lift fun g => ε (T.F g)

/-- This morphism commutes with the isomorphisms that permute the summands. -/
theorem map_unitMap (h : G) :
    (T.F h).map (unitMap T) ≫ (permuteIso T (𝟙_ C) h).hom = η (T.F h) ≫ unitMap T := by
  refine biproduct.hom_ext _ _ fun j => ?_
  obtain ⟨g, rfl⟩ : ∃ g, h * g = j := ⟨h⁻¹ * j, mul_inv_cancel_left h j⟩
  have h2 := NatTrans.IsMonoidal.unit (τ := (T.γ h g).hom)
  rw [Category.assoc, permuteIso_comp_π, unitMap, ← Functor.map_comp_assoc, Category.assoc,
    biproduct.lift_π, biproduct.lift_π, ← h2]
  simp

/-- The projection of `tensorMap` to a summand. -/
@[reassoc]
theorem tensorMap_π (X Y : C) (g : G) :
    tensorMap T X Y ≫ biproduct.π (fun g => (T.F g).obj (X ⊗ Y)) g =
      (biproduct.π (fun g => (T.F g).obj X) g ⊗ₘ biproduct.π (fun g => (T.F g).obj Y) g) ≫
        μ (T.F g) X Y :=
  biproduct.lift_π _ _

/-- The projection of `unitMap` to a summand. -/
theorem unitMap_π (g : G) :
    unitMap T ≫ biproduct.π (fun g => (T.F g).obj (𝟙_ C)) g = ε (T.F g) :=
  biproduct.lift_π _ _

theorem tensorMap_natural_left {X X' : C} (f : X ⟶ X') (Y : C) :
    biproduct.map (fun g => (T.F g).map f) ▷ (⨁ fun g => (T.F g).obj Y) ≫ tensorMap T X' Y =
      tensorMap T X Y ≫ biproduct.map fun g => (T.F g).map (f ▷ Y) := by
  refine biproduct.hom_ext _ _ fun g => ?_
  rw [Category.assoc, tensorMap_π, Category.assoc, biproduct.map_π, tensorMap_π_assoc,
    ← μ_natural_left, ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, biproduct.map_π, Category.id_comp, Category.comp_id]

theorem tensorMap_natural_right {Y Y' : C} (X : C) (f : Y ⟶ Y') :
    (⨁ fun g => (T.F g).obj X) ◁ biproduct.map (fun g => (T.F g).map f) ≫ tensorMap T X Y' =
      tensorMap T X Y ≫ biproduct.map fun g => (T.F g).map (X ◁ f) := by
  refine biproduct.hom_ext _ _ fun g => ?_
  rw [Category.assoc, tensorMap_π, Category.assoc, biproduct.map_π, tensorMap_π_assoc,
    ← μ_natural_right, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, biproduct.map_π, Category.id_comp, Category.comp_id]

theorem tensorMap_associativity (X Y Z : C) :
    tensorMap T X Y ▷ (⨁ fun g => (T.F g).obj Z) ≫ tensorMap T (X ⊗ Y) Z ≫
        biproduct.map (fun g => (T.F g).map (α_ X Y Z).hom) =
      (α_ _ _ _).hom ≫ (⨁ fun g => (T.F g).obj X) ◁ tensorMap T Y Z ≫ tensorMap T X (Y ⊗ Z) := by
  refine biproduct.hom_ext _ _ fun g => ?_
  have h1 : ∀ {A B D E : C} (f : A ⟶ B) (f' : B ⟶ D) (k : E ⟶ (T.F g).obj Z),
      (f ≫ f') ⊗ₘ k = (f ⊗ₘ k) ≫ f' ▷ _ := fun f f' k => by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  have h2 : ∀ {A B D E : C} (f : A ⟶ B) (f' : B ⟶ D) (k : E ⟶ (T.F g).obj X),
      k ⊗ₘ (f ≫ f') = (k ⊗ₘ f) ≫ _ ◁ f' := fun f f' k => by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  simp only [Category.assoc, biproduct.map_π, tensorMap_π, tensorMap_π_assoc]
  rw [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    tensorMap_π, tensorMap_π, Category.id_comp, Category.id_comp, h1, h2, Category.assoc,
    Category.assoc, Functor.LaxMonoidal.associativity, associator_naturality_assoc]

theorem tensorMap_left_unitality (X : C) :
    (λ_ (⨁ fun g => (T.F g).obj X)).hom =
      unitMap T ▷ (⨁ fun g => (T.F g).obj X) ≫ tensorMap T (𝟙_ C) X ≫
        biproduct.map fun g => (T.F g).map (λ_ X).hom := by
  refine biproduct.hom_ext _ _ fun g => ?_
  simp only [Category.assoc, biproduct.map_π, tensorMap_π_assoc]
  rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, unitMap_π, Category.id_comp,
    tensorHom_def'_assoc, ← Functor.LaxMonoidal.left_unitality, leftUnitor_naturality]

theorem tensorMap_right_unitality (X : C) :
    (ρ_ (⨁ fun g => (T.F g).obj X)).hom =
      (⨁ fun g => (T.F g).obj X) ◁ unitMap T ≫ tensorMap T X (𝟙_ C) ≫
        biproduct.map fun g => (T.F g).map (ρ_ X).hom := by
  refine biproduct.hom_ext _ _ fun g => ?_
  simp only [Category.assoc, biproduct.map_π, tensorMap_π_assoc]
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, unitMap_π, Category.id_comp,
    tensorHom_def_assoc, ← Functor.LaxMonoidal.right_unitality, rightUnitor_naturality]

/-- The lax monoidal structure of the induction functor from a monoidal category with an action of a
finite group to its equivariantization. -/
instance laxMonoidal : (toEquivariant T).LaxMonoidal where
  ε := ⟨unitMap T, map_unitMap T⟩
  μ X Y := ⟨tensorMap T X Y, map_tensorMap T X Y⟩
  μ_natural_left f Y := Equivariant.hom_ext (tensorMap_natural_left T f Y)
  μ_natural_right X f := Equivariant.hom_ext (tensorMap_natural_right T X f)
  associativity X Y Z := Equivariant.hom_ext (tensorMap_associativity T X Y Z)
  left_unitality X := Equivariant.hom_ext (tensorMap_left_unitality T X)
  right_unitality X := Equivariant.hom_ext (tensorMap_right_unitality T X)

end Published2.Induction
