/-
Braided functors that factor through a fully faithful braided functor.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Lifting braided functors along fully faithful functors

Let `F` be a functor whose composite with a fully faithful braided functor `G` is isomorphic to a
braided functor `F'`.  Then `F` is braided, with the comparison maps that `G` carries to those of
`F'`.

## Main definitions

* `Published2.Links.BraidedLift.braided`: the braided structure of `F`.

## Main results

* `Published2.Links.BraidedLift.map_tensorIso`, `Published2.Links.BraidedLift.map_unitIso`: the
  images of its comparison maps.
* `Published2.Links.BraidedLift.braided_heq`: a braided structure is determined by its comparison
  maps.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace Published2.Links.BraidedLift

variable {C D D' : Type*} [Category C] [Category D] [Category D'] [MonoidalCategory C]
  [MonoidalCategory D] [MonoidalCategory D']

section Monoidal

variable (G : D ⥤ D') [G.Full] [G.Faithful] [G.Monoidal] (F' : C ⥤ D') [F'.Monoidal] (F : C ⥤ D)
  (e : ∀ X, G.obj (F.obj X) ≅ F'.obj X)

/-- The comparison map of the tensor products. -/
def tensorIso (X Y : C) : F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y) :=
  G.preimageIso ((Functor.Monoidal.μIso G (F.obj X) (F.obj Y)).symm ≪≫ (e X ⊗ᵢ e Y) ≪≫
    Functor.Monoidal.μIso F' X Y ≪≫ (e (X ⊗ Y)).symm)

/-- The comparison map of the units. -/
def unitIso : 𝟙_ D ≅ F.obj (𝟙_ C) :=
  G.preimageIso ((Functor.Monoidal.εIso G).symm ≪≫ Functor.Monoidal.εIso F' ≪≫ (e (𝟙_ C)).symm)

theorem map_tensorIso (X Y : C) : G.map (tensorIso G F' F e X Y).hom =
    δ G (F.obj X) (F.obj Y) ≫ ((e X).hom ⊗ₘ (e Y).hom) ≫ μ F' X Y ≫ (e (X ⊗ Y)).inv := by
  simp [tensorIso]

theorem map_unitIso : G.map (unitIso G F' F e).hom = η G ≫ ε F' ≫ (e (𝟙_ C)).inv := by
  simp [unitIso]

/-- The data of the monoidal structure. -/
def coreMonoidal
    (he : ∀ {X Y : C} (f : X ⟶ Y), G.map (F.map f) = (e X).hom ≫ F'.map f ≫ (e Y).inv) :
    F.CoreMonoidal where
  εIso := unitIso G F' F e
  μIso := tensorIso G F' F e
  μIso_hom_natural_left {X Y} f Z := G.map_injective <| by
    rw [G.map_comp, G.map_comp, map_tensorIso, map_tensorIso, he,
      Functor.Monoidal.map_whiskerRight, he]
    simp only [tensorHom_def, comp_whiskerRight, Category.assoc, Functor.Monoidal.μ_δ_assoc,
      inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc]
    rw [← whisker_exchange_assoc, μ_natural_left_assoc]
  μIso_hom_natural_right {X Y} Z f := G.map_injective <| by
    rw [G.map_comp, G.map_comp, map_tensorIso, map_tensorIso, he,
      Functor.Monoidal.map_whiskerLeft, he]
    simp only [tensorHom_def', MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Functor.Monoidal.μ_δ_assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id_assoc]
    rw [whisker_exchange_assoc, μ_natural_right_assoc]
  associativity X Y Z := G.map_injective <| by
    have h1 : G.obj (F.obj X) ◁ (e (Y ⊗ Z)).inv ≫ (e X).hom ▷ G.obj (F.obj (Y ⊗ Z)) ≫
        F'.obj X ◁ (e (Y ⊗ Z)).hom = (e X).hom ▷ F'.obj (Y ⊗ Z) := by
      rw [whisker_exchange_assoc, whiskerLeft_inv_hom, Category.comp_id]
    have h2 : μ F' X Y ▷ G.obj (F.obj Z) ≫ F'.obj (X ⊗ Y) ◁ (e Z).hom =
        (F'.obj X ⊗ F'.obj Y) ◁ (e Z).hom ≫ μ F' X Y ▷ F'.obj Z := (whisker_exchange _ _).symm
    simp only [G.map_comp, map_tensorIso, he, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator, Category.assoc,
      Functor.Monoidal.μ_δ_assoc, Iso.inv_hom_id_assoc, comp_whiskerRight, tensorHom_def,
      MonoidalCategory.whiskerLeft_comp, inv_hom_whiskerRight_assoc,
      Functor.Monoidal.whiskerLeft_μ_δ_assoc]
    rw [reassoc_of% h1, reassoc_of% h2, Functor.Monoidal.whiskerRight_μ_δ_assoc,
      associator_naturality_right_assoc, associator_naturality_middle_assoc,
      associator_naturality_left_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
      whisker_exchange_assoc]
  left_unitality X := G.map_injective <| by
    simp only [G.map_comp, map_tensorIso, map_unitIso, he, Functor.Monoidal.map_whiskerRight,
      Functor.Monoidal.map_leftUnitor, Category.assoc, Functor.Monoidal.μ_δ_assoc,
      Iso.inv_hom_id_assoc, comp_whiskerRight, tensorHom_def, inv_hom_whiskerRight_assoc]
    rw [← whisker_exchange_assoc, Functor.Monoidal.whiskerRight_ε_η_assoc,
      leftUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
  right_unitality X := G.map_injective <| by
    simp only [G.map_comp, map_tensorIso, map_unitIso, he, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_rightUnitor, Category.assoc, Functor.Monoidal.μ_δ_assoc,
      Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp, tensorHom_def',
      whiskerLeft_inv_hom_assoc]
    rw [whisker_exchange_assoc, Functor.Monoidal.whiskerLeft_ε_η_assoc,
      rightUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

end Monoidal

variable [BraidedCategory C] [BraidedCategory D] [BraidedCategory D']

/-- A functor `F` is braided if its composite with a fully faithful braided functor `G` is, by the
isomorphisms `e`, a braided functor `F'`. -/
@[instance_reducible]
def braided (G : D ⥤ D') [G.Full] [G.Faithful] [G.Braided] (F' : C ⥤ D') [F'.Braided]
    (F : C ⥤ D) (e : ∀ X, G.obj (F.obj X) ≅ F'.obj X)
    (he : ∀ {X Y : C} (f : X ⟶ Y), G.map (F.map f) = (e X).hom ≫ F'.map f ≫ (e Y).inv) :
    F.Braided where
  toMonoidal := (coreMonoidal G F' F e he).toMonoidal
  braided X Y := G.map_injective <| by
    change G.map ((tensorIso G F' F e X Y).hom ≫ F.map (β_ X Y).hom) =
      G.map ((β_ (F.obj X) (F.obj Y)).hom ≫ (tensorIso G F' F e Y X).hom)
    rw [G.map_comp, G.map_comp, map_tensorIso, map_tensorIso, he, Functor.map_braiding,
      Functor.map_braiding]
    simp

/-- Braided structures on equal functors are equal if their comparison maps are. -/
theorem braided_heq {F F' : C ⥤ D} (h : F = F') {B : F.Braided} {B' : F'.Braided}
    (hε : ε F ≍ ε F') (hμ : ∀ X Y, μ F X Y ≍ μ F' X Y) : B ≍ B' := by
  subst h
  obtain ⟨_⟩ := B
  obtain ⟨_⟩ := B'
  refine heq_of_eq ?_
  congr 1
  exact Functor.Monoidal.toLaxMonoidal_injective _ (Functor.LaxMonoidal.ext (eq_of_heq hε)
    (funext fun X => funext fun Y => eq_of_heq (hμ X Y)))

end Published2.Links.BraidedLift
