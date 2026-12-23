import Canon.CategoryTheory.Bicategory.Monoidal.BraidedHomomorphism
import Canon.CategoryTheory.Bicategory.Linear.KLinear
import Canon.CategoryTheory.Bicategory.Transformation
import Canon.Lemmas.HigherFusion.FusionTwo.LinearisationMonoidal
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Functoriality of the linearisation

A functor `F : C ⥤ D` gives a pseudofunctor of linearisations that keeps scalars, an equivalence of
categories gives an equivalence of bicategories, and, over a ring with a single unit, a braided
monoidal functor gives a braided monoidal homomorphism.

* `HigherFusion.Linearisation.mapPseudofunctor`: the pseudofunctor of a functor.
* `HigherFusion.Linearisation.isEquivalence_mapPseudofunctor`: it is a biequivalence when the
  functor is an equivalence.
* `HigherFusion.Linearisation.mapBraided`: the braided monoidal homomorphism of a braided
  functor.
-/

universe u v₁ v₂ w₁ w₂

open CategoryTheory Bicategory MonoidalCategory CategoryTheory.Linearisation
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace HigherFusion.Linearisation

attribute [local instance] isIso_bicategoricalComp

variable {R : Type u} [CommRing R] [Subsingleton Rˣ] {C : Type w₁} [Category.{v₁} C] {D : Type w₂}
  [Category.{v₂} D]

variable (R) in
/-- The pseudofunctor of linearisations of a functor: it keeps every scalar. -/
def mapPseudofunctor (F : C ⥤ D) : Linearisation R C ⥤ᵖ Linearisation R D where
  obj a := ⟨F.obj a.as⟩
  map f := ⟨F.map f.as⟩
  map₂ η := ⟨scalar η, η.2.imp id fun h => congrArg F.map h⟩
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId a := cellOfEq (F.map_id a.as)
  mapComp f g := cellOfEq (F.map_comp f.as g.as)
  map₂_whisker_left _ _ _ η := hom_ext (by
    show scalar η = 1 * (scalar η * 1)
    rw [one_mul, mul_one])
  map₂_whisker_right η _ := hom_ext (by
    show scalar η = 1 * (scalar η * 1)
    rw [one_mul, mul_one])
  map₂_associator _ _ _ := hom_ext (by
    show (1 : R) = 1 * (1 * (1 * (1 * 1)))
    simp)
  map₂_left_unitor _ := hom_ext (by
    show (1 : R) = 1 * (1 * 1)
    simp)
  map₂_right_unitor _ := hom_ext (by
    show (1 : R) = 1 * (1 * 1)
    simp)

/-- An equivalence of categories linearises to an equivalence of bicategories. -/
theorem isEquivalence_mapPseudofunctor (e : C ≌ D) :
    (mapPseudofunctor R e.functor).IsEquivalence := by
  let h₁ : Pseudofunctor.id (Linearisation R D) ≌
      (mapPseudofunctor R e.inverse).comp (mapPseudofunctor R e.functor) :=
    equivOfNatIso (fun a => (e.counitIso.app a.as).symm)
      (fun f => e.counitIso.inv.naturality f.as) (fun _ => rfl)
  let h₂ : Pseudofunctor.id (Linearisation R C) ≌
      (mapPseudofunctor R e.functor).comp (mapPseudofunctor R e.inverse) :=
    equivOfNatIso (fun a => e.unitIso.app a.as)
      (fun f => e.unitIso.hom.naturality f.as) (fun _ => rfl)
  exact ⟨mapPseudofunctor R e.inverse, ⟨h₁.hom, h₁.inv, ⟨h₁.unit⟩, ⟨h₁.counit⟩⟩,
    ⟨h₂.hom, h₂.inv, ⟨h₂.unit⟩, ⟨h₂.counit⟩⟩⟩

omit [Subsingleton Rˣ] in
/-- The linearised functor is linear on 2-morphisms. -/
theorem isLinear_mapPseudofunctor (F : C ⥤ D) : (mapPseudofunctor R F).IsLinear R :=
  ⟨fun _ _ => { map_add := rfl }, fun _ _ => { map_smul := fun _ _ => rfl }⟩

section Braided

variable [MonoidalCategory C] [SymmetricCategory C] [MonoidalCategory D] [SymmetricCategory D]
  (F : C ⥤ D) [F.Braided]

open Functor.LaxMonoidal

/-- The tensor comparison of the linearised functor. -/
def mapχ : ((mapPseudofunctor R F).prod (mapPseudofunctor R F)).comp (tensorAssociator R D).tensor ≌
    (tensorAssociator R C).tensor.comp (mapPseudofunctor R F) :=
  equivOfNatIso (fun X => Functor.Monoidal.μIso F X.1.as X.2.as)
    (fun f => by
      show (F.map f.1.as ⊗ₘ F.map f.2.as) ≫ μ F _ _ = μ F _ _ ≫ F.map (f.1.as ⊗ₘ f.2.as)
      exact μ_natural F f.1.as f.2.as)
    (fun _ => rfl)

/-- The unit comparison of the linearised functor. -/
def mapι : Bicategory.Equivalence (tensorUnit R D).unit
    ((mapPseudofunctor R F).obj (tensorUnit R C).unit) :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := ⟨ε F⟩) (g := ⟨Functor.OplaxMonoidal.η F⟩)
    (cellOfEq (Functor.Monoidal.ε_η F).symm) (cellOfEq (Functor.Monoidal.η_ε F))

set_option backward.isDefEq.respectTransparency false in
/-- The monoidal homomorphism of linearisations of a braided functor. -/
def mapMonoidal : MonoidalHomomorphism (monoidalBicategory R C) (monoidalBicategory R D) where
  toPseudofunctor := mapPseudofunctor R F
  χ := mapχ F
  ι := mapι F
  ω A B E := cellOfEq (by
    show (μ F A.as B.as ⊗ₘ 𝟙 (F.obj E.as)) ≫ μ F _ _ ≫
        F.map (MonoidalCategoryStruct.associator A.as B.as E.as).hom =
      (MonoidalCategoryStruct.associator _ _ _).hom ≫ (𝟙 (F.obj A.as) ⊗ₘ μ F B.as E.as) ≫ μ F _ _
    rw [tensorHom_id, id_tensorHom, associativity])
  ω_naturality := by
    intro
    intros
    refine @eq_of_isIso _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ <;> (dsimp only; infer_instance)
  γ A := cellOfEq (by
    show (λ_ (F.obj A.as)).hom =
      (ε F ⊗ₘ 𝟙 (F.obj A.as)) ≫ μ F _ _ ≫ F.map (λ_ A.as).hom
    rw [tensorHom_id, left_unitality])
  γ_naturality := by
    intro
    intros
    refine @eq_of_isIso _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ <;> (dsimp only; infer_instance)
  δ A := cellOfEq (by
    show (𝟙 (F.obj A.as) ⊗ₘ ε F) ≫ μ F _ _ ≫ F.map (ρ_ A.as).hom = (ρ_ (F.obj A.as)).hom
    rw [id_tensorHom, right_unitality])
  δ_naturality := by
    intro
    intros
    refine @eq_of_isIso _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ <;> (dsimp only; infer_instance)
  hta1 := by
    intro _ _ _ _
    refine @eq_of_isIso _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ <;>
        (dsimp only [TensorComparison.hta1Left, TensorComparison.hta1Right]; infer_instance)
  hta2 := by
    intro _ _
    refine @eq_of_isIso _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ <;>
        (dsimp only [TensorComparison.hta2Left, TensorComparison.hta2Right]; infer_instance)

set_option backward.isDefEq.respectTransparency false in
/-- The braided monoidal homomorphism of linearisations of a braided functor between symmetric
categories. -/
def mapBraided : BraidedMonoidalHomomorphism
    (symmetricMonoidalBicategory R C).toBraidedMonoidalBicategory
    (symmetricMonoidalBicategory R D).toBraidedMonoidalBicategory
    (MB := monoidalBicategory R C) (MB' := monoidalBicategory R D) where
  toMonoidalHomomorphism := mapMonoidal F
  u A B := cellOfEq (by
    show (β_ (F.obj A.as) (F.obj B.as)).hom ≫ μ F B.as A.as =
      μ F A.as B.as ≫ F.map (β_ A.as B.as).hom
    exact (Functor.LaxBraided.braided A.as B.as).symm)
  u_naturality := by
    intro
    intros
    refine @eq_of_isIso _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ <;> (dsimp only; infer_instance)
  bha1 _ _ _ := eq_of_isIso _ _
  bha2 _ _ _ := eq_of_isIso _ _

end Braided

end HigherFusion.Linearisation
