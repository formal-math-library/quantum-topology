import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Canon.Other.Proofs.Lemmas.Category.BijectiveMap
import Canon.Lemmas.InfinityCat.Operators.Dualisable
import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Canon.Lemmas.InfinityCat.Operators.UnderlyingFunctor

/-!
# Monoidal functors that are bijective on maps out of the unit

A monoidal functor that is bijective on the maps out of the unit is bijective on the maps out of
every object with a right dual: these are maps out of the unit into tensor products with the dual.
So a symmetric monoidal functor of infinity-categories that is bijective on the classes of maps
out of a unit object is bijective on those out of every dualisable object.

## Main results

* `CategoryTheory.Functor.bijective_map_of_exactPairing`: the statement for monoidal categories.
* `InfinityCat.Operators.bijective_hoFunctor_map_of_isDualisable`: the statement for symmetric
  monoidal infinity-categories.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial
open Functor.LaxMonoidal (μ)
open Functor.OplaxMonoidal (δ)

namespace CategoryTheory.Functor

variable {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]

/-- With a right dual, maps out of an object are maps out of the unit. -/
theorem bijective_coevaluation_whiskerRight {X Y : C} [ExactPairing X Y] (Z : C) :
    Function.Bijective fun f : X ⟶ Z => η_ X Y ≫ f ▷ Y := by
  refine ⟨fun f g h => ?_, fun g => ?_⟩
  · refine (cancel_epi (λ_ X).hom).1 ((tensorRightHomEquiv (𝟙_ C) X Y Z).injective ?_)
    simpa [tensorRightHomEquiv] using h
  · obtain ⟨f, rfl⟩ := (tensorRightHomEquiv (𝟙_ C) X Y Z).surjective g
    exact ⟨(λ_ X).inv ≫ f, by simp [tensorRightHomEquiv, unitors_equal]⟩

/-- A monoidal functor that is bijective on the maps out of the unit is bijective on the maps out
of an object with a right dual. -/
theorem bijective_map_of_exactPairing (F : C ⥤ D) [F.Monoidal]
    (h : ∀ W : C, Function.Bijective (F.map : (𝟙_ C ⟶ W) → _)) {X Y : C} [ExactPairing X Y]
    (Z : C) : Function.Bijective (F.map : (X ⟶ Z) → _) := by
  let _ := Monoidal.mapExactPairing F X Y
  have key : ∀ f : X ⟶ Z, η_ (F.obj X) (F.obj Y) ≫ F.map f ▷ F.obj Y =
      LaxMonoidal.ε F ≫ F.map (η_ X Y ≫ f ▷ Y) ≫ δ F Z Y := fun f => by
    rw [show η_ (F.obj X) (F.obj Y) = LaxMonoidal.ε F ≫ F.map (η_ X Y) ≫ δ F X Y from rfl]
    simp [OplaxMonoidal.δ_natural_left]
  have hb : Function.Bijective fun g : F.obj (𝟙_ C) ⟶ F.obj (Z ⊗ Y) =>
      LaxMonoidal.ε F ≫ g ≫ δ F Z Y := by
    refine ⟨fun a b hab => ?_, fun g => ⟨OplaxMonoidal.η F ≫ g ≫ μ F Z Y, by simp⟩⟩
    simpa using congrArg (fun g => OplaxMonoidal.η F ≫ g ≫ μ F Z Y) hab
  refine (Function.Bijective.of_comp_iff'
    (bijective_coevaluation_whiskerRight (X := F.obj X) (Y := F.obj Y) (F.obj Z)) _).1 ?_
  convert hb.comp ((h (Z ⊗ Y)).comp (bijective_coevaluation_whiskerRight Z)) using 1
  exact funext key

omit [MonoidalCategory C] [MonoidalCategory D] in
/-- Bijectivity on the maps out of an object passes along a square of equivalences. -/
theorem bijective_map_iff_of_square {C' D' : Type*} [Category C'] [Category D'] {F : C ⥤ D}
    {G : C' ⥤ D'} {L : C ⥤ C'} {L' : D ⥤ D'} [L.Full] [L.Faithful] [L'.Full] [L'.Faithful]
    (α : F ⋙ L' ≅ L ⋙ G) (X Z : C) :
    Function.Bijective (F.map : (X ⟶ Z) → _) ↔
      Function.Bijective (G.map : (L.obj X ⟶ L.obj Z) → _) := by
  let e : (F.obj X ⟶ F.obj Z) ≃ (G.obj (L.obj X) ⟶ G.obj (L.obj Z)) :=
    ((FullyFaithful.ofFullyFaithful L').homEquiv).trans ((α.app X).homCongr (α.app Z))
  have he : e ∘ F.map = G.map ∘ (L.map : (X ⟶ Z) → _) := funext fun f => by
    change α.inv.app X ≫ L'.map (F.map f) ≫ α.hom.app Z = G.map (L.map f)
    rw [show L'.map (F.map f) ≫ α.hom.app Z = α.hom.app X ≫ G.map (L.map f) from
      α.hom.naturality f, Iso.inv_hom_id_app_assoc]
  rw [← Function.Bijective.of_comp_iff' e.bijective F.map, he,
    Function.Bijective.of_comp_iff _ ⟨L.map_injective, L.map_surjective⟩]

end CategoryTheory.Functor

namespace InfinityCat.Operators

variable {C D : SymmetricMonoidalInfinityCategory.{u}} {F : C.total ⟶ D.total}

/-- **A symmetric monoidal functor that is bijective on the classes of maps out of a unit object is
so on those out of every dualisable object.** -/
theorem bijective_hoFunctor_map_of_isDualisable (hF : IsSymMonFunctor C.proj D.proj F)
    {z : (underlying C.proj : SSet.{u}) _⦋0⦌} (hz : C.IsUnitObject z)
    (h : ∀ W, Function.Bijective ((SSet.hoFunctor.map (underlyingMap F hF.1)).toFunctor.map :
      (SSet.hoObj z ⟶ W) → _))
    {x : (underlying C.proj : SSet.{u}) _⦋0⦌} (hx : IsDualisable C.proj x)
    (W : SSet.hoFunctor.obj (underlying C.proj : SSet.{u})) :
    Function.Bijective ((SSet.hoFunctor.map (underlyingMap F hF.1)).toFunctor.map :
      (SSet.hoObj x ⟶ W) → _) := by
  have := isEquivalence_underlyingToColours C
  have := isEquivalence_underlyingToColours D
  obtain ⟨y, ⟨p⟩⟩ := isDualisable_iff_exactPairing.1 hx
  obtain ⟨i⟩ := nonempty_objColour_iso_unit hz
  let L := underlyingToColours C
  have hsq := fun X W => Functor.bijective_map_iff_of_square
    (L := L) (L' := underlyingToColours D) (underlyingColoursIso hF) X W
  refine (hsq _ W).2 (Functor.bijective_map_of_exactPairing _ (fun V => ?_)
    (X := L.obj (SSet.hoObj x)) (Y := y) _)
  exact Canon.bijective_map_of_iso (homotopyColours hF) i.symm (L.objObjPreimageIso V).symm
    ((hsq _ (L.objPreimage V)).1 (h _))

end InfinityCat.Operators
