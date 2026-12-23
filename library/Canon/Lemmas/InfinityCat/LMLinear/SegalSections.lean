/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.LMLinear.CutLetters
import Canon.Lemmas.InfinityCat.MarkedDescent.Legs

/-!
# Sections over the arrows to the diagram of a left module

Let `s` be an object of the category of operators of left modules.  CoCartesian sections over the
category of all maps from `s` to the diagram of a left module are determined by their values at the
letters of `s`, as soon as the fibre over every inert map is the product of those over its letters.

## Main definitions and results

* `InfinityCat.CutArrows.toSmall`: the maps from `s` to the diagram, as a small category.
* `InfinityCat.CutArrows.descends_letters`: descent to the letters.
* `InfinityCat.CutArrows.SplitsLetters`: the Segal condition for coefficients over `Δᵒᵖ × [1]`.
* `InfinityCat.CutArrows.descends_proj_letters`: descent of sections with such coefficients.
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open InfinityCat.KanExtension

noncomputable section

namespace InfinityCat

/-- Legs in a category are legs in its small copy. -/
theorem KanExtension.AreLegs.asSmall {C : Type} [SmallCategory C] {P : ObjectProperty C} {b : C}
    {I : Type} {c : I → C} {a : ∀ i, b ⟶ c i} (h : AreLegs P a) :
    AreLegs (Q := AsSmall.{u} C) (P.inverseImage AsSmall.down)
      fun i => (AsSmall.up : C ⥤ AsSmall.{u} C).map (a i) where
  mem i := h.mem i
  existsUnique {y} hy f := by
    obtain ⟨⟨i, g⟩, hg, hu⟩ := h.existsUnique hy (AsSmall.down.map f)
    refine ⟨⟨i, ⟨g⟩⟩, ULift.ext _ _ hg, fun ⟨j, k⟩ hk => ?_⟩
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (hu ⟨j, k.down⟩ (congrArg ULift.down hk))
    exact congrArg (Sigma.mk j) (ULift.ext _ _ (eq_of_heq h))

namespace CutArrows

variable (s : LM)

/-- The functor `lcutGammaFunctor` between small categories. -/
abbrev smallGamma : AsSmall.{u} (SimplexCategoryᵒᵖ × Fin 2) ⥤ AsSmall.{u} LM :=
  AsSmall.down ⋙ lcutGammaFunctor ⋙ AsSmall.up

/-- The maps from `s` to the diagram of a left module, in small categories. -/
def toSmall : StructuredArrow s lcutGammaFunctor ⥤
    StructuredArrow ((AsSmall.up : LM ⥤ AsSmall.{u} LM).obj s) smallGamma.{u} where
  obj x := StructuredArrow.mk (Y := AsSmall.up.obj x.right) (AsSmall.up.map x.hom)
  map f := StructuredArrow.homMk (AsSmall.up.map f.right)
    (ULift.ext _ _ (StructuredArrow.w f))

instance : (toSmall.{u} s).IsEquivalence where
  faithful := ⟨fun {_ _} _ _ h => StructuredArrow.hom_ext _ _
    (congrArg (fun k => ULift.down (StructuredArrow.Hom.right k)) h)⟩
  full := ⟨fun {_ _} f => ⟨StructuredArrow.homMk f.right.down
    (congrArg ULift.down (StructuredArrow.w f)), rfl⟩⟩
  essSurj := ⟨fun y => ⟨StructuredArrow.mk (Y := AsSmall.down.obj y.right) (AsSmall.down.map y.hom),
    ⟨Iso.refl _⟩⟩⟩

/-- The letters of `s` among all maps from `s` to the diagram. -/
abbrev smallLetter (l : ULift.{u} (Fin s.n)) :
    StructuredArrow ((AsSmall.up : LM ⥤ AsSmall.{u} LM).obj s) smallGamma.{u} :=
  (toSmall.{u} s).obj (letter l.down).obj

/-- The letters of `s`, as a functor to the small category of letters. -/
def smallLetters : Discrete (ULift.{u} (Fin s.n)) ⥤
    ((IsLetter (s := s)).inverseImage (AsSmall.down : AsSmall.{u} _ ⥤ _)).FullSubcategory :=
  Discrete.functor fun l => ⟨AsSmall.up.obj (letter l.down), isLetter_letter l.down⟩

instance : (smallLetters.{u} s).IsEquivalence where
  faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  full := ⟨fun {l l'} f => by
    obtain ⟨g, -⟩ := (isEquivalence_letters s).full.map_surjective
      (X := ⟨l.as.down⟩) (Y := ⟨l'.as.down⟩) (ObjectProperty.homMk f.hom.down)
    obtain rfl : l = l' := Discrete.ext (ULift.ext _ _ (Discrete.eq_of_hom g))
    exact ⟨𝟙 _, ObjectProperty.hom_ext _ (ULift.ext _ _
      ((isLetter_letter l.as.down).hom_eq _ _))⟩⟩
  essSurj := ⟨fun y => by
    obtain ⟨l, ⟨e⟩⟩ := (isEquivalence_letters s).essSurj.mem_essImage
      ⟨AsSmall.down.obj y.obj, y.property⟩
    exact ⟨⟨⟨l.as⟩⟩, ⟨ObjectProperty.isoMk _ (AsSmall.up.mapIso ((ObjectProperty.ι _).mapIso e))⟩⟩⟩

variable {s} {X S : SSet.{u}} [Quasicategory S] {q : X ⟶ S} (hq : IsCoCartesianFibration q)

include hq in
/-- **CoCartesian sections descend to the letters** if the letters of every inert map split the
fibre over it. -/
theorem descends_letters
    (v : nerve (StructuredArrow ((AsSmall.up : LM ⥤ AsSmall.{u} LM).obj s) smallGamma.{u}) ⟶ S)
    (hs : ∀ (x : InertArrows s) (y : Fin (lcutGammaFunctor.obj x.obj.right).n → InertArrows s)
      (a : ∀ i, x ⟶ y i), (∀ i, IsLetter (y i)) →
      (∀ i j, (LM.Hom.toAss (lcutGammaFunctor.map (a i).hom.right)).fibre j = [i]) →
      SplitsFibreOver q fun i => (nerve.edgeMk ((toSmall.{u} s).map (a i).hom)).map v) :
    MarkedPair.Descends q v (nerveMap (Discrete.functor (smallLetter.{u} s))) := by
  have := isLeftAdjoint_ι s
  have : (AsSmall.down : AsSmall.{u} (InertArrows s) ⥤ _).IsEquivalence :=
    AsSmall.equiv.isEquivalence_inverse
  let E : AsSmall.{u} (InertArrows s) ⥤ _ := AsSmall.down ⋙ IsInertArrow.ι ⋙ toSmall.{u} s
  have h₁ : MarkedPair.Descends q v (nerveMap E) :=
    MarkedPair.descends_of_adjunction hq (Adjunction.ofIsLeftAdjoint E) v
  choose l a ha ha' using exists_areLegs (s := s)
  have h₂ := MarkedPair.descends_ι_of_areLegs hq (fun x => (ha (AsSmall.down.obj x)).asSmall)
    (nerveMap E ≫ v) fun x => (hs (AsSmall.down.obj x) _ (a _) (fun i => isLetter_letter _)
      fun i => (ha' _ i).2).of_eq (congrArg (v.app _) (ComposableArrows.ext₀ rfl)) fun i =>
        congrArg (v.app _) (ComposableArrows.ext₁ rfl rfl
          ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have h₃ := (h₁.comp h₂).comp (MarkedPair.descends_of_adjunction hq
    (Adjunction.ofIsLeftAdjoint (smallLetters.{u} s)) _)
  rwa [smallLetters, ← Category.assoc, nerveMap_discreteFunctor_comp,
    nerveMap_discreteFunctor_comp] at h₃

/-- The **Segal condition** for coefficients over `Δᵒᵖ × [1]`: the fibre over an object is the
product of those over the letters of its value under the diagram of a left module. -/
def SplitsLetters (P : X ⟶ nerve (AsSmall.{u} (SimplexCategoryᵒᵖ × Fin 2))) : Prop :=
  ∀ (x : SimplexCategoryᵒᵖ × Fin 2)
    (y : Fin (lcutGammaFunctor.obj x).n → SimplexCategoryᵒᵖ × Fin 2) (a : ∀ i, x ⟶ y i),
    (∀ i, (lcutGammaFunctor.obj (y i)).n = 1) →
    (∀ i j, (LM.Hom.toAss (lcutGammaFunctor.map (a i))).fibre j = [i]) →
    SplitsFibreOver P fun i =>
      nerve.edgeMk ((AsSmall.up : _ ⥤ AsSmall.{u} (SimplexCategoryᵒᵖ × Fin 2)).map (a i))

/-- **Sections with coefficients over `Δᵒᵖ × [1]`** descend to the letters if the coefficients
satisfy the Segal condition. -/
theorem descends_proj_letters {P : X ⟶ nerve (AsSmall.{u} (SimplexCategoryᵒᵖ × Fin 2))}
    (hP : IsCoCartesianFibration P) (hs : SplitsLetters P) (s : LM) :
    MarkedPair.Descends P (nerveMap (StructuredArrow.proj
      ((AsSmall.up : LM ⥤ AsSmall.{u} LM).obj s) smallGamma.{u}))
        (nerveMap (Discrete.functor (smallLetter.{u} s))) :=
  descends_letters hP _ fun x y a hy ha =>
    (hs x.obj.right (fun i => (y i).obj.right) (fun i => (a i).hom.right) hy ha).of_eq
      (ComposableArrows.ext₀ rfl) fun _ => ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm

end CutArrows

end InfinityCat
