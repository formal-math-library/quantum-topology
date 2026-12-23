import Canon.Bridge.Proofs.FactorizationHomology.Bicolimit.Universal
import Canon.Lemmas.Links2.PseudoColimit.Total
import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
import Mathlib.CategoryTheory.Localization.LocalizerMorphism

/-!
# The pseudocolimit on chosen objects

In a diagram of presentable linear categories, the proofs choose small families of objects, take the
full subcategory of the total category on them and invert the morphisms whose vertical part is an
isomorphism. These are exactly the morphisms that are cocartesian in the total category. When the
functors of the diagram send chosen objects to objects isomorphic to chosen ones, the objects
isomorphic to chosen ones form a diagram of full subcategories, and the category of the proofs is
the official pseudocolimit of this diagram.

## Main definitions and results

* `Published2.Links.PseudoColimit.cocartesian_eq_inverseImage`: the morphisms that are inverted.
* `Published2.Links.PseudoColimit.localisedEquivalence`: the equivalence with the pseudocolimit.
* `Published2.Links.PseudoColimit.localisedEquivalenceIso`: it extends the inclusion of the chosen
  objects.
-/

universe w

open CategoryTheory Bicategory FactorizationHomology.Bridge
open Pseudofunctor (Grothendieck)

noncomputable section

namespace Published2.Links.PseudoColimit

/-- Composites of cocartesian morphisms with isomorphisms are cocartesian. -/
instance {𝒮 𝒳 : Type*} [Category* 𝒮] [Category* 𝒳] (p : 𝒳 ⥤ 𝒮) :
    (Published2.cocartesian p).RespectsIso := by
  refine .mk _ (fun e f hf => ?_) fun e f hf => ?_ <;>
  · have : p.IsStronglyCocartesian (p.map f) f := hf
    have := IsHomLift.map p e.hom
    have := Functor.IsStronglyCocartesian.of_isIso p (p.map e.hom) e.hom
    rw [Published2.cocartesian, p.map_comp]
    infer_instance

/-- A morphism of a full subcategory is an isomorphism when it is one in the whole category. -/
theorem isIso_iff_isIso_hom {C : Type*} [Category* C] (P : ObjectProperty C)
    {X Y : P.FullSubcategory} (v : X ⟶ Y) : IsIso v ↔ IsIso v.hom :=
  (isIso_iff_of_reflects_iso v P.ι).symm

variable {k : Type w} [CommRing k] {J : Type w} [SmallCategory J]
  {F : LocallyDiscrete J ⥤ᵖ Canon.PresentableLinearCategory.{w, w, w + 1} k}
  {B : J → Type w} (obj : ∀ j, B j → (F.obj ⟨j⟩).carrier)

/-- **The inverted morphisms.** The morphisms between chosen objects that the proofs invert are
those which are cocartesian, in the official sense, in the total category of the diagram. -/
theorem cocartesian_eq_inverseImage :
    FactorizationHomology.Bridge.cocartesian obj =
      (Published2.cocartesian (Grothendieck.forget (F.comp (underlyingCat k)))).inverseImage
        (inducedFunctor _) :=
  MorphismProperty.ext _ _ fun _ _ g => (Published2.PseudoColimit.cocartesian_iff g.hom).symm

/-- The objects of the categories of the diagram that are isomorphic to chosen ones. -/
def chosen : (F.comp (underlyingCat k)).ObjectProperty where
  prop X x := ∃ b, Nonempty (obj X.as b ≅ x)

variable {obj} in
/-- The objects isomorphic to chosen ones form a diagram if the functors of the given diagram send
chosen objects to objects isomorphic to chosen ones. -/
theorem isClosedUnderMapObj_chosen (h : ∀ {i j : J} (f : i ⟶ j) (b : B i),
    ∃ c : B j, Nonempty ((push F f).obj (obj i b) ≅ obj j c)) :
    (chosen obj).IsClosedUnderMapObj where
  map_obj := by
    rintro ⟨i⟩ ⟨j⟩ M ⟨b, ⟨e⟩⟩ ⟨f⟩
    obtain ⟨c, ⟨e'⟩⟩ := h f b
    exact ⟨c, ⟨e'.symm ≪≫ (push F f).mapIso e⟩⟩

variable [(chosen obj).IsClosedUnderMapObj]

/-- The category of the chosen objects in the total category of the diagram of the objects that are
isomorphic to chosen ones. -/
def toTotal : Total obj ⥤ Grothendieck (chosen obj).fullsubcategory where
  obj p := ⟨p.1, ⟨obj p.1 p.2, p.2, ⟨Iso.refl _⟩⟩⟩
  map g := ⟨g.hom.base, ObjectProperty.homMk g.hom.fiber⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (toTotal obj).Faithful where
  map_injective {_ _ g h} e := by
    obtain ⟨⟨f, u⟩⟩ := g
    obtain ⟨⟨f', u'⟩⟩ := h
    injection e with h₁ h₂
    obtain rfl : f = f' := h₁
    obtain rfl : u = u' := congrArg InducedCategory.Hom.hom (eq_of_heq h₂)
    rfl

instance : (toTotal obj).Full where
  map_surjective g := ⟨InducedCategory.homMk ⟨g.base, g.fiber.hom⟩, rfl⟩

instance : (toTotal obj).EssSurj where
  mem_essImage := by
    rintro ⟨j, x, b, ⟨e⟩⟩
    exact ⟨⟨j, b⟩, ⟨(Published2.PseudoColimit.inclusion (chosen obj).fullsubcategory j).mapIso
      (((chosen obj).prop ⟨j⟩).isoMk e)⟩⟩

instance : (toTotal obj).IsEquivalence where

/-- The morphisms that the proofs invert correspond to the cocartesian ones. -/
theorem inverseImage_toTotal :
    (Published2.cocartesian (Grothendieck.forget (chosen obj).fullsubcategory)).inverseImage
      (toTotal obj) = FactorizationHomology.Bridge.cocartesian obj :=
  MorphismProperty.ext _ _ fun _ q g =>
    (Published2.PseudoColimit.cocartesian_iff ((toTotal obj).map g)).trans
      (isIso_iff_isIso_hom ((chosen obj).prop ⟨q.1⟩) _)

/-- The equivalence `toTotal` and the inverted morphisms. -/
def localizer : LocalizerMorphism (FactorizationHomology.Bridge.cocartesian obj)
    (Published2.cocartesian (Grothendieck.forget (chosen obj).fullsubcategory)) :=
  .ofEq (inverseImage_toTotal obj).symm

instance : (localizer obj).IsInduced := ⟨inverseImage_toTotal obj⟩

instance : (localizer obj).functor.IsEquivalence := inferInstanceAs (toTotal obj).IsEquivalence

instance : (localizer obj).IsLocalizedEquivalence :=
  (localizer obj).isLocalizedEquivalence_of_isInduced

/-- **The pseudocolimit on chosen objects.** The localization of the category of chosen objects in
the proofs is the official pseudocolimit of the diagram of the objects that are isomorphic to chosen
ones. -/
def localisedEquivalence : Localised obj ≌ PseudoColimit (chosen obj).fullsubcategory :=
  ((localizer obj).localizedFunctor (FactorizationHomology.Bridge.cocartesian obj).Q
    (Published2.cocartesian (Grothendieck.forget (chosen obj).fullsubcategory)).Q).asEquivalence

/-- The equivalence sends the chosen objects, and the morphisms between them, to themselves in the
official pseudocolimit. -/
def localisedEquivalenceIso :
    (FactorizationHomology.Bridge.cocartesian obj).Q ⋙ (localisedEquivalence obj).functor ≅
      toTotal obj ⋙
        (Published2.cocartesian (Grothendieck.forget (chosen obj).fullsubcategory)).Q :=
  (CatCommSq.iso (localizer obj).functor (FactorizationHomology.Bridge.cocartesian obj).Q
    (Published2.cocartesian (Grothendieck.forget (chosen obj).fullsubcategory)).Q
      ((localizer obj).localizedFunctor _ _)).symm

end Published2.Links.PseudoColimit

end
