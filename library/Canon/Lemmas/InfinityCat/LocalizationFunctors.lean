import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Lemmas.InfinityCat.LocalizationDeformation

/-!
# Functors that are localizations

Whether the nerve of a functor is the localization at the morphisms that the functor sends to
isomorphisms does not change if the functor is replaced by an isomorphic one or its source by an
equivalent category.

## Main results

* `InfinityCat.isLocalizationAt_nerveMap_of_equivalence`
-/

universe v u

open CategoryTheory SSet CobordismGeneral.Localisation

namespace InfinityCat

variable {A B C : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]

/-- A functor is a localization if it is one after an equivalence of its source. -/
theorem isLocalizationAt_nerveMap_of_equivalence {F : A ⥤ C} {G : B ⥤ C}
    (hG : IsLocalizationAt (nerveEdges ((MorphismProperty.isomorphisms C).inverseImage G))
      (nerveMap G)) (e : A ≌ B) (i : e.functor ⋙ G ≅ F) : IsLocalizationAt
        (nerveEdges ((MorphismProperty.isomorphisms C).inverseImage F)) (nerveMap F) := by
  have hF {X Y : A} (f : X ⟶ Y) : IsIso (F.map f) ↔ IsIso (G.map (e.functor.map f)) :=
    (NatIso.isIso_map_iff i f).symm
  refine isLocalizationAt_of_natEquiv inferInstance inferInstance
    (isLocalizationAt_nerveMap_comp_of_deformation hG e.functor e.inverse (fun X Y f => (hF f).1)
      (fun X Y f hf => (hF _).2 ?_) e.unit (fun a => inferInstanceAs (IsIso (F.map _))) e.counitInv
        fun b => inferInstanceAs (IsIso (G.map _))) ?_
  · have : IsIso (G.map f) := hf
    exact (NatIso.isIso_map_iff (Functor.isoWhiskerRight e.counitIso G) f).2 this
  · exact natEquiv_of_areNaturallyEquivalent (CoherentNerve.areNaturallyEquivalent_nerveMap i)

end InfinityCat
