/-
The extension of a functor to ind-objects by colimits along presentations.
-/
import Canon.FoamCategories.Kirby.ColouredExtension
import Canon.Lemmas.FoamCategories.Indization.Extension
import Canon.Lemmas.FoamCategories.Kirby.ColourExtension.IndStage
import Canon.Lemmas.FoamCategories.Kirby.Presentations
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.GradedObject
import Mathlib.CategoryTheory.Limits.Pi

/-!
# Evaluating ind-objects

A functor into a category with filtered colimits extends to ind-objects: an ind-object goes to
the colimit along a presentation. The extension preserves filtered colimits and is additive when
the functor is. Bigraded spaces have filtered colimits, taken bidegree by bidegree, so functors
into ind-objects of bigraded spaces can be evaluated to functors into bigraded spaces.

## Main results

* `FoamCat.Indization.indExtendObjIso`: the value is the colimit along any presentation.
* `FoamCat.Indization.indExtend_additive`: additivity passes to the extension.
* `FoamCat.KirbyColour.eval_preservesFilteredColimits`: the bidegrees of a filtered colimit.
-/

noncomputable section

universe v u v' u'

open CategoryTheory CategoryTheory.Limits

attribute [local instance] FoamCat.Indization.preadditive

namespace FoamCat.Indization

variable {A : Type u} [Category.{v} A] {E : Type u'} [Category.{v'} E]
  [HasFilteredColimitsOfSize.{v, v} E] (G : A ⥤ E)

/-- The functor on ind-objects that takes the colimit of `G` along a presentation. -/
def indExtend : Ind A ⥤ E :=
  Functor.pi' (fun _ : Fin 1 => 𝟭 (Ind A)) ⋙
    (piYoneda (Fin 1) A).pointwiseLeftKanExtension (Pi.eval (fun _ : Fin 1 => A) 0 ⋙ G)

/-- The extension preserves filtered colimits. -/
instance indExtend_preservesFilteredColimits :
    PreservesFilteredColimitsOfSize.{v, v} (indExtend G) where
  preserves_filtered_colimits J _ _ := ⟨fun {K} => ⟨fun {c} hc => by
    obtain ⟨h⟩ := preservesColimit_of_isPointwiseLeftKanExtension
      ((piYoneda (Fin 1) A).pointwiseLeftKanExtensionIsPointwiseLeftKanExtension
        (Pi.eval (fun _ : Fin 1 => A) 0 ⋙ G))
      (K ⋙ Functor.pi' fun _ : Fin 1 => 𝟭 (Ind A))
      (c := (Functor.pi' fun _ : Fin 1 => 𝟭 (Ind A)).mapCocone c) fun _ => hc
    exact ⟨h⟩⟩⟩

/-- On objects of `A` the extension is the functor. -/
def indExtendYonedaIso : Ind.yoneda ⋙ indExtend G ≅ G :=
  have : IsIso ((piYoneda (Fin 1) A).pointwiseLeftKanExtensionUnit
      (Pi.eval (fun _ : Fin 1 => A) 0 ⋙ G)) :=
    ((piYoneda (Fin 1) A).pointwiseLeftKanExtensionIsPointwiseLeftKanExtension _).isIso_hom
  Functor.isoWhiskerLeft (Functor.pi' fun _ : Fin 1 => 𝟭 A)
    (asIso ((piYoneda (Fin 1) A).pointwiseLeftKanExtensionUnit
      (Pi.eval (fun _ : Fin 1 => A) 0 ⋙ G))).symm

/-- The extension takes an ind-object to the colimit along its presentation. -/
def indExtendObjIso (X : Ind A) :
    (indExtend G).obj X ≅ colimit (X.presentation.F ⋙ G) :=
  (indExtend G).mapIso (Ind.colimitPresentationCompYoneda X).symm ≪≫
    preservesColimitIso (indExtend G) (X.presentation.F ⋙ Ind.yoneda) ≪≫
      HasColimit.isoOfNatIso (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft X.presentation.F (indExtendYonedaIso G))

/-- The extension of an additive functor is additive. -/
instance indExtend_additive [Preadditive A] [Preadditive E] [G.Additive] :
    (indExtend G).Additive where
  map_add {X Y f g} := by
    have := Indization.yoneda_additive (A := A)
    have : PreservesColimit (X.presentation.F ⋙ Ind.yoneda) (indExtend G) := inferInstance
    have hc := isColimitOfPreserves (indExtend G)
      (colimit.isColimit (X.presentation.F ⋙ Ind.yoneda))
    rw [← cancel_epi ((indExtend G).map (Ind.colimitPresentationCompYoneda X).hom)]
    refine hc.hom_ext fun q => ?_
    obtain ⟨b, u, v, ι, hu, hv⟩ := exists_common_factor
      (colimit.ι (X.presentation.F ⋙ Ind.yoneda) q ≫ (Ind.colimitPresentationCompYoneda X).hom ≫ f)
      (colimit.ι (X.presentation.F ⋙ Ind.yoneda) q ≫ (Ind.colimitPresentationCompYoneda X).hom ≫ g)
    have huv : Ind.yoneda.map (u + v) ≫ ι =
        colimit.ι (X.presentation.F ⋙ Ind.yoneda) q ≫
          (Ind.colimitPresentationCompYoneda X).hom ≫ (f + g) := by
      simp only [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add, hu, hv]
    have hval : ∀ w : X.presentation.F.obj q ⟶ b, (indExtend G).map (Ind.yoneda.map w) =
        (indExtendYonedaIso G).hom.app _ ≫ G.map w ≫ (indExtendYonedaIso G).inv.app _ := fun w =>
      (NatIso.naturality_2 (indExtendYonedaIso G) w).symm
    simp only [Functor.mapCocone_ι_app, colimit.cocone_ι, Preadditive.comp_add,
      ← Functor.map_comp]
    rw [← Preadditive.comp_add, ← Preadditive.comp_add, ← huv, ← hu, ← hv]
    simp only [Functor.map_comp, hval, G.map_add, Preadditive.add_comp, Preadditive.comp_add]

end FoamCat.Indization

namespace FoamCat.KirbyColour

variable {k : Type} [Field k]

/-- Bigraded spaces have filtered colimits. -/
instance gradedObject_hasFilteredColimits :
    HasFilteredColimitsOfSize.{0, 0} (GradedObject (ℤ × ℤ) (ModuleCat.{0} k)) :=
  ⟨fun _ _ _ => ⟨fun F => pi.hasColimit_of_hasColimit_comp_eval (F := F)⟩⟩

/-- Filtered colimits of bigraded spaces are computed in each bidegree. -/
instance eval_preservesFilteredColimits (p : ℤ × ℤ) :
    PreservesFilteredColimitsOfSize.{0, 0} (GradedObject.eval (C := ModuleCat.{0} k) p) :=
  ⟨fun _ _ _ => ⟨fun {F} => preservesColimit_of_preserves_colimit_cocone
    (pi.coconeOfCoconeEvalIsColimit fun q =>
      colimit.isColimit (F ⋙ Pi.eval (fun _ => ModuleCat.{0} k) q))
    ((colimit.isColimit (F ⋙ Pi.eval (fun _ => ModuleCat.{0} k) p)).ofIsoColimit
      (Cocone.ext (Iso.refl _) fun _ => Category.comp_id _))⟩⟩

end FoamCat.KirbyColour

end
