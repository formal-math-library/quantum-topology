/-
Colimits along presentations of ind-objects.
-/
import Mathlib.CategoryTheory.Limits.Indization.Category

/-!
# Colimits along presentations of ind-objects

A functor into a category with filtered colimits has the same colimit along any two presentations
of one ind-object, and along any presentation of a representable one its value at the object.
-/

universe v u u'

open CategoryTheory CategoryTheory.Limits

namespace FoamCat

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v} D]
  [HasFilteredColimitsOfSize.{v, v} D] (G : C ⥤ D)

/-- Along any two presentations of one presheaf a functor has the same colimit. -/
theorem nonempty_colimit_presentation_iso {A : Cᵒᵖ ⥤ Type v} (P Q : IndObjectPresentation A) :
    Nonempty (colimit (P.F ⋙ G) ≅ colimit (Q.F ⋙ G)) := by
  have hP : HasColimit (P.toCostructuredArrow ⋙ CostructuredArrow.proj _ _ ⋙ G) :=
    inferInstanceAs (HasColimit (P.F ⋙ G))
  have : HasColimit (CostructuredArrow.proj CategoryTheory.yoneda A ⋙ G) :=
    Functor.Final.hasColimit_of_comp P.toCostructuredArrow
  exact ⟨(Functor.Final.colimitIso P.toCostructuredArrow
    (CostructuredArrow.proj CategoryTheory.yoneda A ⋙ G)) ≪≫
      (Functor.Final.colimitIso Q.toCostructuredArrow
        (CostructuredArrow.proj CategoryTheory.yoneda A ⋙ G)).symm⟩

/-- Along the chosen presentation of an ind-object that is representable a functor has its value
at the representing object as colimit. -/
theorem nonempty_colimit_presentation_iso_obj {X : Ind C} {Y : C} (e : X ≅ Ind.yoneda.obj Y) :
    Nonempty (colimit (X.presentation.F ⋙ G) ≅ G.obj Y) := by
  let η : (CategoryTheory.yoneda.obj Y) ⟶ (Ind.inclusion C).obj X :=
    (((Ind.inclusion C).mapIso e) ≪≫ Ind.yonedaCompInclusion.app Y).inv
  let P := (IndObjectPresentation.yoneda Y).extend η
  obtain ⟨i⟩ := nonempty_colimit_presentation_iso G X.presentation P
  exact ⟨i ≪≫ colimit.isoColimitCocone (F := P.F ⋙ G) ⟨_, colimitOfDiagramTerminal
    (IsTerminal.ofUniqueHom (Y := (⟨PUnit.unit⟩ : Discrete PUnit.{v + 1}))
      (fun Z => eqToHom (Subsingleton.elim Z _)) fun _ _ => Subsingleton.elim _ _) _⟩⟩

end FoamCat
