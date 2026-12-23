import Canon.Lemmas.HigherCat.KanReplacementFunctor
import Canon.Lemmas.HigherCat.NerveEquivalence
import Mathlib.CategoryTheory.Category.ULift

/-!
# Weakly equivalent simplicial sets

Two simplicial sets are weakly equivalent if both map to one Kan complex by weak equivalences.

## Main results

* `AreEquivalent.trans`: this is an equivalence relation.
* `AreEquivalent.exists_map`: a simplicial set that is weakly equivalent to a Kan complex maps to it
  by a weak equivalence.
* `areEquivalent_nerve`: the nerves of equivalent categories are weakly equivalent, also if the
  morphisms of one of them are in a smaller universe.
-/

universe u v w

open CategoryTheory Simplicial HigherCat

namespace FurtherProofs.MultifusionClassification

variable {X Y Z : SSet.{u}}

/-- Two simplicial sets are weakly equivalent if both map to one Kan complex by weak
equivalences. -/
def AreEquivalent (X Y : SSet.{u}) : Prop :=
  ∃ (Z : SSet.{u}) (_ : SSet.KanComplex Z) (f : X ⟶ Z) (g : Y ⟶ Z),
    IsWeakEquivalence f ∧ IsWeakEquivalence g

/-- A simplicial set that is weakly equivalent to a Kan complex maps to it. -/
theorem AreEquivalent.exists_map (h : AreEquivalent X Y) [SSet.KanComplex Y] :
    ∃ f : X ⟶ Y, IsWeakEquivalence f := by
  obtain ⟨Z, _, f, g, hf, hg⟩ := h
  obtain ⟨g', h₁, h₂⟩ := hg.exists_homotopyInverse
  exact ⟨f ≫ g', hf.comp (isWeakEquivalence_of_homotopyInverse g' g h₂ h₁)⟩

/-- The ends of a weak equivalence are weakly equivalent. -/
theorem AreEquivalent.of_map {f : X ⟶ Y} (hf : IsWeakEquivalence f) : AreEquivalent X Y := by
  obtain ⟨R, η, hR, hη⟩ := exists_functor_isWeakEquivalence_kanComplex.{u}
  exact ⟨R.obj Y, hR Y, f ≫ η.app Y, η.app Y, hf.comp (hη Y), hη Y⟩

theorem AreEquivalent.symm (h : AreEquivalent X Y) : AreEquivalent Y X := by
  obtain ⟨Z, hZ, f, g, hf, hg⟩ := h
  exact ⟨Z, hZ, g, f, hg, hf⟩

theorem AreEquivalent.trans (h : AreEquivalent X Y) (h' : AreEquivalent Y Z) :
    AreEquivalent X Z := by
  obtain ⟨V, _, f, g, hf, hg⟩ := h
  obtain ⟨W, hW, f', g', hf', hg'⟩ := h'
  obtain ⟨c, hc⟩ := (hg W).2 (HomotopyClass.mk f')
  obtain ⟨c, rfl⟩ := HomotopyClass.mk_surjective c
  refine ⟨W, hW, f ≫ c, g', hf.comp (hg.of_comp_left (hf'.of_homotopyClass_eq hc.symm)), hg'⟩

/-- The nerves of equivalent categories are weakly equivalent. The morphisms of one of them may be
in a smaller universe. -/
theorem areEquivalent_nerve {C D : Type (max v w)} [Category.{v} C] [Category.{max v w} D]
    (F : C ⥤ D) [F.IsEquivalence] : AreEquivalent (nerve C : SSet.{max v w}) (nerve D) := by
  let e : (nerve C : SSet.{max v w}) ≅ nerve (ULiftHom.{max v w} C) :=
    { hom := { app := fun n => ↾fun x => x ⋙ ULiftHom.up }
      inv := { app := fun n => ↾fun x => x ⋙ ULiftHom.down } }
  have : IsIso e.hom := e.isIso_hom
  have : (ULiftHom.down (C := C)).IsEquivalence := ULiftHom.equiv.symm.isEquivalence_functor
  exact (AreEquivalent.of_map (isWeakEquivalence_of_isIso e.hom)).trans
    (AreEquivalent.of_map (isWeakEquivalence_nerveMap_of_isEquivalence (ULiftHom.down ⋙ F)))

end FurtherProofs.MultifusionClassification
