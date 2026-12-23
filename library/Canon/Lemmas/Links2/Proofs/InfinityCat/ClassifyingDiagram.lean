import Canon.Bridge.Proofs.HigherCat.Morita.PredicateSpace
import Canon.InfinityCat.ClassifyingDiagram
import Canon.Other.Proofs.HigherCategory.Quasicategory.HigherMonoidal

/-!
# The classifying diagram of a quasicategory

The proofs use the classifying diagram `Canon.classifyingDiagram`, a space for every index, in which
an edge counts as invertible when one edge is inverse to it on both sides.  For the official
`InfinityCat.classifyingDiagram` the inverses on the two sides may be different edges.  So the
former is levelwise a simplicial subset of the latter, for every simplicial set, and for a
quasicategory the two are the same.

## Main results

* `comparison`, `comparison_app_ι`, `comparison_naturality`: the natural inclusion.
* `isIso_comparison`: it is an isomorphism for every quasicategory.
-/

open CategoryTheory MonoidalClosed Simplicial Opposite

universe u

namespace Published2.Links.ClassifyingDiagram

/-- A simplex with edges invertible in the sense of the proofs has edges invertible in the official
sense, in every simplicial set. -/
theorem core_le_core (X : SSet.{u}) : SSet.core X ≤ InfinityCat.core X :=
  fun _ _ hs e => let ⟨I⟩ := hs e; ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- The inclusion of the classifying diagram of the proofs in the official one, whose degree is the
single index of a simplicial space in one direction. -/
noncomputable def comparison (C : SSet.{u}) :
    Canon.classifyingDiagram C ⟶
      (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ InfinityCat.classifyingDiagram C where
  app _ := SSet.Subcomplex.homOfLE (core_le_core _)
  naturality _ _ _ := rfl

/-- The inclusion keeps the simplices: both spaces consist of maps from a simplex to `C`. -/
theorem comparison_app_ι (C : SSet.{u}) (v : (Fin 1 → SimplexCategory)ᵒᵖ) :
    (comparison C).app v ≫
        (InfinityCat.core ((ihom (SSet.stdSimplex.obj (v.unop 0))).obj C)).ι =
      (SSet.core ((ihom (SSet.stdSimplex.obj (v.unop 0))).obj C)).ι :=
  rfl

/-- The inclusion is natural in the simplicial set. -/
theorem comparison_naturality {C D : SSet.{u}} (φ : C ⟶ D) :
    Canon.classifyingDiagramFunctor.map φ ≫ comparison D =
      comparison C ≫ Functor.whiskerLeft _ (InfinityCat.classifyingDiagramMap φ) :=
  rfl

/-- **Classifying diagrams.**  The classifying diagram of the proofs is the official one, for every
quasicategory. -/
theorem isIso_comparison (C : SSet.{u}) [SSet.Quasicategory C] : IsIso (comparison C) := by
  have h : ∀ v, IsIso ((comparison C).app v) := fun v =>
    ⟨SSet.Subcomplex.homOfLE (InfinityCat.core_eq_core _).le, rfl, rfl⟩
  exact NatIso.isIso_of_isIso_app _

end Published2.Links.ClassifyingDiagram
