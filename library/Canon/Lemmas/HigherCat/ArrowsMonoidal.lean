import Canon.Lemmas.HigherCat.Contractible
import Canon.TensorCat.TC.Presentation

/-!
# Arrows of a symmetric monoidal Segal space

The spaces of arrows of the values of a symmetric monoidal (n+1)-fold Segal space form a
symmetric monoidal n-fold Segal space.

## Main statements

* `HigherCat.IsSymmetricMonoidal.comp_arrowsFunctor`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- The spaces of arrows of the values of a symmetric monoidal (n+1)-fold Segal space form a
symmetric monoidal n-fold Segal space: their Segal maps are levels of those of the given one. -/
theorem IsSymmetricMonoidal.comp_arrowsFunctor {n : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (hA : IsSymmetricMonoidal A) :
    IsSymmetricMonoidal (A ⋙ TensorCat.TCPresentation.arrowsFunctor n) :=
  ⟨fun m => (hA.1 m).curry_obj ⦋1⦌, fun m _ => hA.2 m _⟩

end HigherCat
