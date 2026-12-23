/-
The pointed Morita category of a category without multiplications.
-/
import Canon.Lemmas.HigherCat.MoritaRows

/-!
# Pointed objects as a pointed Morita category

With no multiplication the pointed Morita category of a symmetric monoidal higher category `S` is
the category of the pointed objects of `S`, completed.

## Main results

* `HigherCat.IsPointedMoritaGamma.exists_pointedObjects`
-/

universe u

open CategoryTheory Opposite SSet
open scoped Simplicial

namespace HigherCat

open InfinityCat

variable {m : ℕ} {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)}

/-- **With no multiplication the Morita category of pointed objects is that of pointed objects.**
There are rows that present `S` and the rows of their pointed objects, which present a category
`S'`, such that the pointed Morita category is the completion of the fold Segal spaces of `S'`. -/
theorem IsPointedMoritaGamma.exists_pointedObjects
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1 + m)} (h : IsPointedMoritaGamma S 0 B) :
    ∃ (𝒱 𝒱' : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u})
      (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (π' : 𝒱' ⟶ (Functor.const _).obj NFin.{u})
      (U : 𝒱' ⟶ 𝒱) (S' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1 + m))
      (i : S' ⋙ underlyingSegal (0 + 1 + m) ⟶ B), IsRowPresentation π S ∧
        (∀ l, IsPointedObjects (π.app l) (π'.app l) (U.app l)) ∧ IsRowPresentation π' S' ∧
          ∀ k, IsCompletion (i.app k) := by
  obtain ⟨𝒱, 𝒱', π, π', U, hπ, hU, -, S', i, hS', hi⟩ := h
  exact ⟨𝒱, 𝒱', π, π', U, S', i, hπ, hU, isRowPresentation_of_isAlgRows (fun l => (hU l).1) hS', hi⟩

end HigherCat
