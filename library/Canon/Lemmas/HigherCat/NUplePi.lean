import Canon.HigherCat.NUple
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Lemmas.HigherCat.WeakEquivalence
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products

/-!
# Products of n-uple simplicial spaces

Products of n-uple simplicial spaces are formed level by level. This file records two
consequences: a map into a product is a weak homotopy equivalence at a multi-index exactly when
the map into the product of the levels is one, and the levels of a product of n-uple simplicial
spaces with Kan levels are Kan complexes.

## Main statements

* `HigherCat.isWeakEquivalence_pi_lift_app_iff`: the component of a map into a product.
* `HigherCat.kanComplex_pi_obj`: the levels of a product.
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace HigherCat

variable {n : ℕ} {ι : Type}

/-- The component at a multi-index of a map into a product of n-uple simplicial spaces is a
weak homotopy equivalence exactly when the map into the product of the components is one: the
two differ by the isomorphism between the level of the product and the product of the levels. -/
theorem isWeakEquivalence_pi_lift_app_iff {X : NUpleSimplicialSpace.{u} n}
    (Y : ι → NUpleSimplicialSpace.{u} n) (g : ∀ i, X ⟶ Y i)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((Pi.lift g).app k) ↔
      IsWeakEquivalence (Pi.lift fun i => (g i).app k) := by
  have e : (Pi.lift g).app k ≫ (piObjIso Y k).hom = Pi.lift fun i => (g i).app k := by
    ext i
    simp [← NatTrans.comp_app]
  rw [← e]
  exact ⟨fun h => h.comp (isWeakEquivalence_of_isIso _),
    fun h => IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso _) h⟩

/-- The levels of a product of n-uple simplicial spaces with Kan levels are Kan complexes. -/
theorem kanComplex_pi_obj (Y : ι → NUpleSimplicialSpace.{u} n)
    (hY : ∀ i k, SSet.KanComplex ((Y i).obj k)) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((∏ᶜ Y).obj k) := by
  have := fun i => hY i k
  have := kanComplex_pi fun i => (Y i).obj k
  exact kanComplex_of_isIso (piObjIso Y k).hom

end HigherCat
