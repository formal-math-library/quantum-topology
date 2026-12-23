import Canon.Lemmas.InfinityCat.FinalOfHomotopyBijective
import Canon.Lemmas.InfinityCat.HoAdjunctionRecognition

/-!
# Equivalences from equivalences of homotopy categories

A functor of quasicategories whose source has colimits of boundaries of simplices, which
preserves them and induces an equivalence of homotopy categories is an equivalence: it has a
right adjoint, and the unit and counit are invertible as they are so in the homotopy categories.
For exact functors of stable infinity-categories this reduces equivalence to the triangulated
homotopy categories.

## Main results

* `InfinityCat.isEquivalence_of_homotopyCategory`
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- A functor preserving colimits of boundaries, of a source that has them, is an equivalence
when it is one on homotopy categories. -/
theorem isEquivalence_of_homotopyCategory {C D : SSet.QCat.{u}} [Quasicategory C.obj]
    [Quasicategory D.obj] (F : C ⟶ D)
    (hC : ∀ n : ℕ, HasColimitsOfShape (∂Δ[n + 1] : SSet.{u}) C.obj)
    (hF : ∀ n : ℕ, PreservesColimitsOfShape (∂Δ[n + 1] : SSet.{u}) F.hom)
    (hFe : (Truncated.mapHomotopyCategory ((truncation 2).map F.hom)).IsEquivalence) :
    IsEquivalence F.hom := by
  obtain ⟨G, ⟨adj⟩⟩ := exists_adjunction_of_isLeftAdjoint F hC hF
  have : (HoCat.functor F).IsEquivalence := hFe
  exact adj.isEquivalence_of_isEquivalence_functor

end InfinityCat
