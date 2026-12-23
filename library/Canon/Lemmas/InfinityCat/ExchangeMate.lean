import Canon.Lemmas.InfinityCat.ExtensionSquareChoices
import Canon.Lemmas.InfinityCat.LeftExchange

/-!
# Exchange maps are mates

The exchange map of a square of left adjoints is the mate of the square in the homotopy 2-category
of infinity-categories: the unit of the second adjunction, followed by the square and by the counit
of the first.

## Main results

* `InfinityCat.isExchangeMap_iff_twoCell_eq_mateEquiv`: the comparison.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory

namespace InfinityCat

open TwoCells

attribute [local instance] TwoCells.homCategoryQCat

/-- **Exchange maps are mates**: a natural transformation `d` is an exchange map of the square `α`
exactly when its class is the mate of the class of `α` in the homotopy 2-category, the composite of
the unit of the second adjunction, the square and the counit of the first. -/
theorem isExchangeMap_iff_twoCell_eq_mateEquiv {C D C' D' : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    {F' : C' ⟶ D'} {G' : D' ⟶ C'} {adj : InfinityCat.Adjunction F G}
    {adj' : InfinityCat.Adjunction F' G'} {a : C ⟶ C'} {b : D ⟶ D'} {α : C.obj ⊗ Δ[1] ⟶ D'.obj}
    {d : D.obj ⊗ Δ[1] ⟶ C'.obj} (α₀ : ι₀ ≫ α = (a ≫ F').hom) (α₁ : ι₁ ≫ α = (F ≫ b).hom)
    (d₀ : ι₀ ≫ d = (G ≫ a).hom) (d₁ : ι₁ ≫ d = (b ≫ G').hom) :
    IsExchangeMap adj adj' a b α d ↔ twoCell d d₀ d₁ =
      Bicategory.mateEquiv adj.twoCellAdjunction adj'.twoCellAdjunction (twoCell α α₀ α₁) := by
  refine ⟨fun h => twoCell_eq_mateEquiv h α₀ α₁ d₀ d₁, fun h => ?_⟩
  obtain ⟨d', d₀', d₁', hd', e⟩ := adj.exists_isExchangeMap adj' a b α α₀ α₁
  exact Adjunction.isExchangeMap_of_twoCell_eq hd' d₀ d₁ (e.trans h.symm)

end InfinityCat
