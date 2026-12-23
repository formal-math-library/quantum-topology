import Canon.AlgebraicTopology.Quasicategory.CommMon
import Canon.InfinityCat.DeltaAlgebra
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.ProductCone

/-!
# Cartesian structures over `Δⁿ`

Let `q : Y ⟶ N(Δⁿ)ᵒᵖ` be a `Δⁿ`-monoidal infinity-category.  A Cartesian structure on it is a map
`ϖ` to an infinity-category `X` that restricts to an equivalence from the underlying
infinity-category and sends tensor products to products.

## Main definitions

* `InfinityCat.SendsCellsToProducts q ϖ`
* `InfinityCat.IsCartesianFamily q ϖ`
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

variable {n : ℕ} {Y X : SSet.{u}}

/-- The map `ϖ` sends every object of `Y` over `I` to the product of its values at the cells of
`I`. -/
def SendsCellsToProducts (q : Y ⟶ NDelta.{u} n) (ϖ : Y ⟶ X) : Prop :=
  ∀ {I : Fin n → SimplexCategory} {y : Y _⦋0⦌} {z : DeltaN.Cell I → Y _⦋0⦌}
    (e : ∀ c, Edge y (z c)), q.app _ y = NDelta.pt I →
      (∀ c, q.app _ (e c).edge = (NDelta.cellEdge I c).edge) →
        (∀ c, IsCoCartesianEdge q (e c).edge) →
          IsProductCone (ComplementaryLemmas.edgeFan fun c => (e c).map ϖ)

/-- The map `ϖ` is a **Cartesian structure** on the `Δⁿ`-monoidal infinity-category `q`: it is an
equivalence on the underlying infinity-category, sends objects to the products of their values at
the cells, and inverts the coCartesian edges over active morphisms. -/
structure IsCartesianFamily (q : Y ⟶ NDelta.{u} n) (ϖ : Y ⟶ X) : Prop where
  /-- The map `q` is a `Δⁿ`-monoidal infinity-category. -/
  isDeltaMonoidal : IsDeltaMonoidal n q
  /-- The values at objects are products of those at the cells. -/
  sendsCellsToProducts : SendsCellsToProducts q ϖ
  /-- Tensor products are products. -/
  isInvertibleEdge {e : Y _⦋1⦌} (he : IsCoCartesianEdge q e)
    (he' : NDelta.IsActiveEdge (q.app _ e)) : X.IsInvertibleEdge (ϖ.app _ e)
  /-- The underlying infinity-category is `X`. -/
  isEquivalence : IsEquivalence ((deltaUnderlying n q).ι ≫ ϖ)

end InfinityCat
