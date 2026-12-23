import Canon.AlgebraicTopology.Quasicategory.CommMon
import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.InfinityCat.DeltaMonoidal

/-!
# Monoid diagrams in an ∞-category

A diagram in an ∞-category on the opposite of the n-fold product of the simplex category is a
monoid in each of its `n` directions when its value at `(a_1, …, a_n)` is the product of
`a_1 ⋯ a_n` copies of its value at `(1, …, 1)`, with one projection for each cell.

## Main definition

* `InfinityCat.IsMonoidDiagram M`.
-/

universe u

open CategoryTheory Limits SSet Simplicial

namespace InfinityCat

/-- The diagram `M` in an ∞-category `D` is a **monoid in each of its `n` directions**: for every
`I = (i_1, …, i_n)` the images of the edges of the cells of `I` are the projections of a product
of copies of the value at `(1, …, 1)`. -/
def IsMonoidDiagram {n : ℕ} {D : SSet.{u}} (M : NDelta.{u} n ⟶ D) : Prop :=
  ∀ I : Fin n → SimplexCategory, IsProductCone (Fan.mk (hoObj (M.app _ (NDelta.pt I)))
    fun c : DeltaN.Cell I =>
      Truncated.HomotopyCategory.homMk ((NDelta.cellEdge I c).map M).toTruncated)

end InfinityCat
