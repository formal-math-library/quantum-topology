import Canon.HigherCat.MoritaCell

/-!
# Cells of the higher Morita category up to free paths

A chain of maps of composite algebras gives cells of a higher Morita category.  Here a cell is taken
up to a path in its level along which its ends may move.  So this names the objects of algebras up
to equivalence, but it doesn't tell a bimodule from its products with invertible bimodules.

## Main definition

* `HigherCat.MoritaPresentation.IsFreePathCellOf P c z`: the point `z` of a level of `X` is joined
  by a path to a cell given by the chain `c`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

namespace HigherCat

open InfinityCat

variable {n : ℕ} {C : SSet.{u}}

/-- Let `P` present `X` as a higher Morita category of `p`, let `K = (I, [j])`, and let `c` be
a map from the product of the nerve of the opposite of `Δⁿ_{/I}` with the `j`-simplex to `C`:
a chain of `j` maps.  A point `z` of the level `K` of `X` *is a cell given by* `c` *up to a free
path* if it is joined by a path in that level to the image, under the completion map of `P`, of a
point of the underlying fold Segal space lying over `c`.  Such a `z` exists only if every term of
the chain is a composite algebra of shape `I`.

The ends of the cell may move along the path, and paths between objects are Morita equivalences.  So
for `I = ([0], …, [0])` this gives the object of an algebra up to equivalence, but for
`I = ([1], [0], …, [0])` a bimodule gives the same cells as its products with invertible bimodules
on either side. -/
def MoritaPresentation.IsFreePathCellOf {p : C ⟶ NDelta.{u} n}
    {X : NUpleSimplicialSpace.{u} (n + 1)} (P : MoritaPresentation p X)
    {K : Fin (n + 1) → SimplexCategory}
    (c : NDelta.over.{u} ((initFunctor n).obj K) ⊗ stdSimplex.{u}.obj (K (Fin.last n)) ⟶ C)
    (z : (X.obj (op K)) _⦋0⦌) : Prop :=
  ∃ y : (((underlyingSegal (n + 1)).obj P.uple).obj (op K)) _⦋0⦌,
    SSet.π₀.mk ((P.toCategory.app (op K)).app _ y) = SSet.π₀.mk z ∧
      (((underlyingSegalCounit (n + 1)).app P.uple ≫ P.toMaps).app (op K)).app _ y = algCell K c

end HigherCat
