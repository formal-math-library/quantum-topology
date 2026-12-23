import Canon.HigherCat.DeloopingObjects
import Canon.Other.Proofs.HigherCategory.SegalSpace.ClosedCell

/-!
# The level of the top morphisms

The `n`-cells of an `n`-uple simplicial space `X` are its level at the multi-simplex
`([1], …, [1])`.  When `X` is the `n`-fold delooping of a category, they are the objects of that
category.

## Main results

* `Published3.Links.TopCells.obj_ones`
-/

universe u

open CategoryTheory Opposite

namespace Published3.Links.TopCells

/-- The level of an `n`-uple simplicial space at the multi-simplex of the `n`-cells is the space of
objects of the category of which it is the `n`-fold delooping. -/
theorem obj_ones {n : ℕ} (X : HigherCat.NUpleSimplicialSpace.{u} n) :
    X.obj (op (Canon.MultiSimplex.ones n)) = HigherCat.deloopingObjects n X :=
  congrArg (fun m => X.obj (op m)) (funext fun i => (if_pos i.isLt).symm)

end Published3.Links.TopCells
