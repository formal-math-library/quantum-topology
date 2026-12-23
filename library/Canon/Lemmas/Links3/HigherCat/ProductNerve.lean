/-
Cubes of arrows in n categories.
-/
import Canon.HigherCat.NUple
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# The product of the nerves of n categories

Categories `C 0, …, C (n - 1)` give an n-uple category whose cubes are the families of one arrow in
each of the categories.  As an n-uple simplicial space it is discrete, and its points at an index
`(k_1, …, k_n)` are the families of chains of `k_i` composable arrows.

## Main definitions

* `Published3.productNerve C`: this n-uple simplicial space.
-/

universe v u

open CategoryTheory

namespace Published3

variable {n : ℕ}

/-- The n-uple simplicial space of families of chains of arrows in the categories `C i`, one chain
in each category. -/
def productNerve (C : Fin n → Type u) [∀ i, Category.{v} (C i)] :
    HigherCat.NUpleSimplicialSpace.{max u v} n where
  obj K := (SimplicialObject.const _).obj (∀ i, (nerve (C i)).obj (.op (K.unop i)))
  map f := (SimplicialObject.const _).map (↾fun w i => (nerve (C i)).map (f.unop i).op (w i))

end Published3
