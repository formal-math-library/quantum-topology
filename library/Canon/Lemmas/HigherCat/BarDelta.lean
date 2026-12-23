import Canon.InfinityCat.DeltaMonoidal
import Canon.Lemmas.HigherCat.BarCells

/-!
# The k-fold bar construction on the opposite of `Δᵏ`

The k-fold bar construction of an additive commutative monoid `A`, regarded as a functor on
the opposite of the category `Δᵏ` with lifted objects, satisfies Segal's condition on the
nose: the maps induced by the cells of a multi-index `I` identify its value at `I` with the
families, indexed by the cells of `I`, of elements of its value at the corolla.  So the nerve
of its category of elements is an infinity-category with `k` compatible tensor products: the
set `A`, with the addition as each of the tensor products.

## Main definitions and results

* `HigherCat.barDelta k A`: the bar construction as a functor on the opposite of `Δᵏ`.
* `HigherCat.barDelta_bijective_cells`: Segal's condition for it.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open InfinityCat

variable (k : ℕ) (A : Type u) [AddCommMonoid A]

/-- The functor from `Δᵏ` to the `k`-fold product of the simplex category that forgets the
lifting of the objects. -/
def shapeFunctor : DeltaN.{u} k ⥤ (Fin k → SimplexCategory) where
  obj X := X.shape
  map f := f

/-- The `k`-fold bar construction of an additive commutative monoid `A`, as a functor on the
opposite of `Δᵏ`: it sends `I` to the labellings of the cells of `I` by elements of `A`. -/
def barDelta : (DeltaN.{u} k)ᵒᵖ ⥤ Type u := (shapeFunctor k).op ⋙ barSet k A

/-- Segal's condition for the bar construction: the maps induced by the cells of `I` identify
the labellings of the cells of `I` with the families, indexed by the cells, of labellings of
the single cell of the corolla. -/
theorem barDelta_bijective_cells (I : Fin k → SimplexCategory) :
    Function.Bijective fun (x : (barDelta k A).obj (op (DeltaN.of I))) (c : DeltaN.Cell I) =>
      (barDelta k A).map (DeltaN.cellHom I c).op x :=
  (Function.Bijective.of_comp_iff'
    (Equiv.piCongrRight fun _ : DeltaN.Cell I => barSet.cubeEquiv A).bijective _).1
      (barSet.cellsEquiv A I).bijective

end HigherCat
