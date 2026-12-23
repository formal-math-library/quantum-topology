import Canon.HigherCat.NUple
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.Chain
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Core

/-!
# The double delooping of a braided monoidal category

A grid in a braided monoidal category `E` is a chain, in the second direction, of chains in the
first.  The chains of the first direction are multiplied pointwise with the reversed braiding, so
that composing a square of four objects first along the first direction differs from the other
order by the exchange of the middle two factors.  The levels of the delooping are the groupoids
of chains of morphisms of grids, restricted strictly along the operators.

## Main definitions

* `HigherFusion.Grid E a b`: the category of grids.
* `HigherFusion.Grid.restrict θ θ'`: restriction along a pair of operators.
* `HigherFusion.gridDiagram E`: the groupoids at the multi-indices.
* `HigherFusion.gridDelooping E`: the triple simplicial space of their nerves.
-/

universe v u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

variable (E : Type u) [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]

/-- Chains of the first direction, multiplied with the reversed braiding. -/
abbrev rowMonoidal (a : SimplexCategory) : MonoidalCategory (Chain E a) :=
  @Chain.monoidalCategory E _ _ a (reverseBraiding E)

/-- A grid: a chain in the second direction of chains in the first. -/
abbrev Grid (a b : SimplexCategory) : Type _ :=
  @Chain (Chain E a) _ (rowMonoidal E a) b

namespace Grid

variable {E} {a a' b b' : SimplexCategory}

/-- Restriction of grids along a pair of operators. -/
def restrict (θ : a' ⟶ a) (θ' : b' ⟶ b) : Grid E a b ⥤ Grid E a' b' :=
  letI := rowMonoidal E a
  letI := rowMonoidal E a'
  { obj := fun X =>
      { obj := fun h => (Chain.restrict θ).obj (X.obj (θ'.toOrderHom.monotone h))
        unit := fun i => (Chain.restrict θ).mapIso (X.unit (θ'.toOrderHom i))
        mul := fun _ _ => (Chain.restrict θ).mapIso (X.mul _ _)
        assoc := fun h h' h'' => congrArg (Chain.restrict θ).map
          (X.assoc (θ'.toOrderHom.monotone h) (θ'.toOrderHom.monotone h')
            (θ'.toOrderHom.monotone h''))
        left_unit := fun h => congrArg (Chain.restrict θ).map
          (X.left_unit (θ'.toOrderHom.monotone h))
        right_unit := fun h => congrArg (Chain.restrict θ).map
          (X.right_unit (θ'.toOrderHom.monotone h)) }
    map := fun f =>
      { app := fun h => (Chain.restrict θ).map (f.app (θ'.toOrderHom.monotone h))
        unit_app := fun i => congrArg (Chain.restrict θ).map (f.unit_app (θ'.toOrderHom i))
        mul_app := fun h h' => congrArg (Chain.restrict θ).map
          (f.mul_app (θ'.toOrderHom.monotone h) (θ'.toOrderHom.monotone h')) }
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

end Grid

/-- The groupoids of chains of morphisms of grids, indexed by the multi-indices: the first two
directions are those of the grids and the last that of the morphisms. -/
def gridDiagram : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{v, max u v} where
  obj k := Cat.of (Core (Fin ((k.unop 2).len + 1) ⥤ Grid E (k.unop 0) (k.unop 1)))
  map f := ((Functor.whiskeringLeft _ _ _).obj (f.unop 2).toOrderHom.monotone.functor ⋙
    (Functor.whiskeringRight _ _ _).obj (Grid.restrict (f.unop 0) (f.unop 1))).core.toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Every level is a groupoid. -/
instance gridDiagram.groupoid (k : (Fin 3 → SimplexCategory)ᵒᵖ) :
    Groupoid ((gridDiagram E).obj k) :=
  inferInstanceAs (Groupoid (Core _))

/-- The double delooping of a small braided monoidal category. -/
def gridDelooping (E : Type) [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] :
    NUpleSimplicialSpace.{0} 3 :=
  gridDiagram E ⋙ nerveFunctor

end HigherFusion
