import Canon.Lemmas.HigherCat.ArrowVertex
import Canon.Lemmas.HigherCat.HomotopyFiberProduct

/-!
# The arrow over a vertex with given end points

An arrow from `x` to `y` in an (n+1)-uple simplicial space `X` is a vertex of the level
`(1, 0, …, 0)` of `X` with paths from its end points to the images of `x` and `y`. A vertex
whose end points are these images has constant paths to them, and so is an arrow from `x` to
`y`; the identity arrow is the case of the degenerate vertex. This file builds that arrow and
records that it lies over the vertex.

## Main definitions

* `HigherCat.NUpleSimplicialSpace.arrowOfVertex a h`: the arrow from `x` to `y` over a vertex
  `a` of the level `(1, 0, …, 0)` whose end points are the images of `x` and `y`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

namespace NUpleSimplicialSpace

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- The arrow from `x` to `y` over a vertex `a` of the level `(1, 0, …, 0)` of `X` whose end
points are the images of `x` and `y` in the level `(0, 0, …, 0)`: the vertex with constant
paths. -/
noncomputable def arrowOfVertex {x y : X.Obj}
    (a : ((X.curry _⦋1⦌).obj (op (zeroIndex n))) _⦋0⦌)
    (h : SSet.yonedaEquiv.symm a ≫
        (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex n)) =
      𝟙 Δ[0] ≫ (lift (X.objPoint x) (X.objPoint y)).app (op (zeroIndex n))) :
    (X.homSpace x y).Obj :=
  SSet.yonedaEquiv (hoPullback.lift (a := SSet.yonedaEquiv.symm a) (b := 𝟙 Δ[0]) h)

/-- The arrow over a vertex lies over that vertex. -/
theorem arrowVertex_arrowOfVertex {x y : X.Obj}
    (a : ((X.curry _⦋1⦌).obj (op (zeroIndex n))) _⦋0⦌)
    (h : SSet.yonedaEquiv.symm a ≫
        (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex n)) =
      𝟙 Δ[0] ≫ (lift (X.objPoint x) (X.objPoint y)).app (op (zeroIndex n))) :
    arrowVertex (arrowOfVertex (x := x) (y := y) a h) = a := by
  dsimp only [arrowOfVertex, arrowVertex, arrowProj]
  refine (SSet.yonedaEquiv_comp (hoPullback.lift _) (hoPullback.fst _ _)).symm.trans ?_
  rw [hoPullback.lift_fst]
  exact SSet.yonedaEquiv.apply_symm_apply a

end NUpleSimplicialSpace

end HigherCat
