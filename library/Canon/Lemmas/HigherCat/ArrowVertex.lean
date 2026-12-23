import Canon.HigherCat.HomSpace

/-!
# The vertices underlying arrows and composition witnesses

An arrow from `x` to `y` in an (n+1)-uple simplicial space `X` is a vertex of a homotopy fibre of
the level `(1, 0, …, 0)` of `X`, and a composition witness is a vertex of a homotopy fibre of
the level `(2, 0, …, 0)`. This file names the vertices of these levels that they lie over and
records how they are related: the three arrows of a composition witness lie over the three
faces of its vertex, and the identity arrow lies over a degenerate vertex.

## Main definitions

* `HigherCat.NUpleSimplicialSpace.arrowVertex a`: the vertex of the level `(1, 0, …, 0)` under
  an arrow.
* `HigherCat.NUpleSimplicialSpace.witnessVertex t`: the vertex of the level `(2, 0, …, 0)`
  under a composition witness.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

namespace NUpleSimplicialSpace

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- The projection of the level `(0, …, 0)` of the space of arrows from `x` to `y` to the level
`(1, 0, …, 0)` of `X`, forgetting the paths. -/
noncomputable def arrowProj (x y : X.Obj) :
    (X.homSpace x y).obj (op (zeroIndex n)) ⟶ (X.curry _⦋1⦌).obj (op (zeroIndex n)) :=
  hoPullback.fst _ _

/-- The projection of the level `(0, …, 0)` of the space of composition witnesses to the level
`(2, 0, …, 0)` of `X`, forgetting the paths. -/
noncomputable def witnessProj (x y z : X.Obj) :
    (X.compSpace x y z).obj (op (zeroIndex n)) ⟶ (X.curry _⦋2⦌).obj (op (zeroIndex n)) :=
  hoPullback.fst _ _

/-- The first arrow of a composition witness lies over the face opposite to the last vertex. -/
theorem compFirst_arrowProj (x y z : X.Obj) :
    (X.compFirst x y z).app (op (zeroIndex n)) ≫ arrowProj x y =
      witnessProj x y z ≫ (X.curry.δ 2).app (op (zeroIndex n)) := by
  dsimp only [compFirst, hoPullbackFunctor.map, arrowProj, witnessProj]
  exact hoPullback.map_fst _ _ _ _ _

/-- The second arrow of a composition witness lies over the face opposite to the first
vertex. -/
theorem compSecond_arrowProj (x y z : X.Obj) :
    (X.compSecond x y z).app (op (zeroIndex n)) ≫ arrowProj y z =
      witnessProj x y z ≫ (X.curry.δ 0).app (op (zeroIndex n)) := by
  dsimp only [compSecond, hoPullbackFunctor.map, arrowProj, witnessProj]
  exact hoPullback.map_fst _ _ _ _ _

/-- The composite arrow of a composition witness lies over the face opposite to the middle
vertex. -/
theorem compComposite_arrowProj (x y z : X.Obj) :
    (X.compComposite x y z).app (op (zeroIndex n)) ≫ arrowProj x z =
      witnessProj x y z ≫ (X.curry.δ 1).app (op (zeroIndex n)) := by
  dsimp only [compComposite, hoPullbackFunctor.map, arrowProj, witnessProj]
  exact hoPullback.map_fst _ _ _ _ _

/-- The vertex of the level `(1, 0, …, 0)` underlying an arrow from `x` to `y`. -/
noncomputable def arrowVertex {x y : X.Obj} (a : (X.homSpace x y).Obj) :
    ((X.curry _⦋1⦌).obj (op (zeroIndex n))) _⦋0⦌ :=
  (arrowProj x y).app (op ⦋0⦌) a

/-- The vertex of the level `(2, 0, …, 0)` underlying a composition witness. -/
noncomputable def witnessVertex {x y z : X.Obj} (t : (X.compSpace x y z).Obj) :
    ((X.curry _⦋2⦌).obj (op (zeroIndex n))) _⦋0⦌ :=
  (witnessProj x y z).app (op ⦋0⦌) t

/-- The vertex under the first arrow of a composition witness is the face, opposite to the last
vertex, of the vertex under the witness. -/
theorem arrowVertex_compFirst {x y z : X.Obj} (t : (X.compSpace x y z).Obj) :
    arrowVertex (objMap (X.compFirst x y z) t) =
      ((X.curry.δ 2).app (op (zeroIndex n))).app (op ⦋0⦌) (witnessVertex t) :=
  congrArg (fun ψ => ψ.app (op ⦋0⦌) t) (compFirst_arrowProj x y z)

/-- The vertex under the second arrow of a composition witness is the face, opposite to the
first vertex, of the vertex under the witness. -/
theorem arrowVertex_compSecond {x y z : X.Obj} (t : (X.compSpace x y z).Obj) :
    arrowVertex (objMap (X.compSecond x y z) t) =
      ((X.curry.δ 0).app (op (zeroIndex n))).app (op ⦋0⦌) (witnessVertex t) :=
  congrArg (fun ψ => ψ.app (op ⦋0⦌) t) (compSecond_arrowProj x y z)

/-- The vertex under the composite arrow of a composition witness is the face, opposite to the
middle vertex, of the vertex under the witness. -/
theorem arrowVertex_compComposite {x y z : X.Obj} (t : (X.compSpace x y z).Obj) :
    arrowVertex (objMap (X.compComposite x y z) t) =
      ((X.curry.δ 1).app (op (zeroIndex n))).app (op ⦋0⦌) (witnessVertex t) :=
  congrArg (fun ψ => ψ.app (op ⦋0⦌) t) (compComposite_arrowProj x y z)

/-- The vertex under the identity arrow of `x` is the degenerate vertex on the image of `x` in
the level `(0, 0, …, 0)`. -/
theorem arrowVertex_idHom (x : X.Obj) :
    arrowVertex (X.idHom x) =
      ((X.curry.σ 0).app (op (zeroIndex n))).app (op ⦋0⦌)
        (((X.objPoint x).app (op (zeroIndex n))).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0]))) := by
  dsimp only [idHom, arrowVertex, arrowProj]
  refine (SSet.yonedaEquiv_comp (hoPullback.lift _) (hoPullback.fst _ _)).symm.trans ?_
  rw [hoPullback.lift_fst]
  rfl

end NUpleSimplicialSpace

end HigherCat
