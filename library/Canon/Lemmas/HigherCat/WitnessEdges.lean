import Canon.HigherCat.FibreCategory
import Canon.HigherCat.HomSpace

/-!
# The edges of a triangle are the sides of a witness

The simplices with three given vertices are the composition witnesses on these objects, by
definition; the faces opposite to the vertices are their two arrows and the composite.

## Main statements

* `HigherCat.NUpleSimplicialSpace.firstEdge_eq_compFirst` and its companions.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

namespace NUpleSimplicialSpace

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 2)) (x y z : X.Obj)

/-- The first edge of a triangle is the first arrow of the witness. -/
theorem firstEdge_eq_compFirst :
    X.firstEdge x y z = componentMap (W := X.compSpace x y z) (V := X.homSpace x y)
      (X.compFirst x y z) := by
  have e : SimplexCategory.mkOfLe (0 : Fin 3) 1 (by decide) = SimplexCategory.δ (2 : Fin 3) := by
    ext i; fin_cases i <;> rfl
  refine congrArg componentMap (NatTrans.ext (funext fun k => ?_))
  dsimp only [vertexFibreMap, compFirst, hoPullbackFunctor.map]
  refine hoPullback.map_congr _ _ ?_ rfl ?_
  · rw [e]; rfl
  · rfl

/-- The second edge of a triangle is the second arrow of the witness. -/
theorem secondEdge_eq_compSecond :
    X.secondEdge x y z = componentMap (W := X.compSpace x y z) (V := X.homSpace y z)
      (X.compSecond x y z) := by
  have e : SimplexCategory.mkOfLe (1 : Fin 3) 2 (by decide) = SimplexCategory.δ (0 : Fin 3) := by
    ext i; fin_cases i <;> rfl
  refine congrArg componentMap (NatTrans.ext (funext fun k => ?_))
  dsimp only [vertexFibreMap, compSecond, hoPullbackFunctor.map]
  refine hoPullback.map_congr _ _ ?_ rfl ?_
  · rw [e]; rfl
  · rfl

/-- The long edge of a triangle is the composite of the witness. -/
theorem longEdge_eq_compComposite :
    X.longEdge x y z = componentMap (W := X.compSpace x y z) (V := X.homSpace x z)
      (X.compComposite x y z) := by
  have e : SimplexCategory.mkOfLe (0 : Fin 3) 2 (by decide) = SimplexCategory.δ (1 : Fin 3) := by
    ext i; fin_cases i <;> rfl
  refine congrArg componentMap (NatTrans.ext (funext fun k => ?_))
  dsimp only [vertexFibreMap, compComposite, hoPullbackFunctor.map]
  refine hoPullback.map_congr _ _ ?_ rfl ?_
  · rw [e]; rfl
  · rfl

end NUpleSimplicialSpace

end HigherCat
