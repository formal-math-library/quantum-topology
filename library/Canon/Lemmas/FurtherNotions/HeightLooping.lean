import Canon.Lemmas.FurtherTheory.BordismLooping.LoopingMorphism

/-!
# Bordisms at height `0` and forgotten intervals

For bordisms cut along one direction there are two descriptions of the map that holds them at height
`0` in new directions; they agree. Forgetting the new intervals again gives the bordisms back, up to
a homotopy in every level.

## Main results

* `FurtherNotions.heightLooping_eq_heightMap`
* `FurtherNotions.mk_heightLooping_comp_forgetIntervals`
-/

open CategoryTheory Opposite Simplicial
open HigherCat HigherCat.NUpleSimplicialSpace HigherBord FurtherTheory

namespace FurtherNotions

/-- The map that holds bordisms cut along one direction at height `0` is the general one. -/
theorem heightLooping_eq_heightMap (k : ℕ) :
    heightLooping k = FurtherTheory.heightMap (1 + k) 1 k := by
  refine congrArg (· ≫ cellLooping (1 + k) 1 k) (NatTrans.ext (funext fun m => NatTrans.ext
    (funext fun K => SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun p => Subtype.ext
      (Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => ?_))))))
  · change heightIntervals K.unop (PBordGamma.intervals p 0) i =
      newIntervals k K.unop (PBordGamma.intervals p) i
    by_cases hi : (i : ℕ) < k
    · exact (heightIntervals_of_lt _ _ i hi).trans (newIntervals_of_lt _ _ i hi).symm
    · obtain ⟨j, rfl⟩ := exists_eq_addNat hi
      obtain rfl := Subsingleton.elim j 0
      exact (heightIntervals_lastDir _ _).trans (newIntervals_addNat _ _ _).symm
  · exact congrArg (· '' _) (atHeightZero_eq_heightInf k L.unop.len).symm

/-- Bordisms held at height `0` in new directions, without their intervals there, are the bordisms,
up to a homotopy in every level. -/
theorem mk_heightLooping_comp_forgetIntervals (k m : ℕ) (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    HomotopyClass.mk (((heightLooping k).app m).app K ≫
      ((forgetIntervals (1 + k) 1 k).app m).app K) = HomotopyClass.mk (𝟙 _) := by
  rw [heightLooping_eq_heightMap]
  exact (congrArg (fun f => HomotopyClass.mk ((f.app (m : SegalGamma)).app K))
    (heightMap_comp_forgetIntervals (1 + k) 1 k)).trans
      ((congrArg HomotopyClass.mk (shiftsGamma_app 0 m K k)).trans (mk_shiftPower 0 K k))

end FurtherNotions
