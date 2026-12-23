import Canon.Lemmas.HigherCat.EdgeClass

/-!
# Objects and their degenerate images

An object of an n-uple simplicial space is recovered from its degenerate image at the level `0` in
front.

## Main results

* `HigherBord.objZero_injective`
-/

open CategoryTheory Opposite Simplicial HigherCat

noncomputable section

namespace HigherBord

/-- An object is determined by its degenerate image at the level `0` in front. -/
theorem objZero_injective (X : NUpleSimplicialSpace.{0} (0 + 1)) :
    Function.Injective X.objZero := by
  let ι : zeroIndex 1 ⟶ (consFunctor 0).obj (⦋0⦌, zeroIndex 0) :=
    fun j => SimplexCategory.const (zeroIndex 1 j) ((consFunctor 0).obj (⦋0⦌, zeroIndex 0) j) 0
  refine Function.LeftInverse.injective (g := (X.map ι.op).app (op ⦋0⦌)) fun x => ?_
  have hι : ι ≫ toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)) = 𝟙 (zeroIndex 1) :=
    hom_zeroIndex_ext _ _
  change ((X.map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op ≫
    X.map ι.op).app (op ⦋0⦌)) x = x
  rw [← X.map_comp, ← op_comp, hι, op_id, X.map_id]
  rfl

end HigherBord
