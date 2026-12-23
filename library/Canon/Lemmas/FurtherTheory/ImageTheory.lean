/-
Values of images of framed theories.
-/
import Canon.Bordism.Higher.PointEvaluation
import Canon.HigherFusion.GappedBoundary.NonBoundingValue

/-!
# The value at the point of the image of a theory

## Main results

* `HigherFusion.evalPoint_imageTheory`: the value of the image is the image of the value.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord

noncomputable section

namespace HigherFusion

/-- The value at the point of the image of a theory is the image of the value. -/
theorem evalPoint_imageTheory {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (ι : D ⟶ C)
    (T : (symmMonoidalFun (PBordFrGamma 3 3) D).Obj) :
    (PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) (imageTheory ι T) =
      objMap (ι.app (1 : ℕ)) ((PBordFrGamma.evalPoint 3 D).app (op ⦋0⦌) T) := by
  have h : (coherentNat.postcomp _ (Functor.uncurry.map ι) :
        (symmMonoidalFun (PBordFrGamma 3 3) D).core ⟶
          (symmMonoidalFun (PBordFrGamma 3 3) C).core) ≫
      symmMonoidalFun.evalAt C (op (zeroIndex 3)) (PBordFrGamma.point 3) =
        symmMonoidalFun.evalAt D (op (zeroIndex 3)) (PBordFrGamma.point 3) ≫
          (ι.app (1 : ℕ)).app (op (zeroIndex 3)) :=
    coherentNat.postcomp_evalAt _ _ _
  exact ((congrArg (fun φ => φ.app (op ⦋0⦌) (imageTheory ι T))
    (symmMonoidalFun.evalObj_eq C (PBordFrGamma.point 3))).trans
      (congrArg (fun φ => φ.app (op ⦋0⦌) T) h)).trans
    (congrArg (objMap (ι.app (1 : ℕ)))
      (congrArg (fun φ => φ.app (op ⦋0⦌) T)
        (symmMonoidalFun.evalObj_eq D (PBordFrGamma.point 3))).symm)

end HigherFusion

end
