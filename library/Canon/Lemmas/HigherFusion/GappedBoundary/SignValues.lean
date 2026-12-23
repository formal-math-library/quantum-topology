/-
What lies over the values of the theory of signs.
-/
import Canon.HigherFusion.GappedBoundary.LoopValues
import Canon.Lemmas.HigherCat.IdentityCompletion
import Canon.Lemmas.HigherFusion.GappedBoundary.SignTheory

/-!
# What lies over the values of the theory of signs

Along the constant map to the sign `1` every object lies over the value of the theory of signs at
the point, and every 1-morphism over its value at the bounding circle. None lies over its value at
the non-bounding circle.

## Main results

* `HigherFusion.PointModels.liesOver_signConst`
* `HigherFusion.PointModels.arrowLiesOver_signConst_boundingCircle`,
  `HigherFusion.PointModels.not_arrowLiesOver_signConst_nonBoundingCircle`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord

noncomputable section

namespace HigherFusion.PointModels

/-- The 1-morphisms in an object have the sign `1`. -/
theorem arrowSigns_obj (p : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op (zeroIndex 3))) _⦋0⦌) :
    arrowSigns p = 1 := by
  refine funext fun ⟨f, α⟩ => ?_
  let q := StableStrTuple.gamma f.hom.toFun p
  have hs : arrowSigns p (f, α) = q.sign 0 :=
    q.sign_reindex ⟨Subsingleton.elim (α := Fin 1) _ _, Subsingleton.elim (α := Fin 1) _ _⟩
  refine hs.trans ?_
  by_cases h : q.EmptyEnds 0
  · exact q.sign_of_eq_empty (Set.eq_empty_of_forall_notMem fun w hw =>
      ((h w hw).1.trans (h w hw).2).not_gt ((q.1.1 0).lt 0 w.1.1.2.2))
  · exact q.sign_eq_one h

/-- The value of the theory of signs at the point is constant at `1`. -/
theorem evalPoint_signTheory :
    (PBordFrGamma.evalPoint 3 signGamma).app (op ⦋0⦌) signTheory =
      (1 : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ) × (⦋1⦌ ⟶ ⦋0⦌) → ℤˣ) := by
  refine Eq.trans ?_ (arrowSigns_obj (PBordFrGamma.point 3))
  unfold PBordFrGamma.evalPoint
  rw [symmMonoidalFun.evalObj_eq]
  exact (symmMonoidalFun.evalAt_ofNatTrans _ _ (PBordFrGamma.point 3)).trans rfl

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- Every object lies over the value of the theory of signs at the point. -/
theorem liesOver_signConst (x : (D.obj (1 : ℕ)).Obj) :
    LiesOver (signConst D) x
      ((PBordFrGamma.evalPoint 3 signGamma).app (op ⦋0⦌) signTheory) := by
  unfold LiesOver
  rw [evalPoint_signTheory]
  exact isEquivalentObj_self _ _

variable {a b : (D.obj (1 : ℕ)).Obj} (w : ((D.obj (1 : ℕ)).homSpace a b).Obj)

/-- Every 1-morphism lies over the value of the theory of signs at the bounding circle. -/
theorem arrowLiesOver_signConst_boundingCircle :
    ArrowLiesOver (signConst D) w
      ((symmMonoidalFun.evalAt signGamma (op _) boundingCircle).app (op ⦋0⦌) signTheory) := by
  unfold ArrowLiesOver
  rw [evalAt_signTheory, arrowSigns_boundingCircle]
  exact isEquivalentObj_self _ _

/-- No 1-morphism lies over the value of the theory of signs at the non-bounding circle. -/
theorem not_arrowLiesOver_signConst_nonBoundingCircle :
    ¬ ArrowLiesOver (signConst D) w
      ((symmMonoidalFun.evalAt signGamma (op _) nonBoundingCircle).app (op ⦋0⦌) signTheory) := by
  intro hw
  unfold ArrowLiesOver at hw
  rw [evalAt_signTheory] at hw
  exact arrowSigns_nonBoundingCircle_ne (eq_of_isEquivalentObj_arrows_signGamma hw).symm

end HigherFusion.PointModels

end
