import Canon.Lemmas.Links3.Proofs.Khovanov.Cube
import Canon.Other.Proofs.Lemmas.LinkHomology.Saddle.Square
import Canon.Published3.Khovanov.SaddleMap

/-!
# Saddles and their maps

The proofs and the official definitions describe a smoothing by the relation of lying on one circle.
Their saddles are the same, and so are the maps of a saddle and the action of a marked point for the
Frobenius algebra `R[X]/(X² - hX - t)`.  The proofs label the circles by functions of the points
with the values `1` and `x`, the official definitions by functions of the circles with the values
`false` and `true`.

## Main results

* `Published3.Links.SaddleMap.isSaddle_iff`: the saddles agree.
* `Published3.Links.SaddleMap.saddleMatrix_submatrix`: their maps agree.
* `Published3.Links.SaddleMap.mulX_submatrix`: the actions of a marked point agree.
-/

namespace Published3.Links.SaddleMap

open Canon.LinkHomology KhovanovB KhovanovCube

variable {P : Type*} {r s : Setoid P} {p q : P}

/-- The merges agree. -/
theorem isMerge_iff : IsMerge r s p q ↔ Smoothing.IsMerge r s p q := by
  have key : ∀ u v, joinPair r p q u v ↔ r u v ∨ (r u p ∧ r v q) ∨ (r u q ∧ r v p) := fun u v => by
    rw [joinPair_apply]
    have h₁ : r u p → r v p → r u v := fun h h' => r.trans h (r.symm h')
    have h₂ : r u q → r v q → r u v := fun h h' => r.trans h (r.symm h')
    tauto
  refine ⟨fun ⟨h, h'⟩ => ⟨h, fun u v => ?_⟩, fun ⟨h, h'⟩ => ⟨h, Setoid.ext fun u v => ?_⟩⟩
  · rw [h', key]
  · rw [h', key]

/-- **The saddles agree.** -/
theorem isSaddle_iff : IsSaddle r s p q ↔ Smoothing.IsSaddle r s p q :=
  or_congr isMerge_iff isMerge_iff

/-- The labellings of the circles of a smoothing. -/
def labellingEquiv (r : Setoid P) : (Quotient r → Bool) ≃ Labelling r where
  toFun x := ⟨fun u => labelEquiv (x (Quotient.mk r u)), fun _ _ h =>
    congrArg (fun c => labelEquiv (x c)) (Quotient.sound h)⟩
  invFun l := Quotient.lift (fun u => labelEquiv.symm (l.1 u)) fun u v h =>
    congrArg labelEquiv.symm (l.2 u v h)
  left_inv x := funext fun c => by
    induction c using Quotient.inductionOn with | _ u => exact labelEquiv.symm_apply_apply _
  right_inv l := Subtype.ext (funext fun u => labelEquiv.apply_symm_apply _)

variable {R : Type*} [CommRing R] (h t : R)

open scoped Classical in
/-- **The maps of a saddle agree.** -/
theorem saddleMatrix_submatrix (H : Smoothing.IsSaddle r s p q) :
    (saddleMatrix h t r s p q).submatrix (labellingEquiv r) (labellingEquiv s) =
      Smoothing.saddleMatrix h t H := by
  ext x y
  refine if_congr (forall_congr' fun u => imp_congr_right fun _ => imp_congr_right fun _ =>
    labelEquiv.injective.eq_iff.trans eq_comm) (if_congr Iff.rfl ?_ ?_) rfl
  exacts [frobeniusComul_labelEquiv h t _ _ _, frobeniusMul_labelEquiv h t _ _ _]

open scoped Classical in
/-- **The actions of a marked point agree.** -/
theorem mulX_submatrix (r : Setoid P) (e : P) :
    (mulX h t r e).submatrix (labellingEquiv r) (labellingEquiv r) =
      Smoothing.markedPointMatrix h t r e := by
  ext x y
  exact if_congr (forall_congr' fun u => imp_congr_right fun _ =>
    labelEquiv.injective.eq_iff.trans eq_comm) (frobeniusMul_labelEquiv h t true _ _) rfl

end Published3.Links.SaddleMap
