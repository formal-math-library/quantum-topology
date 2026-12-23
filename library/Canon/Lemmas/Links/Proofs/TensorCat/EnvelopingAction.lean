/-
The actions of the enveloping category of a finite tensor category are flips of its identity
bimodule category.
-/
import Canon.Lemmas.TensorCat.Dual.Evaluation
import Canon.Published3.ModuleCategory.Flip

/-!
# The enveloping actions are flips of the identity bimodule category

The evaluation and the coevaluation of the duality between a finite tensor category `C` and its
monoidal opposite rest on two actions on `C`: the left action of `C × Cᵐᵒᵖ` and the right action of
`Cᵐᵒᵖ × C`. They are the identity bimodule category of `C` with one action moved to the other side
(`Published3.flipToLeft`, `Published3.flipToRight`): the actions on objects and on morphisms, the
associators and the unitors are the same.

* `Published.Links.EnvelopingAction.envelopingLeftAction_eq`: the left action.
* `Published.Links.EnvelopingAction.envelopingRightAction_eq`: the right action.
-/

universe w

namespace Published.Links.EnvelopingAction

open CategoryTheory MonoidalCategory

section Ext

variable {C : Type*} {D : Type*} [Category* C] [Category* D] [MonoidalCategory C]

/-- Two left actions are equal when their data are. -/
theorem leftAction_ext {a b : MonoidalLeftAction C D}
    (h : a.toMonoidalLeftActionStruct = b.toMonoidalLeftActionStruct) : a = b := by
  cases a
  cases b
  cases h
  rfl

/-- Two right actions are equal when their data are. -/
theorem rightAction_ext {a b : MonoidalRightAction C D}
    (h : a.toMonoidalRightActionStruct = b.toMonoidalRightActionStruct) : a = b := by
  cases a
  cases b
  cases h
  rfl

end Ext

variable {k : Type w} [Field k] (C : TensorCat.FinTensorCat.{w, w, w + 1} k)

/-- The left action `TensorCat.FinTensorCat.envelopingLeftAction` of `C × Cᵐᵒᵖ` on a finite tensor
category `C` is the identity bimodule category of `C` with the right action moved to the left: the
two are equal, with their actions on morphisms, associators and unitors. -/
theorem envelopingLeftAction_eq :
    TensorCat.FinTensorCat.envelopingLeftAction C =
      Published3.flipToLeft C.carrier C.carrier C.carrier := by
  refine leftAction_ext ?_
  unfold TensorCat.FinTensorCat.envelopingLeftAction TensorCat.twoSidedLeftAction
    Published3.flipToLeft
  dsimp only
  congr 1
  funext x y d d' f g
  simp [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom]

/-- The right action `TensorCat.FinTensorCat.envelopingRightAction` of `Cᵐᵒᵖ × C` on a finite tensor
category `C` is the identity bimodule category of `C` with the left action moved to the right. -/
theorem envelopingRightAction_eq :
    TensorCat.FinTensorCat.envelopingRightAction C =
      Published3.flipToRight C.carrier C.carrier C.carrier := by
  refine rightAction_ext ?_
  unfold TensorCat.FinTensorCat.envelopingRightAction TensorCat.twoSidedRightAction
    Published3.flipToRight
  dsimp only
  congr 1
  funext d d' x y g f
  simp [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom]

end Published.Links.EnvelopingAction
