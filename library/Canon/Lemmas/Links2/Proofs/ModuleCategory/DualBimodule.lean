/-
The dual of a finite bimodule category.
-/
import Canon.Lemmas.TensorCat.Dual.DualOp
import Canon.Published2.ModuleCategory.DualBimodule

/-!
# The dual of a finite bimodule category

The proofs take the opposite category of a finite bimodule category as a finite bimodule category on
the other side.  Its actions and its middle associator are those of the official dual.

## Main results

* `Published2.Links.DualBimodule.leftAction_dualOp`
* `Published2.Links.DualBimodule.rightAction_dualOp`
* `Published2.Links.DualBimodule.bimodule_dualOp`
-/

open CategoryTheory MonoidalCategory TensorCat

universe v u

namespace Published2.Links.DualBimodule

attribute [local instance] FinTensorCat.rigidCategory

variable {k : Type v} [Field k] {A B : FinTensorCat.{v, v, u} k} (M : FinBimodCat k A B)

/-- **The left action.**  The left action on the dual of the proofs is the official one. -/
theorem leftAction_dualOp :
    M.dualOp.leftAction = Published2.DualBimodule.leftAction B.carrier M.carrier :=
  rfl

/-- **The right action.**  The right action on the dual of the proofs is the official one. -/
theorem rightAction_dualOp :
    M.dualOp.rightAction = Published2.DualBimodule.rightAction A.carrier M.carrier :=
  rfl

/-- **The dual bimodule category.**  The dual of the proofs is the opposite category with the
official structure of a bimodule category. -/
theorem bimodule_dualOp :
    M.dualOp.bimodule =
      Published2.DualBimodule.bimoduleCategory A.carrier B.carrier M.carrier :=
  rfl

end Published2.Links.DualBimodule
