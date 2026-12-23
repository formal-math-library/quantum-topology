/-
The action of a bialgebra on the tensor product of two modules.
-/
import Canon.Hopf.Representation
import Canon.Other.Proofs.HopfAlgebra.ModuleCategory.Monoidal

/-!
# The action of a bialgebra on a tensor product

`Hopf.tensorRep ρ σ` is the action of a bialgebra on the tensor product of two representations
through the coproduct, over any commutative semiring, and `Canon.FinDimModule.tensorAction X Y` the
action on the tensor product of two finite-dimensional modules over a field.  The second is the
first at the actions of `X` and `Y`.

## Main results

* `TensorAction.tensorAction_eq`: the two actions are equal.
-/

namespace Published3.Links.TensorAction

variable {k H : Type*} [Field k] [Ring H] [Bialgebra k H]

/-- The action on the tensor product of two finite-dimensional modules is the tensor product of
their representations. -/
theorem tensorAction_eq (X Y : Canon.FinDimModule k H) :
    Canon.FinDimModule.tensorAction X Y = Hopf.tensorRep X.action Y.action :=
  rfl

end Published3.Links.TensorAction
