import Canon.Hopf.QuantumTrace
import Canon.Other.Proofs.Lemmas.HopfAlgebra.ModuleTrace

/-!
# The balanced character of a module over a ribbon Hopf algebra

`Canon.FinDimModule.balancedCharacter` is the official quantum character `Hopf.quantumCharacter` of
the representation on the module, taken at the balanced element, which is pivotal.

## Main results

* `Published3.Links.BalancedCharacter.eq_quantumCharacter`
-/

open scoped TensorProduct

namespace Published3.Links.BalancedCharacter

open Canon

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}

/-- **The balanced character** of a finite-dimensional module over a ribbon Hopf algebra is the
official quantum character at the balanced element. -/
theorem eq_quantumCharacter (hv : IsRibbonElement R v) (X : FinDimModule k H) :
    FinDimModule.balancedCharacter hv X = Hopf.quantumCharacter X.action (balancedElement hv) :=
  rfl

end Published3.Links.BalancedCharacter
