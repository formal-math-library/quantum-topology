import Canon.Bridge.Proofs.Hopf.Ribbon

/-!
# Drinfeld elements

`Hopf.drinfeldElement` and `Canon.drinfeldElement` both attach the element `u = ∑ S(b) a` of a Hopf
algebra to a two-tensor `R = ∑ a ⊗ b`. The first applies the antipode before it flips the two
factors, the second one after that. The two elements are equal.

## Main result

* `Published.Links.Hopf.drinfeldElement_eq`: the Drinfeld elements agree.
-/

open scoped TensorProduct

namespace Published.Links.Hopf

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- `Canon.drinfeldElement` agrees with `Hopf.drinfeldElement`: over every Hopf algebra they give
every two-tensor, and so every universal R-matrix, the same element. -/
theorem drinfeldElement_eq (R : H ⊗[k] H) :
    Canon.drinfeldElement R = _root_.Hopf.drinfeldElement k R :=
  (_root_.Hopf.drinfeldElement_eq_other R).symm

end Published.Links.Hopf
