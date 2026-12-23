import Canon.Lemmas.Hopf.Triangular.InvariantForm
import Canon.Published.Hopf.ClassFunctions

/-!
# Class functions on a triangular Hopf algebra

The class functions on a Hopf algebra `A` form the algebra `Published.Hopf.classFunctions`, with the
product that comes from the comultiplication of `A`. For a triangular structure on `A` the ring
`Hopf.Triangular.invariantForms` consists of the same linear forms, with the product that comes from
the braided comultiplication. On these forms the two products agree.

## Main results

* `Published.Links.ClassFunctions.invariantFormsEquiv`: the two rings are isomorphic.
* `Published.Links.ClassFunctions.invariantFormsEquiv_apply`: the isomorphism keeps the values of a
  form.
-/

open TensorProduct Hopf.Triangular

namespace Published.Links.ClassFunctions

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A}

/-- **`Hopf.Triangular.invariantForms` agrees with `Published.Hopf.classFunctions`.** For every
triangular structure on a Hopf algebra the identity of the linear forms is an isomorphism between
the two rings. -/
noncomputable def invariantFormsEquiv (hR : _root_.Hopf.IsTriangular k R) :
    invariantForms hR ≃+* Hopf.classFunctions k A where
  toFun f := ⟨(_root_.Hopf.Dual.linearEquiv k A).symm (ev hR f.1), f.2⟩
  invFun f := ⟨(ev hR).symm (_root_.Hopf.Dual.linearEquiv k A f.1), f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' f g := by
    have h (φ ψ : A →ₗ[k] k) (z : A ⊗[k] A) : LinearMap.mul' k k (TensorProduct.map φ ψ z) =
        φ (TensorProduct.rid k A (ψ.lTensor A z)) := by
      induction z with
      | zero => simp
      | tmul a b => simp [mul_comm]
      | add a b ha hb => simp only [map_add, ha, hb]
    refine Subtype.ext ((_root_.Hopf.Dual.linearEquiv k A).injective (LinearMap.ext fun x => ?_))
    refine (ev_mul hR f.1 g.1 x).trans ?_
    rw [h, hR.toIsUniversalRMatrix.rid_lTensor_dualBraidedComul g.2, ← h]
    rfl

/-- The isomorphism keeps the values of a form. -/
theorem invariantFormsEquiv_apply (hR : _root_.Hopf.IsTriangular k R) (f : invariantForms hR)
    (x : A) : (invariantFormsEquiv hR f).1 x = ev hR f.1 x :=
  rfl

end Published.Links.ClassFunctions
