import Mathlib.RingTheory.Coalgebra.Basic

/-!
# The co-opposite coalgebra

* `Published3.Frobenius.coopposite c`: a coalgebra with the two factors of its comultiplication
  interchanged.
-/

open scoped TensorProduct

namespace Published3.Frobenius

variable {k A : Type*} [CommSemiring k] [AddCommMonoid A] [Module k A]

/-- The reversal `x ⊗ (y ⊗ z) ↦ z ⊗ (y ⊗ x)` of a triple tensor product. -/
def reverse (k A : Type*) [CommSemiring k] [AddCommMonoid A] [Module k A] :
    A ⊗[k] (A ⊗[k] A) →ₗ[k] A ⊗[k] (A ⊗[k] A) :=
  (TensorProduct.assoc k A A A).toLinearMap ∘ₗ (TensorProduct.comm k A (A ⊗[k] A)).toLinearMap ∘ₗ
    (TensorProduct.comm k A A).toLinearMap.lTensor A

/-- The reversal of `(id ⊗ f) t` is `(f' ⊗ id) t'`, where `t'` and `f'` have their factors
interchanged. -/
theorem assoc_rTensor_comm (f : A →ₗ[k] A ⊗[k] A) (t : A ⊗[k] A) :
    TensorProduct.assoc k A A A (((TensorProduct.comm k A A).toLinearMap ∘ₗ f).rTensor A
      (TensorProduct.comm k A A t)) = reverse k A (f.lTensor A t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [reverse]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The reversal of `(f ⊗ id) t` is `(id ⊗ f') t'`, where `t'` and `f'` have their factors
interchanged. -/
theorem lTensor_comm (f : A →ₗ[k] A ⊗[k] A) (t : A ⊗[k] A) :
    ((TensorProduct.comm k A A).toLinearMap ∘ₗ f).lTensor A (TensorProduct.comm k A A t) =
      reverse k A (TensorProduct.assoc k A A A (f.rTensor A t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [TensorProduct.comm_tmul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
      LinearMap.comp_apply, LinearEquiv.coe_coe]
    induction f x using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [reverse]
    | add p q hp hq => simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul, hp, hq]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The coalgebra structure with the same counit and with the comultiplication followed by the
interchange of the two factors. -/
@[instance_reducible]
def coopposite (c : Coalgebra k A) : Coalgebra k A where
  comul := (TensorProduct.comm k A A).toLinearMap ∘ₗ Coalgebra.comul
  counit := Coalgebra.counit
  coassoc := LinearMap.ext fun a => (assoc_rTensor_comm _ _).trans <|
    (congrArg (reverse k A) (Coalgebra.coassoc_apply a).symm).trans (lTensor_comm _ _).symm
  rTensor_counit_comp_comul := LinearMap.ext fun a => by
    simp [LinearMap.rTensor_comm]
  lTensor_counit_comp_comul := LinearMap.ext fun a => by
    simp [LinearMap.lTensor_comm]

end Published3.Frobenius
