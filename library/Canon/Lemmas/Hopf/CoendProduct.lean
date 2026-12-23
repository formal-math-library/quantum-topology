/-
The product of the coend against its counit, evaluated through the braided comultiplication.
-/
import Canon.Hopf.CoendProduct
import Canon.Lemmas.Hopf.DualBraidedIntegral

/-!
# Two-sided integrals of the coend

`Hopf.forall_coendMul_eq_iff` rewrites the equations `f σ = f(1) σ = σ f` of a two-sided
integral of the coend as `(σ ⊗ id) ∇x = σ x • 1 = (id ⊗ σ) ∇x`.
-/

namespace Hopf

open TensorProduct

variable {k : Type*} {A : Type*} [Field k] [Ring A] [HopfAlgebra k A]

/-- The product `f * σ` evaluates `f` on the contraction of the braided coproduct with `σ` on the
left factor. -/
theorem coendMul_apply_eq_apply_lid (R : A ⊗[k] A) (f σ : Module.Dual k A) (x : A) :
    coendMul R f σ x = f (TensorProduct.lid k A (σ.rTensor A (dualBraidedComul R x))) := by
  simp only [coendMul, LinearMap.comp_apply]
  induction dualBraidedComul R x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add y z hy hz => simp only [map_add, hy, hz]

/-- The product `σ * f` evaluates `f` on the contraction of the braided coproduct with `σ` on the
right factor. -/
theorem coendMul_apply_eq_apply_rid (R : A ⊗[k] A) (σ f : Module.Dual k A) (x : A) :
    coendMul R σ f x = f (TensorProduct.rid k A (σ.lTensor A (dualBraidedComul R x))) := by
  simp only [coendMul, LinearMap.comp_apply]
  induction dualBraidedComul R x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [mul_comm]
  | add y z hy hz => simp only [map_add, hy, hz]

/-- The form `σ` satisfies `f σ = f(1) σ = σ f` for all `f` in the coend exactly when
`(σ ⊗ id) ∇x = σ x • 1 = (id ⊗ σ) ∇x` for all `x`. -/
theorem forall_coendMul_eq_iff (R : A ⊗[k] A) (σ : Module.Dual k A) :
    (∀ f, coendMul R f σ = f 1 • σ ∧ coendMul R σ f = f 1 • σ) ↔
      ∀ x : A, TensorProduct.lid k A (σ.rTensor A (dualBraidedComul R x)) = σ x • (1 : A) ∧
        TensorProduct.rid k A (σ.lTensor A (dualBraidedComul R x)) = σ x • (1 : A) := by
  constructor
  · intro h x
    constructor <;> rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k] <;> intro f
    · rw [map_sub, sub_eq_zero, ← coendMul_apply_eq_apply_lid, (h f).1, map_smul,
        LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
    · rw [map_sub, sub_eq_zero, ← coendMul_apply_eq_apply_rid, (h f).2, map_smul,
        LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  · intro h f
    constructor <;> ext x
    · rw [coendMul_apply_eq_apply_lid, (h x).1, map_smul, LinearMap.smul_apply, smul_eq_mul,
        smul_eq_mul, mul_comm]
    · rw [coendMul_apply_eq_apply_rid, (h x).2, map_smul, LinearMap.smul_apply, smul_eq_mul,
        smul_eq_mul, mul_comm]

end Hopf
