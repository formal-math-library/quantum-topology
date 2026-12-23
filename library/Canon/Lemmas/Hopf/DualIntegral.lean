/-
Integrals in and on the dual of a finite free bialgebra, and the dual of an involutory Hopf
algebra.
-/
import Canon.Hopf.DualHopfAlgebra
import Canon.Lemmas.Hopf.Integral

/-!
# Integrals of the dual Hopf algebra

Let `H` be a bialgebra over `R` which is finite and free as a module, with dual `Hopf.Dual R H`.

* A linear form on `H` is a left (right) integral in the dual exactly when it is a left (right)
  integral on `H`.
* The evaluation at an element `Λ` of `H` is a left (right) integral on the dual exactly when `Λ`
  is a left (right) integral in `H`.
* The product of `H` is the convolution of evaluation forms on the dual.
* The dual is unimodular exactly when left and right integrals on `H` agree, and the dual of
  the dual is unimodular exactly when `H` is.
* The dual of an involutory Hopf algebra is involutory.
-/

open TensorProduct Coalgebra WithConv

namespace Hopf.Dual

variable (R H : Type*) [CommSemiring R]

section Module

variable [AddCommMonoid H] [Module R H]

/-- Evaluation at the element `a` of `H`, as a linear form on the dual `H*`. -/
def eval (a : H) : Dual R H →ₗ[R] R :=
  LinearMap.applyₗ a ∘ₗ (WithConv.linearEquiv R (H →ₗ[R] R)).toLinearMap

variable {R H} in
/-- Evaluation at `a` sends the form `f` to `f a`. -/
@[simp]
theorem eval_apply (a : H) (f : Dual R H) : eval R H a f = f a := rfl

/-- Contracting the second leg of `t` with the evaluation at `y`, and evaluating at `x`, is
pairing `t` with `x ⊗ y`. -/
theorem rid_lTensor_eval_apply (t : Dual R H ⊗[R] Dual R H) (x y : H) :
    TensorProduct.rid R (Dual R H) ((eval R H y).lTensor (Dual R H) t) x =
      dualDistrib R H t (x ⊗ₜ y) := by
  induction t with
  | zero => simp
  | tmul a b => simp [mul_comm]
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, add_apply, hs, ht]

/-- Contracting the first leg of `t` with the evaluation at `x`, and evaluating at `y`, is
pairing `t` with `x ⊗ y`. -/
theorem lid_rTensor_eval_apply (t : Dual R H ⊗[R] Dual R H) (x y : H) :
    TensorProduct.lid R (Dual R H) ((eval R H x).rTensor (Dual R H) t) y =
      dualDistrib R H t (x ⊗ₜ y) := by
  induction t with
  | zero => simp
  | tmul a b => simp
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, add_apply, hs, ht]

/-- Contracting both legs of `t` with evaluations is pairing `t` with `x ⊗ y`. -/
theorem mul'_map_eval (t : Dual R H ⊗[R] Dual R H) (x y : H) :
    LinearMap.mul' R R (TensorProduct.map (eval R H x) (eval R H y) t) =
      dualDistrib R H t (x ⊗ₜ y) := by
  induction t with
  | zero => simp
  | tmul a b => simp
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]

/-- Every linear form on the dual of a finite free module is the evaluation at an element. -/
theorem exists_eq_eval [Module.Free R H] [Module.Finite R H] (ν : Dual R H →ₗ[R] R) :
    ∃ a : H, ν = eval R H a := by
  refine ⟨(Module.evalEquiv R H).symm
    (ν ∘ₗ (WithConv.linearEquiv R (H →ₗ[R] R)).symm.toLinearMap), ?_⟩
  apply LinearMap.ext
  intro f
  change ν f = f.ofConv ((Module.evalEquiv R H).symm _)
  rw [Module.apply_evalEquiv_symm_apply]
  rfl

/-- On a finite free module, the evaluation forms at two elements agree only if the elements
agree. -/
theorem eval_injective [Module.Free R H] [Module.Finite R H] :
    Function.Injective (eval R H) := by
  intro a b h
  apply Module.eval_apply_injective R
  ext f
  exact LinearMap.congr_fun h (toConv f)

end Module

section Bialgebra

variable [Semiring H] [Bialgebra R H] [Module.Free R H] [Module.Finite R H]

/-- The product of `H` is the convolution of evaluation forms on the dual. -/
theorem toConv_eval_mul (a a' : H) :
    toConv (eval R H a) * toConv (eval R H a') = toConv (eval R H (a * a')) := by
  ext f
  change LinearMap.mul' R R (TensorProduct.map (eval R H a) (eval R H a')
    (Coalgebra.comul (R := R) f)) = f (a * a')
  rw [mul'_map_eval]
  exact dualDistrib_comul_tmul R H f a a'

/-- The evaluation at the unit of `H` is the unit of the convolution algebra of linear forms on
the dual. -/
theorem toConv_eval_one : toConv (eval R H (1 : H)) = 1 := by
  ext f
  rfl

variable {R H}

/-- A linear form on `H` is a left integral in the dual exactly when it is a left integral on
`H`. -/
theorem isLeftIntegral_toConv_iff (φ : H →ₗ[R] R) :
    IsLeftIntegral R (A := Dual R H) (toConv φ) ↔ IsLeftIntegralOn R φ := by
  rw [isLeftIntegralOn_iff_convMul]
  exact ⟨fun h ψ => h (toConv ψ), fun h ψ => h ψ.ofConv⟩

/-- A linear form on `H` is a right integral in the dual exactly when it is a right integral on
`H`. -/
theorem isRightIntegral_toConv_iff (φ : H →ₗ[R] R) :
    IsRightIntegral R (A := Dual R H) (toConv φ) ↔ IsRightIntegralOn R φ := by
  rw [isRightIntegralOn_iff_convMul]
  exact ⟨fun h ψ => h (toConv ψ), fun h ψ => h ψ.ofConv⟩

/-- The evaluation at `Λ` is a left integral on the dual exactly when `Λ` is a left integral in
`H`. -/
theorem isLeftIntegralOn_eval_iff (Λ : H) :
    IsLeftIntegralOn R (eval R H Λ) ↔ IsLeftIntegral R Λ := by
  have key : ∀ (f : Dual R H) (x : H),
      TensorProduct.rid R (Dual R H) ((eval R H Λ).lTensor (Dual R H)
        (Coalgebra.comul (R := R) f)) x = f (x * Λ) := fun f x => by
    rw [rid_lTensor_eval_apply]
    exact dualDistrib_comul_tmul R H f x Λ
  constructor
  · intro h x
    apply Module.eval_apply_injective R
    ext f
    have h1 : f (x * Λ) = f Λ * Coalgebra.counit (R := R) x :=
      (key (toConv f) x).symm.trans (congrArg (fun g : Dual R H => g x) (h (toConv f)))
    simp [h1, mul_comm]
  · intro h f
    refine ext fun x => ?_
    rw [key, h x]
    simp [mul_comm]

/-- The evaluation at `Λ` is a right integral on the dual exactly when `Λ` is a right integral
in `H`. -/
theorem isRightIntegralOn_eval_iff (Λ : H) :
    IsRightIntegralOn R (eval R H Λ) ↔ IsRightIntegral R Λ := by
  have key : ∀ (f : Dual R H) (x : H),
      TensorProduct.lid R (Dual R H) ((eval R H Λ).rTensor (Dual R H)
        (Coalgebra.comul (R := R) f)) x = f (Λ * x) := fun f x => by
    rw [lid_rTensor_eval_apply]
    exact dualDistrib_comul_tmul R H f Λ x
  constructor
  · intro h x
    apply Module.eval_apply_injective R
    ext f
    have h1 : f (Λ * x) = f Λ * Coalgebra.counit (R := R) x :=
      (key (toConv f) x).symm.trans (congrArg (fun g : Dual R H => g x) (h (toConv f)))
    simp [h1, mul_comm]
  · intro h f
    refine ext fun x => ?_
    rw [key, h x]
    simp [mul_comm]

/-- The dual is unimodular exactly when the left integrals on `H` are the right integrals on
`H`. -/
theorem isUnimodular_iff :
    IsUnimodular R (Dual R H) ↔
      ∀ φ : H →ₗ[R] R, IsLeftIntegralOn R φ ↔ IsRightIntegralOn R φ := by
  constructor
  · intro h φ
    rw [← isLeftIntegral_toConv_iff, ← isRightIntegral_toConv_iff]
    exact h (toConv φ)
  · intro h Λ
    have h1 := h Λ.ofConv
    rw [← isLeftIntegral_toConv_iff, ← isRightIntegral_toConv_iff] at h1
    exact h1

/-- The dual of the dual is unimodular exactly when `H` is. -/
theorem isUnimodular_dual_iff : IsUnimodular R (Dual R (Dual R H)) ↔ IsUnimodular R H := by
  rw [isUnimodular_iff]
  constructor
  · intro h Λ
    rw [← isLeftIntegralOn_eval_iff, ← isRightIntegralOn_eval_iff]
    exact h (eval R H Λ)
  · intro h ν
    obtain ⟨Λ, rfl⟩ := exists_eq_eval R H ν
    rw [isLeftIntegralOn_eval_iff, isRightIntegralOn_eval_iff]
    exact h Λ

end Bialgebra

section HopfAlgebra

variable {R H}
variable [Semiring H] [HopfAlgebra R H] [Module.Free R H] [Module.Finite R H]

/-- The dual of an involutory Hopf algebra is involutory. -/
theorem isInvolutory (h : IsInvolutory R H) : IsInvolutory R (Dual R H) := fun f =>
  ext fun x => by
    change f (HopfAlgebra.antipode R (HopfAlgebra.antipode R x)) = f x
    rw [h x]

end HopfAlgebra

end Hopf.Dual
