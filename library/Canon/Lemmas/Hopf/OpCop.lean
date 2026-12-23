/-
The opposite co-opposite of a Hopf algebra: the same module with the product and the coproduct
both reversed, and the same unit, counit and antipode.
-/
import Canon.Lemmas.Hopf.DoubleHopf

/-!
# The opposite co-opposite Hopf algebra

Let `A` be a Hopf algebra over a commutative semiring `R`. The module `A` with the product
`a ⋆ b = b * a`, the coproduct `a ↦ ∑ a₂ ⊗ a₁` for `Δ a = ∑ a₁ ⊗ a₂`, and the unit, the counit
and the antipode of `A` is again a Hopf algebra.

## Main definitions

* `Hopf.OpCop R A`: a copy of the type `A` that carries this structure.
* `Hopf.OpCop.of R A`: the identity of `A`, as a linear equivalence from `A` onto
  `Hopf.OpCop R A`.

## Main results

* `Hopf.OpCop.mul_def`, `Hopf.OpCop.comul_def`, `Hopf.OpCop.counit_def`,
  `Hopf.OpCop.antipode_def`: the structure maps of `Hopf.OpCop R A` in terms of those of `A`.

## Implementation notes

`Hopf.OpCop R A` is a plain definition and unfolds to `A`: an element of `A` is an element of
`Hopf.OpCop R A`. The lemmas named `_def` state this for the structure maps, and hold by
unfolding; in them, the right-hand side is an expression in the Hopf algebra `A`.
-/

open Coalgebra HopfAlgebra TensorProduct

noncomputable section

namespace Hopf

/-- The opposite co-opposite of `A`: a copy of the type `A`. When `A` is a Hopf algebra over
`R` it carries the reversed product, the reversed coproduct, and the unit, counit and antipode
of `A`. -/
def OpCop (_R A : Type*) : Type _ := A

namespace OpCop

variable {R A : Type*}

instance instSemiring [Semiring A] : Semiring (OpCop R A) where
  __ := (inferInstance : AddCommMonoidWithOne A)
  mul := fun a b : A => b * a
  left_distrib := fun a b c : A => add_mul b c a
  right_distrib := fun a b c : A => mul_add c a b
  zero_mul := fun a : A => mul_zero a
  mul_zero := fun a : A => zero_mul a
  mul_assoc := fun a b c : A => (mul_assoc c b a).symm
  one_mul := fun a : A => mul_one a
  mul_one := fun a : A => one_mul a
  npow := fun n (a : A) => a ^ n
  npow_zero := fun a : A => pow_zero a
  npow_succ := fun n (a : A) => pow_succ' a n

instance instRing [Ring A] : Ring (OpCop R A) where
  __ := (instSemiring : Semiring (OpCop R A))
  __ := (inferInstance : AddCommGroupWithOne A)

/-- The product of `Hopf.OpCop R A` is the product of `A` with its factors exchanged. -/
@[simp]
theorem mul_def [Semiring A] (a b : OpCop R A) : a * b = @HMul.hMul A A A _ b a :=
  rfl

/-- The unit of `Hopf.OpCop R A` is the unit of `A`. -/
theorem one_def [Semiring A] : (1 : OpCop R A) = (1 : A) :=
  rfl

variable [CommSemiring R]

section Algebra

variable [Semiring A] [Algebra R A]

instance instAlgebra : Algebra R (OpCop R A) where
  smul := fun r (a : A) => r • a
  algebraMap :=
    { toFun := algebraMap R A
      map_one' := map_one (algebraMap R A)
      map_mul' := fun x y => by
        rw [mul_comm]
        exact map_mul (algebraMap R A) y x
      map_zero' := map_zero (algebraMap R A)
      map_add' := map_add (algebraMap R A) }
  commutes' := fun r (a : A) => (Algebra.commutes r a).symm
  smul_def' := fun r (a : A) => (Algebra.smul_def r a).trans (Algebra.commutes r a)

/-- The scalar multiplication of `Hopf.OpCop R A` is that of `A`. -/
theorem smul_def (r : R) (a : OpCop R A) : r • a = @HSMul.hSMul R A A _ r a :=
  rfl

/-- The structure map `R → Hopf.OpCop R A` is that of `A`. -/
theorem algebraMap_def (r : R) : algebraMap R (OpCop R A) r = algebraMap R A r :=
  rfl

instance instFree [Module.Free R A] : Module.Free R (OpCop R A) :=
  inferInstanceAs (Module.Free R A)

instance instFinite [Module.Finite R A] : Module.Finite R (OpCop R A) :=
  inferInstanceAs (Module.Finite R A)

variable (R A) in
/-- The identity of `A`, as a linear equivalence from `A` onto `Hopf.OpCop R A`. -/
def of : A ≃ₗ[R] OpCop R A :=
  LinearEquiv.refl R A

/-- The identity `Hopf.OpCop.of` reverses products. -/
theorem of_mul (a b : A) : of R A (a * b) = of R A b * of R A a :=
  rfl

/-- The tensor square of the identity `Hopf.OpCop.of` is the identity. -/
theorem map_of_of (x : A ⊗[R] A) :
    TensorProduct.map (of R A).toLinearMap (of R A).toLinearMap x = x :=
  LinearMap.congr_fun (TensorProduct.map_id (R := R) (M := A) (N := A)) x

end Algebra

instance instCoalgebra [Semiring A] [Bialgebra R A] : Coalgebra R (OpCop R A) :=
  copCoalgebra R A

section Bialgebra

variable [Semiring A] [Bialgebra R A]

/-- The coproduct of `Hopf.OpCop R A` is the coproduct of `A` with its two legs exchanged. -/
@[simp]
theorem comul_def (a : OpCop R A) :
    comul (R := R) a = TensorProduct.comm R A A (comul (R := R) (A := A) a) :=
  rfl

/-- The counit of `Hopf.OpCop R A` is the counit of `A`. -/
@[simp]
theorem counit_def (a : OpCop R A) : counit (R := R) a = counit (R := R) (A := A) a :=
  rfl

/-- Exchanging the two legs takes the product of `A ⊗ A` to the reversed product of the tensor
square of `Hopf.OpCop R A`. -/
private theorem map_comm_mul (x y : A ⊗[R] A) :
    TensorProduct.map (of R A).toLinearMap (of R A).toLinearMap
        (TensorProduct.comm R A A (x * y)) =
      TensorProduct.map (of R A).toLinearMap (of R A).toLinearMap (TensorProduct.comm R A A y) *
        TensorProduct.map (of R A).toLinearMap (of R A).toLinearMap
          (TensorProduct.comm R A A x) := by
  induction x with
  | zero => simp
  | tmul a b =>
    induction y with
    | zero => simp
    | tmul c d =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.comm_tmul,
        TensorProduct.map_tmul, LinearEquiv.coe_coe, of_mul]
    | add y₁ y₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂, add_mul]
  | add x₁ x₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂, mul_add]

instance instBialgebra : Bialgebra R (OpCop R A) :=
  Bialgebra.mk' R (OpCop R A) (Bialgebra.counit_one (R := R) (A := A))
    (fun {a b} => (Bialgebra.counit_mul (R := R) (A := A) b a).trans (mul_comm _ _))
    (congrArg (TensorProduct.comm R A A) (Bialgebra.comul_one (R := R) (A := A)))
    (fun {a b} => by
      have h := map_comm_mul (R := R) (comul (R := R) (A := A) b) (comul (R := R) (A := A) a)
      rw [map_of_of, map_of_of, map_of_of] at h
      exact (congrArg (TensorProduct.comm R A A)
        (Bialgebra.comul_mul (R := R) (A := A) b a)).trans h)

end Bialgebra

section HopfAlgebra

variable [Semiring A] [HopfAlgebra R A]

/-- For `x = ∑ aᵢ ⊗ bᵢ` and a linear endomorphism `f` of `A`: the product of `Hopf.OpCop R A`
applied to `∑ f bᵢ ⊗ aᵢ` is `∑ aᵢ * f bᵢ`. -/
private theorem mul'_rTensor_comm (f : A →ₗ[R] A) (x : A ⊗[R] A) :
    LinearMap.mul' R (OpCop R A)
        (((of R A).toLinearMap ∘ₗ f ∘ₗ (of R A).symm.toLinearMap).rTensor (OpCop R A)
          (TensorProduct.map (of R A).toLinearMap (of R A).toLinearMap
            (TensorProduct.comm R A A x))) =
      of R A (LinearMap.mul' R A (f.lTensor A x)) := by
  induction x with
  | zero => simp
  | tmul a b =>
    simp only [TensorProduct.comm_tmul, TensorProduct.map_tmul, LinearEquiv.coe_coe,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply, LinearMap.comp_apply,
      LinearEquiv.symm_apply_apply, of_mul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- For `x = ∑ aᵢ ⊗ bᵢ` and a linear endomorphism `f` of `A`: the product of `Hopf.OpCop R A`
applied to `∑ bᵢ ⊗ f aᵢ` is `∑ f aᵢ * bᵢ`. -/
private theorem mul'_lTensor_comm (f : A →ₗ[R] A) (x : A ⊗[R] A) :
    LinearMap.mul' R (OpCop R A)
        (((of R A).toLinearMap ∘ₗ f ∘ₗ (of R A).symm.toLinearMap).lTensor (OpCop R A)
          (TensorProduct.map (of R A).toLinearMap (of R A).toLinearMap
            (TensorProduct.comm R A A x))) =
      of R A (LinearMap.mul' R A (f.rTensor A x)) := by
  induction x with
  | zero => simp
  | tmul a b =>
    simp only [TensorProduct.comm_tmul, TensorProduct.map_tmul, LinearEquiv.coe_coe,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply, LinearMap.comp_apply,
      LinearEquiv.symm_apply_apply, of_mul]
  | add x y hx hy => simp only [map_add, hx, hy]

instance instHopfAlgebra : HopfAlgebra R (OpCop R A) where
  antipode := antipode R (A := A)
  mul_antipode_rTensor_comul := LinearMap.ext fun a : A => by
    have h := mul'_rTensor_comm (antipode R) (comul (R := R) (A := A) a)
    rw [map_of_of] at h
    exact h.trans (congrArg (of R A) (mul_antipode_lTensor_comul_apply (R := R) (A := A) a))
  mul_antipode_lTensor_comul := LinearMap.ext fun a : A => by
    have h := mul'_lTensor_comm (antipode R) (comul (R := R) (A := A) a)
    rw [map_of_of] at h
    exact h.trans (congrArg (of R A) (mul_antipode_rTensor_comul_apply (R := R) (A := A) a))

/-- The antipode of `Hopf.OpCop R A` is the antipode of `A`. -/
@[simp]
theorem antipode_def (a : OpCop R A) : antipode R a = antipode R (A := A) a :=
  rfl

end HopfAlgebra

end OpCop

end Hopf
