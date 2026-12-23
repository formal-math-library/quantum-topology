/-
Central tensors of an algebra: sandwich maps, the enveloping algebra, and the comultiplication
attached to a central tensor.
-/
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Coalgebra.Basic
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Data.Matrix.Basic

/-!
# Central tensors

Let `A` be an algebra over a commutative ring `k`. An element `e = ∑ xᵢ ⊗ yᵢ` of `A ⊗[k] A` is
called central here when `(w ⊗ 1) * e = e * (1 ⊗ w)` for all `w : A`, the product being that of
the tensor product algebra. This file proves facts about such elements in terms of Mathlib alone,
so that it can be used by files that do not import the definitions of `Canon.Frobenius.Triple`.

## Main results

* `Frobenius.CentralTensor.sandwich_comm`: for central `e`, each `∑ xᵢ * a * yᵢ` lies in the
  centre of `A`.
* `Frobenius.CentralTensor.central_iff_enveloping`: centrality of `e` says that the image of `e`
  in the enveloping algebra `A ⊗[k] Aᵐᵒᵖ` is killed by all `w ⊗ 1 - 1 ⊗ wᵒᵖ`.
* `Frobenius.CentralTensor.coalgebraOf`: a central `e` and a functional `ε` with
  `∑ ε(xᵢ) yᵢ = 1 = ∑ xᵢ ε(yᵢ)` give a coalgebra structure with comultiplication
  `z ↦ e * (1 ⊗ z)` and counit `ε`.
* `Frobenius.CentralTensor.comulOf_comp_mul'_eq_rTensor`, `comulOf_comp_mul'_eq_lTensor`: this
  comultiplication satisfies the two Frobenius laws.
-/

open scoped TensorProduct

namespace Frobenius

namespace CentralTensor

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- The linear map `A ⊗ A → A` sending `x ⊗ y` to `x * a * y`. -/
noncomputable def sandwich (k : Type*) {A : Type*} [CommRing k] [Ring A] [Algebra k A] (a : A) :
    A ⊗[k] A →ₗ[k] A :=
  LinearMap.mul' k A ∘ₗ (LinearMap.mulRight k a).rTensor A

/-- The sandwich map on a pure tensor. -/
@[simp]
theorem sandwich_tmul (a x y : A) : sandwich k a (x ⊗ₜ[k] y) = x * a * y := by
  simp [sandwich]

/-- The sandwich map at `a = 1` is the multiplication map. -/
theorem sandwich_one (t : A ⊗[k] A) : sandwich k (1 : A) t = LinearMap.mul' k A t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp [hx, hy]

/-- The sandwich map turns left multiplication by `w ⊗ 1` into left multiplication by `w`. -/
theorem sandwich_tmul_one_mul (a w : A) (t : A ⊗[k] A) :
    sandwich k a ((w ⊗ₜ[k] (1 : A)) * t) = w * sandwich k a t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [mul_assoc]
  | add x y hx hy => simp [mul_add, hx, hy]

/-- The sandwich map turns right multiplication by `1 ⊗ w` into right multiplication by `w`. -/
theorem sandwich_mul_one_tmul (a w : A) (t : A ⊗[k] A) :
    sandwich k a (t * ((1 : A) ⊗ₜ[k] w)) = sandwich k a t * w := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [mul_assoc]
  | add x y hx hy => simp [add_mul, hx, hy]

/-- If `e = ∑ xᵢ ⊗ yᵢ` is central, then `∑ xᵢ * a * yᵢ` commutes with every element of `A`. -/
theorem sandwich_comm {e : A ⊗[k] A}
    (he : ∀ w : A, (w ⊗ₜ[k] (1 : A)) * e = e * ((1 : A) ⊗ₜ[k] w)) (a w : A) :
    w * sandwich k a e = sandwich k a e * w := by
  rw [← sandwich_tmul_one_mul, he, sandwich_mul_one_tmul]

/-- The identification of `A ⊗ A` with the enveloping algebra `A ⊗ Aᵐᵒᵖ`, as `k`-modules:
`x ⊗ y ↦ x ⊗ yᵒᵖ`. -/
noncomputable def toEnveloping (k A : Type*) [CommRing k] [Ring A] [Algebra k A] :
    A ⊗[k] A ≃ₗ[k] A ⊗[k] Aᵐᵒᵖ :=
  TensorProduct.congr (LinearEquiv.refl k A) (MulOpposite.opLinearEquiv k)

/-- The identification with the enveloping algebra on a pure tensor. -/
@[simp]
theorem toEnveloping_tmul (x y : A) :
    toEnveloping k A (x ⊗ₜ[k] y) = x ⊗ₜ[k] MulOpposite.op y := by
  simp [toEnveloping]

/-- In the enveloping algebra, `w ⊗ 1 - 1 ⊗ wᵒᵖ` times the image of `t` is the image of
`(w ⊗ 1) * t - t * (1 ⊗ w)`. -/
theorem sub_mul_toEnveloping (w : A) (t : A ⊗[k] A) :
    (w ⊗ₜ[k] (1 : Aᵐᵒᵖ) - (1 : A) ⊗ₜ[k] MulOpposite.op w) * toEnveloping k A t =
      toEnveloping k A ((w ⊗ₜ[k] (1 : A)) * t - t * ((1 : A) ⊗ₜ[k] w)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [sub_mul]
  | add x y hx hy => simp only [mul_add, add_mul, map_add, hx, hy, map_sub]; abel

/-- Centrality of `e` in `A ⊗ A` says that the elements `w ⊗ 1 - 1 ⊗ wᵒᵖ` of the enveloping
algebra `A ⊗ Aᵐᵒᵖ` annihilate the image of `e`. -/
theorem central_iff_enveloping (e : A ⊗[k] A) :
    (∀ w : A, (w ⊗ₜ[k] (1 : A)) * e = e * ((1 : A) ⊗ₜ[k] w)) ↔
      ∀ w : A,
        (w ⊗ₜ[k] (1 : Aᵐᵒᵖ) - (1 : A) ⊗ₜ[k] MulOpposite.op w) * toEnveloping k A e = 0 := by
  constructor
  · intro h w
    rw [sub_mul_toEnveloping, h w, sub_self, map_zero]
  · intro h w
    have := h w
    rw [sub_mul_toEnveloping] at this
    exact sub_eq_zero.mp ((toEnveloping k A).injective (this.trans (map_zero _).symm))

/-- The map `z ↦ e * (1 ⊗ z)`, the comultiplication attached to an element `e` of `A ⊗ A`. -/
noncomputable def comulOf (e : A ⊗[k] A) : A →ₗ[k] A ⊗[k] A :=
  LinearMap.mulLeft k e ∘ₗ TensorProduct.mk k A A 1

/-- The comultiplication attached to `e` sends `z` to `e * (1 ⊗ z)`. -/
@[simp]
theorem comulOf_apply (e : A ⊗[k] A) (z : A) : comulOf e z = e * ((1 : A) ⊗ₜ[k] z) := rfl

/-- `(ε ⊗ id) (t * (1 ⊗ z)) = (ε ⊗ id) t * z`, read in `k ⊗ A = A`. -/
theorem lid_rTensor_mul_one_tmul (ε : A →ₗ[k] k) (t : A ⊗[k] A) (z : A) :
    TensorProduct.lid k A (ε.rTensor A (t * ((1 : A) ⊗ₜ[k] z))) =
      TensorProduct.lid k A (ε.rTensor A t) * z := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp [add_mul, hx, hy]

/-- `(id ⊗ ε) ((z ⊗ 1) * t) = z * (id ⊗ ε) t`, read in `A ⊗ k = A`. -/
theorem rid_lTensor_tmul_one_mul (ε : A →ₗ[k] k) (t : A ⊗[k] A) (z : A) :
    TensorProduct.rid k A (ε.lTensor A ((z ⊗ₜ[k] (1 : A)) * t)) =
      z * TensorProduct.rid k A (ε.lTensor A t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp [mul_add, hx, hy]

/-- For central `e`, `(id ⊗ Δ) t = (t ⊗ 1) * (1 ⊗ e)` in `A ⊗ (A ⊗ A)`, where `Δ` is the
comultiplication attached to `e`. -/
theorem lTensor_comulOf (e : A ⊗[k] A)
    (he : ∀ w : A, (w ⊗ₜ[k] (1 : A)) * e = e * ((1 : A) ⊗ₜ[k] w)) (t : A ⊗[k] A) :
    (comulOf e).lTensor A t =
      Algebra.TensorProduct.assoc k k k A A A (t ⊗ₜ[k] (1 : A)) * ((1 : A) ⊗ₜ[k] e) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [LinearMap.lTensor_tmul, comulOf_apply, Algebra.TensorProduct.assoc_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [← he]
  | add x y hx hy => simp only [map_add, hx, hy, TensorProduct.add_tmul, add_mul]

/-- `(Δ ⊗ id) t = (e ⊗ 1) * (1 ⊗ t)` in `A ⊗ (A ⊗ A)`, where `Δ` is the comultiplication
attached to `e`. -/
theorem assoc_rTensor_comulOf (e : A ⊗[k] A) (t : A ⊗[k] A) :
    TensorProduct.assoc k A A A ((comulOf e).rTensor A t) =
      Algebra.TensorProduct.assoc k k k A A A (e ⊗ₜ[k] (1 : A)) * ((1 : A) ⊗ₜ[k] t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    have h : (e * ((1 : A) ⊗ₜ[k] x)) ⊗ₜ[k] y =
        (e ⊗ₜ[k] (1 : A)) * (((1 : A) ⊗ₜ[k] x) ⊗ₜ[k] y) := by
      simp
    have h2 : ∀ s : (A ⊗[k] A) ⊗[k] A, TensorProduct.assoc k A A A s =
        Algebra.TensorProduct.assoc k k k A A A s := fun s => rfl
    simp only [LinearMap.rTensor_tmul, comulOf_apply]
    rw [h, h2, map_mul]
    simp
  | add x y hx hy => simp only [map_add, hx, hy, TensorProduct.tmul_add, mul_add]

/-- The coalgebra structure on `A` attached to a central element `e` of `A ⊗ A` and a functional
`ε` with `∑ ε(xᵢ) yᵢ = 1 = ∑ xᵢ ε(yᵢ)`: the comultiplication is `z ↦ e * (1 ⊗ z)` and the counit
is `ε`. -/
@[reducible]
noncomputable def coalgebraOf (ε : A →ₗ[k] k) (e : A ⊗[k] A)
    (he : ∀ w : A, (w ⊗ₜ[k] (1 : A)) * e = e * ((1 : A) ⊗ₜ[k] w))
    (h1 : TensorProduct.lid k A (ε.rTensor A e) = 1)
    (h2 : TensorProduct.rid k A (ε.lTensor A e) = 1) : Coalgebra k A where
  comul := comulOf e
  counit := ε
  coassoc := by
    ext z
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    rw [assoc_rTensor_comulOf, lTensor_comulOf e he]
    simp only [comulOf_apply]
    have : ((e * ((1 : A) ⊗ₜ[k] z)) ⊗ₜ[k] (1 : A) : (A ⊗[k] A) ⊗[k] A) =
        (e ⊗ₜ[k] (1 : A)) * (((1 : A) ⊗ₜ[k] z) ⊗ₜ[k] (1 : A)) := by simp
    rw [this, map_mul, ← he z]
    simp [mul_assoc]
  rTensor_counit_comp_comul := by
    ext z
    apply (TensorProduct.lid k A).injective
    simp only [LinearMap.coe_comp, Function.comp_apply, comulOf_apply]
    rw [lid_rTensor_mul_one_tmul, h1]
    simp
  lTensor_counit_comp_comul := by
    ext z
    apply (TensorProduct.rid k A).injective
    simp only [LinearMap.coe_comp, Function.comp_apply, comulOf_apply]
    rw [← he, rid_lTensor_tmul_one_mul, h2]
    simp

/-- `(μ ⊗ id) (a ⊗ t) = (a ⊗ 1) * t`, with `a ⊗ t` read in `(A ⊗ A) ⊗ A`. -/
theorem mul'_rTensor_assoc_symm_tmul (a : A) (t : A ⊗[k] A) :
    (LinearMap.mul' k A).rTensor A ((TensorProduct.assoc k A A A).symm (a ⊗ₜ[k] t)) =
      (a ⊗ₜ[k] (1 : A)) * t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy, mul_add]

/-- `(id ⊗ μ) (t ⊗ b) = t * (1 ⊗ b)`, with `t ⊗ b` read in `A ⊗ (A ⊗ A)`. -/
theorem mul'_lTensor_assoc_tmul (t : A ⊗[k] A) (b : A) :
    (LinearMap.mul' k A).lTensor A (TensorProduct.assoc k A A A (t ⊗ₜ[k] b)) =
      t * ((1 : A) ⊗ₜ[k] b) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy, add_mul]

/-- The comultiplication `z ↦ e * (1 ⊗ z)` of a central `e` satisfies the first Frobenius law
`Δ ∘ μ = (μ ⊗ id) ∘ (id ⊗ Δ)`. -/
theorem comulOf_comp_mul'_eq_rTensor (e : A ⊗[k] A)
    (he : ∀ w : A, (w ⊗ₜ[k] (1 : A)) * e = e * ((1 : A) ⊗ₜ[k] w)) :
    comulOf e ∘ₗ LinearMap.mul' k A =
      (LinearMap.mul' k A).rTensor A ∘ₗ (TensorProduct.assoc k A A A).symm.toLinearMap ∘ₗ
        (comulOf e).lTensor A := by
  ext a b
  simp only [TensorProduct.AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_self,
    TensorProduct.curry_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.mul'_apply,
    comulOf_apply, LinearEquiv.coe_coe, LinearMap.lTensor_tmul]
  rw [mul'_rTensor_assoc_symm_tmul, ← mul_assoc, he a, mul_assoc]
  simp

/-- The comultiplication `z ↦ e * (1 ⊗ z)` satisfies the second Frobenius law
`Δ ∘ μ = (id ⊗ μ) ∘ (Δ ⊗ id)`. -/
theorem comulOf_comp_mul'_eq_lTensor (e : A ⊗[k] A) :
    comulOf e ∘ₗ LinearMap.mul' k A =
      (LinearMap.mul' k A).lTensor A ∘ₗ (TensorProduct.assoc k A A A).toLinearMap ∘ₗ
        (comulOf e).rTensor A := by
  ext a b
  simp only [TensorProduct.AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_self,
    TensorProduct.curry_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.mul'_apply,
    comulOf_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul]
  rw [mul'_lTensor_assoc_tmul, mul_assoc]
  simp

/-- The functional `x ⊗ y ↦ x a b * y c d` on `Matrix n n k ⊗ Matrix n n k`; it separates
tensors of matrices. -/
noncomputable def entryPair (k : Type*) [CommRing k] {n : Type*} (a b c d : n) :
    Matrix n n k ⊗[k] Matrix n n k →ₗ[k] k :=
  LinearMap.mul' k k ∘ₗ
    TensorProduct.map (Matrix.entryLinearMap k k a b) (Matrix.entryLinearMap k k c d)

/-- The entry functional on a pure tensor. -/
@[simp]
theorem entryPair_tmul (k : Type*) [CommRing k] {n : Type*} (a b c d : n) (x y : Matrix n n k) :
    entryPair k a b c d (x ⊗ₜ[k] y) = x a b * y c d := by
  simp [entryPair]

end CentralTensor

end Frobenius
