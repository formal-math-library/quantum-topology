import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.Coalgebra.TensorProduct
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Tactic.LinearCombination

/-!
# Linear forms on the tensor square of a group algebra

For a commutative ring `k` and a group `G`, a linear form on `k[G] ⊗ k[G]` is the bilinear
extension `MonoidAlgebra.cochainForm k ω` of a function `ω : G → G → k`, its values on the pairs
of group elements. This file computes, in terms of `ω`, the expressions that enter the laws of
a Hopf 2-cocycle of the group algebra: the two sides `σ(x₁ y₁ ⊗ z) σ(x₂ ⊗ y₂)` and
`σ(x ⊗ y₁ z₁) σ(y₂ ⊗ z₂)` of the cocycle identity, the convolution product, and the product
`x ⋆ y = σ(x₁ ⊗ y₁) x₂ y₂` that a form `σ` defines on a bialgebra. It does not depend on
the definition of a Hopf 2-cocycle.

## Main results

* `MonoidAlgebra.eq_cochainForm`: every linear form on `k[G] ⊗ k[G]` is the form of its values.
* `MonoidAlgebra.cochainForm_cocycle`: the cocycle identity holds for all elements of the group
  algebra as soon as `ω (a b, c) ω (a, b) = ω (a, b c) ω (b, c)` for all group elements.
* `MonoidAlgebra.cochainForm_convMul`, `MonoidAlgebra.cochainForm_one`: convolution of forms is
  the pointwise product of their values, and the form of the constant `1` is the unit.
* `Bialgebra.formMul`: the product `x ⋆ y = σ(x₁ ⊗ y₁) x₂ y₂`; on a group algebra
  `g ⋆ h = ω (g, h) g h` (`MonoidAlgebra.formMul_cochainForm_single`).
-/

open TensorProduct

namespace MonoidAlgebra

section Form

variable (k : Type*) {G : Type*} [CommRing k]

/-- The linear form on `k[G] ⊗ k[G]` with the value `ω g h` on the pair of group elements
`g`, `h`. -/
noncomputable def cochainForm (ω : G → G → k) :
    MonoidAlgebra k G ⊗[k] MonoidAlgebra k G →ₗ[k] k :=
  TensorProduct.lift ((Finsupp.linearCombination k fun a =>
    Finsupp.linearCombination k (ω a) ∘ₗ (coeffLinearEquiv k).toLinearMap) ∘ₗ
      (coeffLinearEquiv k).toLinearMap)

/-- The form `cochainForm k ω` takes the value `c * d * ω a b` on the pure tensor of `single a c`
and `single b d`. -/
@[simp]
theorem cochainForm_single_tmul_single (ω : G → G → k) (a b : G) (c d : k) :
    cochainForm k ω (single a c ⊗ₜ[k] single b d) = c * d * ω a b := by
  simp [cochainForm]
  ring

variable {k}

/-- Two linear forms on `k[G] ⊗ k[G]` that agree on pairs of group elements are equal. -/
theorem form_ext {σ τ : MonoidAlgebra k G ⊗[k] MonoidAlgebra k G →ₗ[k] k}
    (h : ∀ a b : G, σ (single a 1 ⊗ₜ[k] single b 1) = τ (single a 1 ⊗ₜ[k] single b 1)) :
    σ = τ := by
  ext a b
  simpa using h a b

/-- Every linear form on `k[G] ⊗ k[G]` is the form of its values on pairs of group elements. -/
theorem eq_cochainForm (σ : MonoidAlgebra k G ⊗[k] MonoidAlgebra k G →ₗ[k] k) :
    σ = cochainForm k fun a b => σ (single a 1 ⊗ₜ[k] single b 1) :=
  form_ext fun a b => by simp

/-- The convolution product of two forms is the form of the pointwise product of their
values. -/
theorem cochainForm_convMul (ω ω' : G → G → k) :
    WithConv.toConv (cochainForm k ω) * WithConv.toConv (cochainForm k ω') =
      WithConv.toConv (cochainForm k fun a b => ω a b * ω' a b) := by
  ext a b
  simp [LinearMap.convMul_apply]

/-- The form of the constant function `1` is the unit of the convolution algebra. -/
theorem cochainForm_one : WithConv.toConv (cochainForm k fun _ _ : G => (1 : k)) = 1 := by
  ext a b
  simp

/-- If a form has a convolution inverse on one side, its values are invertible. -/
theorem isUnit_of_cochainForm_convMul_eq_one (ω : G → G → k)
    (τ : WithConv (MonoidAlgebra k G ⊗[k] MonoidAlgebra k G →ₗ[k] k))
    (h : WithConv.toConv (cochainForm k ω) * τ = 1) (a b : G) : IsUnit (ω a b) := by
  have h2 := congrArg (fun f : WithConv (MonoidAlgebra k G ⊗[k] MonoidAlgebra k G →ₗ[k] k) =>
    f.ofConv (single a 1 ⊗ₜ[k] single b 1)) h
  simp [LinearMap.convMul_apply] at h2
  exact IsUnit.of_mul_eq_one _ h2

/-- A form with invertible values is invertible for the convolution product. -/
theorem isUnit_cochainForm (ω : G → G → k) (hu : ∀ a b, IsUnit (ω a b)) :
    IsUnit (WithConv.toConv (cochainForm k ω)) := by
  refine ⟨⟨_, WithConv.toConv (cochainForm k fun a b => Ring.inverse (ω a b)), ?_, ?_⟩, rfl⟩
  · rw [cochainForm_convMul, ← cochainForm_one]
    congr 2
    funext a b
    exact Ring.mul_inverse_cancel _ (hu a b)
  · rw [cochainForm_convMul, ← cochainForm_one]
    congr 2
    funext a b
    exact Ring.inverse_mul_cancel _ (hu a b)

end Form

section Group

variable {k : Type*} {G : Type*} [CommRing k] [Group G]

/-- The two sides of the cocycle identity for the form of `ω`, on group elements with
coefficients. -/
theorem cochainForm_cocycle_single (ω : G → G → k) (a b c : G) (r s t : k) :
    LinearMap.mul' k k
      (TensorProduct.map (cochainForm k ω ∘ₗ (TensorProduct.mk k _ _).flip (single c t) ∘ₗ LinearMap.mul' k _)
        (cochainForm k ω) (tensorTensorTensorComm k _ _ _ _
          (Coalgebra.comul (R := k) (single a r) ⊗ₜ[k] Coalgebra.comul (R := k) (single b s)))) =
      r * s * t * (ω (a * b) c * ω a b) ∧
    LinearMap.mul' k k
      (TensorProduct.map (cochainForm k ω ∘ₗ TensorProduct.mk k _ _ (single a r) ∘ₗ LinearMap.mul' k _)
        (cochainForm k ω) (tensorTensorTensorComm k _ _ _ _
          (Coalgebra.comul (R := k) (single b s) ⊗ₜ[k] Coalgebra.comul (R := k) (single c t)))) =
      r * s * t * (ω a (b * c) * ω b c) := by
  constructor
  · simp [single_mul_single]
    ring
  · simp [single_mul_single]
    ring

/-- If `ω (a b, c) ω (a, b) = ω (a, b c) ω (b, c)` for all group elements, the form of `ω`
satisfies `σ(x₁ y₁ ⊗ z) σ(x₂ ⊗ y₂) = σ(x ⊗ y₁ z₁) σ(y₂ ⊗ z₂)` for all elements of the group
algebra. -/
theorem cochainForm_cocycle (ω : G → G → k)
    (h : ∀ a b c : G, ω (a * b) c * ω a b = ω a (b * c) * ω b c)
    (x y z : MonoidAlgebra k G) :
    LinearMap.mul' k k
      (TensorProduct.map (cochainForm k ω ∘ₗ (TensorProduct.mk k _ _).flip z ∘ₗ LinearMap.mul' k _)
        (cochainForm k ω) (tensorTensorTensorComm k _ _ _ _
          (Coalgebra.comul (R := k) x ⊗ₜ[k] Coalgebra.comul (R := k) y))) =
    LinearMap.mul' k k
      (TensorProduct.map (cochainForm k ω ∘ₗ TensorProduct.mk k _ _ x ∘ₗ LinearMap.mul' k _)
        (cochainForm k ω) (tensorTensorTensorComm k _ _ _ _
          (Coalgebra.comul (R := k) y ⊗ₜ[k] Coalgebra.comul (R := k) z))) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x x' hx hx' =>
    simp only [map_add, add_tmul, LinearMap.add_comp, LinearMap.comp_add,
      TensorProduct.map_add_left, LinearMap.add_apply, hx, hx']
  | single a r =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y y' hy hy' =>
      simp only [map_add, add_tmul, tmul_add, hy, hy']
    | single b s =>
      induction z using MonoidAlgebra.induction_linear with
      | zero => simp
      | add z z' hz hz' =>
        simp only [map_add, tmul_add, LinearMap.add_comp, LinearMap.comp_add,
          TensorProduct.map_add_left, LinearMap.add_apply, hz, hz']
      | single c t =>
        rw [(cochainForm_cocycle_single ω a b c r s t).1,
          (cochainForm_cocycle_single ω a b c r s t).2, h]

/-- A form with `ω (1, a) = 1` for all `a` restricts to the counit on `1 ⊗ x`. -/
theorem cochainForm_one_tmul (ω : G → G → k) (h : ∀ a, ω 1 a = 1) (x : MonoidAlgebra k G) :
    cochainForm k ω (1 ⊗ₜ[k] x) = Coalgebra.counit (R := k) x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
  | single a r => simp [one_def, h]

/-- A form with `ω (a, 1) = 1` for all `a` restricts to the counit on `x ⊗ 1`. -/
theorem cochainForm_tmul_one (ω : G → G → k) (h : ∀ a, ω a 1 = 1) (x : MonoidAlgebra k G) :
    cochainForm k ω (x ⊗ₜ[k] 1) = Coalgebra.counit (R := k) x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
  | single a r => simp [one_def, h]

end Group

end MonoidAlgebra

namespace Bialgebra

variable {k H : Type*} [CommRing k] [Ring H] [Bialgebra k H]

/-- The product `x ⋆ y = σ(x₁ ⊗ y₁) x₂ y₂` that a linear form `σ` on `H ⊗ H` defines on a
bialgebra `H`, as a bilinear map. -/
noncomputable def formMul (σ : H ⊗[k] H →ₗ[k] k) : H →ₗ[k] H →ₗ[k] H :=
  _root_.TensorProduct.curry ((_root_.TensorProduct.lid k H).toLinearMap ∘ₗ
    _root_.TensorProduct.map σ (LinearMap.mul' k H) ∘ₗ
      (tensorTensorTensorComm k H H H H).toLinearMap ∘ₗ
        _root_.TensorProduct.map Coalgebra.comul Coalgebra.comul)

/-- The product `formMul σ x y` is `σ (x₁ ⊗ y₁) • (x₂ * y₂)`, written with the coproducts of `x` and
`y` and the exchange of the two middle legs. -/
theorem formMul_apply (σ : H ⊗[k] H →ₗ[k] k) (x y : H) :
    formMul σ x y = _root_.TensorProduct.lid k H (_root_.TensorProduct.map σ (LinearMap.mul' k H)
      (tensorTensorTensorComm k H H H H
        (Coalgebra.comul (R := k) x ⊗ₜ[k] Coalgebra.comul (R := k) y))) :=
  rfl

end Bialgebra

namespace MonoidAlgebra

variable {k : Type*} {G : Type*} [CommRing k] [Group G]

/-- On a group algebra the product of a form is `g ⋆ h = ω (g, h) g h`. -/
@[simp]
theorem formMul_cochainForm_single (ω : G → G → k) (a b : G) (r s : k) :
    Bialgebra.formMul (cochainForm k ω) (single a r) (single b s) =
      single (a * b) (r * s * ω a b) := by
  simp [Bialgebra.formMul_apply, single_mul_single]
  ring_nf

/-- The product of the form of `ω` is associative exactly when
`ω (a b, c) ω (a, b) = ω (a, b c) ω (b, c)` for all group elements. -/
theorem formMul_cochainForm_assoc_iff (ω : G → G → k) :
    (∀ x y z : MonoidAlgebra k G,
      Bialgebra.formMul (cochainForm k ω) (Bialgebra.formMul (cochainForm k ω) x y) z =
        Bialgebra.formMul (cochainForm k ω) x (Bialgebra.formMul (cochainForm k ω) y z)) ↔
      ∀ a b c : G, ω (a * b) c * ω a b = ω a (b * c) * ω b c := by
  constructor
  · intro h a b c
    have h1 := h (single a 1) (single b 1) (single c 1)
    simp only [formMul_cochainForm_single, one_mul, mul_assoc] at h1
    have h2 := congrArg (fun f : MonoidAlgebra k G => f.coeff (a * (b * c))) h1
    simp only [coeff_single, Finsupp.single_eq_same] at h2
    rw [mul_comm (ω (a * b) c), h2, mul_comm]
  · intro h x y z
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
    | single a r =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
      | single b s =>
        induction z using MonoidAlgebra.induction_linear with
        | zero => simp
        | add z z' hz hz' => simp only [map_add, hz, hz']
        | single c t =>
          simp only [formMul_cochainForm_single, mul_assoc]
          congr 1
          linear_combination r * s * t * h a b c

/-- The element `1` is a unit for the product of the form of `ω` exactly when `ω` is
normalized. -/
theorem formMul_cochainForm_one_iff (ω : G → G → k) :
    (∀ x : MonoidAlgebra k G, Bialgebra.formMul (cochainForm k ω) 1 x = x ∧
      Bialgebra.formMul (cochainForm k ω) x 1 = x) ↔ (∀ a, ω 1 a = 1) ∧ ∀ a, ω a 1 = 1 := by
  constructor
  · intro h
    refine ⟨fun a => ?_, fun a => ?_⟩
    · have h1 := (h (single a 1)).1
      rw [one_def, formMul_cochainForm_single] at h1
      have h2 := congrArg (fun f : MonoidAlgebra k G => f.coeff a) h1
      simpa using h2
    · have h1 := (h (single a 1)).2
      rw [one_def, formMul_cochainForm_single] at h1
      have h2 := congrArg (fun f : MonoidAlgebra k G => f.coeff a) h1
      simpa using h2
  · rintro ⟨h1, h2⟩ x
    constructor
    · induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | single a r => simp [one_def, h1]
    · induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
      | single a r => simp [one_def, h2]

end MonoidAlgebra

/-! ### Four functions on small groups -/

namespace MonoidAlgebra

/-- The sign bicharacter of the group `ℤˣ` of order two, with rational values: `-1` on the pair
`(-1, -1)` and `1` on the other three pairs. -/
def signCochain (a b : ℤˣ) : ℚ := if a = -1 ∧ b = -1 then -1 else 1

/-- A bicharacter of the four-group `ℤˣ × ℤˣ` that is not symmetric: `-1` on the pairs
`((-1, _), (_, -1))` and `1` elsewhere. -/
def skewCochain (a b : ℤˣ × ℤˣ) : ℚ := if a.1 = -1 ∧ b.2 = -1 then -1 else 1

/-- The function on pairs of elements of `ℤˣ` with the value `0` on `(-1, -1)` and `1` on the
other three pairs. -/
def degenerateCochain (a b : ℤˣ) : ℚ := if a = -1 ∧ b = -1 then 0 else 1

/-- The function on pairs of elements of the cyclic group of order three with the value `2` on
the pair `(g, g)`, `g` the generator, and `1` elsewhere. -/
def cubicCochain (a b : Multiplicative (ZMod 3)) : ℚ :=
  if a = Multiplicative.ofAdd 1 ∧ b = Multiplicative.ofAdd 1 then 2 else 1

/-- The sign bicharacter `signCochain` of the group of order two satisfies the multiplicative
2-cocycle identity. -/
theorem signCochain_cocycle (a b c : ℤˣ) :
    signCochain (a * b) c * signCochain a b = signCochain a (b * c) * signCochain b c := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    rcases Int.units_eq_one_or c with rfl | rfl <;> simp [signCochain]

/-- The function `skewCochain` on the four-group satisfies the multiplicative 2-cocycle identity. -/
theorem skewCochain_cocycle (a b c : ℤˣ × ℤˣ) :
    skewCochain (a * b) c * skewCochain a b = skewCochain a (b * c) * skewCochain b c := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  obtain ⟨c₁, c₂⟩ := c
  rcases Int.units_eq_one_or a₁ with rfl | rfl <;> rcases Int.units_eq_one_or b₁ with rfl | rfl <;>
    rcases Int.units_eq_one_or b₂ with rfl | rfl <;>
    rcases Int.units_eq_one_or c₂ with rfl | rfl <;> simp [skewCochain]

/-- The function `degenerateCochain` on the group of order two satisfies the multiplicative
2-cocycle identity. -/
theorem degenerateCochain_cocycle (a b c : ℤˣ) :
    degenerateCochain (a * b) c * degenerateCochain a b =
      degenerateCochain a (b * c) * degenerateCochain b c := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    rcases Int.units_eq_one_or c with rfl | rfl <;> simp [degenerateCochain]

end MonoidAlgebra

