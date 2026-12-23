/-
Subalgebras of the convolution algebra of the linear functionals on a Hopf algebra that are Hopf
algebras under the transposes of the multiplication, the unit and the antipode.
-/
import Canon.Lemmas.LinearAlgebra.DualTensor
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.Bialgebra.TensorProduct

/-!
# Hopf algebras of linear functionals on a Hopf algebra

Let `A` be a Hopf algebra over a field `k`.  The linear functionals on `A` form an algebra under
the convolution product `(f * g) x = ∑ f x₁ * g x₂`, whose unit is the counit of `A`.  Let `O` be
a subalgebra of this algebra.  A tensor `∑ fᵢ ⊗ gᵢ` of elements of `O` acts on `A ⊗ A` by
`x ⊗ y ↦ ∑ fᵢ x * gᵢ y` (`Hopf.DualSubalgebra.tensor`), and it is determined by this action
(`Hopf.DualSubalgebra.tensor_injective`).

* `Hopf.DualSubalgebra.comul O`: the linear map that sends `f` to the tensor that acts as
  `x ⊗ y ↦ f (x * y)`, when every element of `O` has such a tensor.
* `Hopf.DualSubalgebra.counit O`: the evaluation `f ↦ f 1`.
* `Hopf.DualSubalgebra.antipode O`: the map `f ↦ f ∘ S`, when it preserves `O`.
* `Hopf.DualSubalgebra.IsClosed O`: the two conditions just named.
* `Hopf.DualSubalgebra.hopfAlgebra O h`: under these conditions the three maps make `O` a Hopf
  algebra.

The values of the three maps are `Hopf.DualSubalgebra.tensor_comul`,
`Hopf.DualSubalgebra.counit_apply` and `Hopf.DualSubalgebra.val_antipode`.
-/

open scoped TensorProduct

open WithConv

noncomputable section

namespace Hopf

namespace DualSubalgebra

variable {k : Type*} [Field k] {A : Type*} [Ring A] [HopfAlgebra k A]
variable (O : Subalgebra k (WithConv (A →ₗ[k] k)))

/-- The linear functional on `A` under an element of a subalgebra of the convolution algebra of
the linear functionals on `A`. -/
def val : O →ₗ[k] Module.Dual k A :=
  (WithConv.linearEquiv k (A →ₗ[k] k)).toLinearMap ∘ₗ O.val.toLinearMap

/-- An element of the subalgebra is determined by its functional. -/
theorem val_injective : Function.Injective (val O) :=
  (WithConv.linearEquiv k (A →ₗ[k] k)).injective.comp Subtype.val_injective

/-- The functional on `A ⊗ A` that a tensor of two elements of the subalgebra gives: the tensor
`f ⊗ g` sends `x ⊗ y` to `f x * g y`. -/
def tensor : O ⊗[k] O →ₗ[k] Module.Dual k (A ⊗[k] A) :=
  TensorProduct.dualDistrib k A A ∘ₗ TensorProduct.map (val O) (val O)

/-- The tensor `f ⊗ g` sends `x ⊗ y` to `f x * g y`. -/
theorem tensor_tmul (f g : O) (x y : A) :
    tensor O (f ⊗ₜ[k] g) (x ⊗ₜ[k] y) = val O f x * val O g y := rfl

/-- A tensor of elements of the subalgebra is determined by the functional that it gives on
`A ⊗ A`. -/
theorem tensor_injective : Function.Injective (tensor O) :=
  TensorProduct.dualDistrib_map_injective (val_injective O) (val_injective O)

/-- The transpose of the multiplication of `A` on a subalgebra `O` of the convolution algebra:
the linear map that sends `f` to the tensor `t` of elements of `O` with
`t (x ⊗ y) = f (x * y)`.  When some element of `O` has no such tensor, this is the zero map. -/
def comul : O →ₗ[k] O ⊗[k] O :=
  LinearMap.factorOrZero (tensor O) ((LinearMap.mul' k A).dualMap ∘ₗ val O)

/-- The transpose of the unit of `A` on a subalgebra of the convolution algebra: the linear map
`f ↦ f 1`. -/
def counit : O →ₗ[k] k :=
  Module.Dual.eval k A 1 ∘ₗ val O

/-- The counit is the evaluation at `1`. -/
theorem counit_apply (f : O) : counit O f = val O f 1 := rfl

/-- The transpose of the antipode `S` of `A` on a subalgebra `O` of the convolution algebra: the
linear map `f ↦ f ∘ S`.  When `f ∘ S` is not in `O` for some `f` in `O`, this is the zero map. -/
def antipode : O →ₗ[k] O :=
  LinearMap.codRestrictOrZero (Subalgebra.toSubmodule O)
    ((WithConv.linearEquiv k (A →ₗ[k] k)).symm.toLinearMap ∘ₗ
      (HopfAlgebra.antipode k (A := A)).dualMap ∘ₗ val O)

/-- A subalgebra `O` of the convolution algebra of the linear functionals on a Hopf algebra `A`
is closed under the transposes of the multiplication and of the antipode `S` of `A`: for every
`f` in `O` the functional `x ⊗ y ↦ f (x * y)` is given by a tensor of elements of `O`, and
`f ∘ S` is in `O`. -/
def IsClosed : Prop :=
  (∀ f : O, (LinearMap.mul' k A).dualMap (val O f) ∈ LinearMap.range (tensor O)) ∧
    ∀ f : O, toConv (val O f ∘ₗ HopfAlgebra.antipode k) ∈ O

variable {O}

/-- The coproduct of `f` gives the functional `f ∘ (multiplication)` on `A ⊗ A`. -/
theorem tensor_comul_eq (h : IsClosed O) (f : O) :
    tensor O (comul O f) = (LinearMap.mul' k A).dualMap (val O f) :=
  LinearMap.apply_factorOrZero (tensor_injective O) h.1 f

/-- The coproduct of `f` acts on `x ⊗ y` as `f (x * y)`. -/
theorem tensor_comul (h : IsClosed O) (f : O) (x y : A) :
    tensor O (comul O f) (x ⊗ₜ[k] y) = val O f (x * y) :=
  LinearMap.congr_fun (tensor_comul_eq h f) (x ⊗ₜ[k] y)

/-- The coproduct of `f` is the only tensor of elements of `O` that acts on `x ⊗ y` as
`f (x * y)`. -/
theorem comul_eq (h : IsClosed O) {f : O} {t : O ⊗[k] O}
    (ht : ∀ x y : A, tensor O t (x ⊗ₜ[k] y) = val O f (x * y)) : comul O f = t :=
  tensor_injective O (TensorProduct.ext' fun x y => (tensor_comul h f x y).trans (ht x y).symm)

/-- The antipode of `f` is `f ∘ S`. -/
theorem val_antipode (h : IsClosed O) (f : O) (x : A) :
    val O (antipode O f) x = val O f (HopfAlgebra.antipode k x) :=
  congrArg (fun g : WithConv (A →ₗ[k] k) => g.ofConv x)
    (LinearMap.coe_codRestrictOrZero_apply (p := Subalgebra.toSubmodule O) h.2 f)

/-- The product of the subalgebra is the convolution product. -/
theorem val_mul (f g : O) (x : A) :
    val O (f * g) x =
      LinearMap.mul' k k (TensorProduct.map (val O f) (val O g) (Coalgebra.comul x)) := rfl

/-- The unit of the subalgebra is the counit of `A`. -/
theorem val_one (x : A) : val O (1 : O) x = Coalgebra.counit x := rfl

/-- The scalars of the subalgebra are the multiples of the counit of `A`. -/
theorem val_algebraMap (c : k) (x : A) :
    val O (algebraMap k O c) x = c * Coalgebra.counit x := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, val_one, smul_eq_mul]

/-! ### Coassociativity -/

variable (O) in
/-- The functional on `A ⊗ (A ⊗ A)` that a tensor of three elements of the subalgebra gives. -/
def tensor₃ : O ⊗[k] (O ⊗[k] O) →ₗ[k] Module.Dual k (A ⊗[k] (A ⊗[k] A)) :=
  TensorProduct.dualDistrib k A (A ⊗[k] A) ∘ₗ TensorProduct.map (val O) (tensor O)

/-- The tensor `f ⊗ t` sends `x ⊗ Y` to `f x * t Y`. -/
theorem tensor₃_tmul (f : O) (t : O ⊗[k] O) (x : A) (Y : A ⊗[k] A) :
    tensor₃ O (f ⊗ₜ[k] t) (x ⊗ₜ[k] Y) = val O f x * tensor O t Y := rfl

/-- A tensor of three elements of the subalgebra is determined by the functional that it
gives. -/
theorem tensor₃_injective : Function.Injective (tensor₃ O) :=
  TensorProduct.dualDistrib_map_injective (val_injective O) (tensor_injective O)

/-- The reassociated tensor `s ⊗ g` sends `x ⊗ (y ⊗ z)` to `s (x ⊗ y) * g z`. -/
theorem tensor₃_assoc_tmul (s : O ⊗[k] O) (g : O) (x y z : A) :
    tensor₃ O (TensorProduct.assoc k O O O (s ⊗ₜ[k] g)) (x ⊗ₜ[k] (y ⊗ₜ[k] z)) =
      tensor O s (x ⊗ₜ[k] y) * val O g z := by
  induction s using TensorProduct.induction_on with
  | zero =>
    rw [TensorProduct.zero_tmul, LinearEquiv.map_zero, LinearMap.map_zero, LinearMap.map_zero,
      LinearMap.zero_apply, LinearMap.zero_apply, zero_mul]
  | add a b ha hb =>
    rw [TensorProduct.add_tmul, LinearEquiv.map_add, LinearMap.map_add, LinearMap.add_apply, ha,
      hb, LinearMap.map_add, LinearMap.add_apply, add_mul]
  | tmul f f' =>
    rw [TensorProduct.assoc_tmul, tensor₃_tmul, tensor_tmul, tensor_tmul, mul_assoc]

/-- The coproduct applied to the first factor of a tensor `t`, evaluated at `x ⊗ (y ⊗ z)`, is
`t` evaluated at `(x * y) ⊗ z`. -/
theorem tensor₃_assoc_rTensor (h : IsClosed O) (t : O ⊗[k] O) (x y z : A) :
    tensor₃ O (TensorProduct.assoc k O O O ((comul O).rTensor O t)) (x ⊗ₜ[k] (y ⊗ₜ[k] z)) =
      tensor O t ((x * y) ⊗ₜ[k] z) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul f g => rw [LinearMap.rTensor_tmul, tensor₃_assoc_tmul, tensor_comul h, tensor_tmul]

/-- The coproduct applied to the second factor of a tensor `t`, evaluated at `x ⊗ (y ⊗ z)`, is
`t` evaluated at `x ⊗ (y * z)`. -/
theorem tensor₃_lTensor (h : IsClosed O) (t : O ⊗[k] O) (x y z : A) :
    tensor₃ O ((comul O).lTensor O t) (x ⊗ₜ[k] (y ⊗ₜ[k] z)) = tensor O t (x ⊗ₜ[k] (y * z)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul f g => rw [LinearMap.lTensor_tmul, tensor₃_tmul, tensor_comul h, tensor_tmul]

/-- The coproduct is coassociative, because the multiplication of `A` is associative. -/
theorem comul_coassoc (h : IsClosed O) :
    (TensorProduct.assoc k O O O).toLinearMap ∘ₗ (comul O).rTensor O ∘ₗ comul O =
      (comul O).lTensor O ∘ₗ comul O := by
  refine LinearMap.ext fun f => tensor₃_injective ?_
  refine TensorProduct.ext (LinearMap.ext fun x => TensorProduct.ext' fun y z => ?_)
  show tensor₃ O (TensorProduct.assoc k O O O ((comul O).rTensor O (comul O f)))
      (x ⊗ₜ[k] (y ⊗ₜ[k] z)) =
    tensor₃ O ((comul O).lTensor O (comul O f)) (x ⊗ₜ[k] (y ⊗ₜ[k] z))
  rw [tensor₃_assoc_rTensor h, tensor₃_lTensor h, tensor_comul h, tensor_comul h, mul_assoc]

/-! ### The counit laws -/

/-- The counit applied to the first factor of a tensor `t`, evaluated at `x`, is `t` evaluated
at `1 ⊗ x`. -/
theorem val_lid_rTensor (t : O ⊗[k] O) (x : A) :
    val O (TensorProduct.lid k O ((counit O).rTensor O t)) x = tensor O t (1 ⊗ₜ[k] x) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul f g =>
    rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, LinearMap.smul_apply,
      smul_eq_mul, tensor_tmul, counit_apply]

/-- The counit applied to the second factor of a tensor `t`, evaluated at `x`, is `t` evaluated
at `x ⊗ 1`. -/
theorem val_rid_lTensor (t : O ⊗[k] O) (x : A) :
    val O (TensorProduct.rid k O ((counit O).lTensor O t)) x = tensor O t (x ⊗ₜ[k] 1) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul f g =>
    rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, LinearMap.smul_apply,
      smul_eq_mul, tensor_tmul, counit_apply, mul_comm]

/-- The left counit law. -/
theorem counit_rTensor_comul (h : IsClosed O) :
    (counit O).rTensor O ∘ₗ comul O = TensorProduct.mk k k O 1 := by
  refine LinearMap.ext fun f => (TensorProduct.lid k O).injective (val_injective O ?_)
  refine LinearMap.ext fun x => ?_
  show val O (TensorProduct.lid k O ((counit O).rTensor O (comul O f))) x =
    val O (TensorProduct.lid k O ((1 : k) ⊗ₜ[k] f)) x
  rw [val_lid_rTensor, tensor_comul h, one_mul, TensorProduct.lid_tmul, one_smul]

/-- The right counit law. -/
theorem counit_lTensor_comul (h : IsClosed O) :
    (counit O).lTensor O ∘ₗ comul O = (TensorProduct.mk k O k).flip 1 := by
  refine LinearMap.ext fun f => (TensorProduct.rid k O).injective (val_injective O ?_)
  refine LinearMap.ext fun x => ?_
  show val O (TensorProduct.rid k O ((counit O).lTensor O (comul O f))) x =
    val O (TensorProduct.rid k O (f ⊗ₜ[k] (1 : k))) x
  rw [val_rid_lTensor, tensor_comul h, mul_one, TensorProduct.rid_tmul, one_smul]

/-! ### The bialgebra laws -/

/-- The counit sends the unit to `1`. -/
theorem counit_one : counit O 1 = 1 := by
  rw [counit_apply, val_one, Bialgebra.counit_one]

/-- The counit is multiplicative. -/
theorem counit_mul (f g : O) : counit O (f * g) = counit O f * counit O g := by
  rw [counit_apply, val_mul, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
    TensorProduct.map_tmul, LinearMap.mul'_apply]
  rfl

/-- The coproduct sends the unit to the unit. -/
theorem comul_one (h : IsClosed O) : comul O 1 = 1 := by
  refine tensor_injective O (TensorProduct.ext' fun x y => ?_)
  rw [tensor_comul h, Algebra.TensorProduct.one_def, tensor_tmul, val_one, val_one, val_one,
    Bialgebra.counit_mul]

variable (O) in
/-- The functional on `(A ⊗ A) ⊗ (A ⊗ A)` given by two tensors `s` and `t` of elements of the
subalgebra: `(a ⊗ b) ⊗ (c ⊗ d) ↦ s (a ⊗ c) * t (b ⊗ d)`. -/
def tensorPair :
    O ⊗[k] O →ₗ[k] O ⊗[k] O →ₗ[k] Module.Dual k ((A ⊗[k] A) ⊗[k] (A ⊗[k] A)) :=
  ((TensorProduct.mk k _ _).compl₁₂ (tensor O) (tensor O)).compr₂
    ((TensorProduct.tensorTensorTensorComm k A A A A).toLinearMap.dualMap ∘ₗ
      TensorProduct.dualDistrib k (A ⊗[k] A) (A ⊗[k] A))

/-- The pair `(s, t)` sends `(a ⊗ b) ⊗ (c ⊗ d)` to `s (a ⊗ c) * t (b ⊗ d)`. -/
theorem tensorPair_apply (s t : O ⊗[k] O) (a b c d : A) :
    tensorPair O s t ((a ⊗ₜ[k] b) ⊗ₜ[k] (c ⊗ₜ[k] d)) =
      tensor O s (a ⊗ₜ[k] c) * tensor O t (b ⊗ₜ[k] d) := rfl

/-- The pair of two pure tensors, in terms of the convolution products of their factors. -/
theorem tensorPair_tmul_tmul (f₁ f₂ g₁ g₂ : O) :
    tensorPair O (f₁ ⊗ₜ[k] f₂) (g₁ ⊗ₜ[k] g₂) =
      LinearMap.mul' k k ∘ₗ TensorProduct.map
        (LinearMap.mul' k k ∘ₗ TensorProduct.map (val O f₁) (val O g₁))
        (LinearMap.mul' k k ∘ₗ TensorProduct.map (val O f₂) (val O g₂)) := by
  refine TensorProduct.ext_fourfold' fun a b c d => ?_
  rw [tensorPair_apply, tensor_tmul, tensor_tmul]
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply]
  ring

/-- The functional of a product of two tensors, in terms of the coproduct of `A`. -/
theorem tensor_mul (s t : O ⊗[k] O) (x y : A) :
    tensor O (s * t) (x ⊗ₜ[k] y) =
      tensorPair O s t (Coalgebra.comul x ⊗ₜ[k] Coalgebra.comul y) := by
  have key : (LinearMap.mul k (O ⊗[k] O)).compr₂ (tensor O) =
      (tensorPair O).compr₂
        (TensorProduct.map (Coalgebra.comul (R := k) (A := A)) Coalgebra.comul).dualMap := by
    refine TensorProduct.ext' fun f₁ f₂ => TensorProduct.ext' fun g₁ g₂ =>
      TensorProduct.ext' fun x y => ?_
    show tensor O ((f₁ ⊗ₜ[k] f₂) * (g₁ ⊗ₜ[k] g₂)) (x ⊗ₜ[k] y) =
      tensorPair O (f₁ ⊗ₜ[k] f₂) (g₁ ⊗ₜ[k] g₂) (Coalgebra.comul x ⊗ₜ[k] Coalgebra.comul y)
    rw [Algebra.TensorProduct.tmul_mul_tmul, tensor_tmul, val_mul, val_mul, tensorPair_tmul_tmul]
    rfl
  exact LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun key s) t) (x ⊗ₜ[k] y)

/-- The convolution of `f` and `g` after the multiplication of `A ⊗ A` is the pair of the
coproducts of `f` and `g`. -/
theorem mul'_map_comp_mul' (h : IsClosed O) (f g : O) :
    (LinearMap.mul' k k ∘ₗ TensorProduct.map (val O f) (val O g)) ∘ₗ
        LinearMap.mul' k (A ⊗[k] A) =
      tensorPair O (comul O f) (comul O g) := by
  refine TensorProduct.ext_fourfold' fun a b c d => ?_
  rw [tensorPair_apply, tensor_comul h, tensor_comul h, LinearMap.comp_apply,
    LinearMap.mul'_apply, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.comp_apply,
    TensorProduct.map_tmul, LinearMap.mul'_apply]

/-- The coproduct is multiplicative, because the coproduct of `A` is. -/
theorem comul_mul (h : IsClosed O) (f g : O) : comul O (f * g) = comul O f * comul O g := by
  refine tensor_injective O (TensorProduct.ext' fun x y => ?_)
  rw [tensor_comul h, val_mul, Bialgebra.comul_mul, tensor_mul, ← mul'_map_comp_mul' h]
  rfl

/-! ### The antipode laws -/

/-- The antipode applied to the first factor of a tensor `t`, then the product, evaluated at
`x`: the tensor `t` evaluated at the coproduct of `x` with `S` applied to its first factor. -/
theorem val_mul'_rTensor (h : IsClosed O) (t : O ⊗[k] O) (x : A) :
    val O (LinearMap.mul' k O ((antipode O).rTensor O t)) x =
      tensor O t ((HopfAlgebra.antipode k).rTensor A (Coalgebra.comul x)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul f g =>
    have h1 : LinearMap.mul' k k ∘ₗ TensorProduct.map (val O (antipode O f)) (val O g) =
        tensor O (f ⊗ₜ[k] g) ∘ₗ (HopfAlgebra.antipode k).rTensor A :=
      TensorProduct.ext' fun a b => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
          LinearMap.mul'_apply, LinearMap.rTensor_tmul, tensor_tmul, val_antipode h]
    rw [LinearMap.rTensor_tmul, LinearMap.mul'_apply, val_mul]
    exact LinearMap.congr_fun h1 _

/-- The antipode applied to the second factor of a tensor `t`, then the product, evaluated at
`x`: the tensor `t` evaluated at the coproduct of `x` with `S` applied to its second factor. -/
theorem val_mul'_lTensor (h : IsClosed O) (t : O ⊗[k] O) (x : A) :
    val O (LinearMap.mul' k O ((antipode O).lTensor O t)) x =
      tensor O t ((HopfAlgebra.antipode k).lTensor A (Coalgebra.comul x)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul f g =>
    have h1 : LinearMap.mul' k k ∘ₗ TensorProduct.map (val O f) (val O (antipode O g)) =
        tensor O (f ⊗ₜ[k] g) ∘ₗ (HopfAlgebra.antipode k).lTensor A :=
      TensorProduct.ext' fun a b => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
          LinearMap.mul'_apply, LinearMap.lTensor_tmul, tensor_tmul, val_antipode h]
    rw [LinearMap.lTensor_tmul, LinearMap.mul'_apply, val_mul]
    exact LinearMap.congr_fun h1 _

/-- The first antipode law. -/
theorem mul'_antipode_rTensor_comul (h : IsClosed O) :
    LinearMap.mul' k O ∘ₗ (antipode O).rTensor O ∘ₗ comul O =
      Algebra.linearMap k O ∘ₗ counit O := by
  refine LinearMap.ext fun f => val_injective O (LinearMap.ext fun x => ?_)
  show val O (LinearMap.mul' k O ((antipode O).rTensor O (comul O f))) x =
    val O (algebraMap k O (counit O f)) x
  rw [val_mul'_rTensor h, tensor_comul_eq h, LinearMap.dualMap_apply,
    HopfAlgebra.mul_antipode_rTensor_comul_apply, val_algebraMap, counit_apply,
    Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul, mul_comm]

/-- The second antipode law. -/
theorem mul'_antipode_lTensor_comul (h : IsClosed O) :
    LinearMap.mul' k O ∘ₗ (antipode O).lTensor O ∘ₗ comul O =
      Algebra.linearMap k O ∘ₗ counit O := by
  refine LinearMap.ext fun f => val_injective O (LinearMap.ext fun x => ?_)
  show val O (LinearMap.mul' k O ((antipode O).lTensor O (comul O f))) x =
    val O (algebraMap k O (counit O f)) x
  rw [val_mul'_lTensor h, tensor_comul_eq h, LinearMap.dualMap_apply,
    HopfAlgebra.mul_antipode_lTensor_comul_apply, val_algebraMap, counit_apply,
    Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul, mul_comm]

/-! ### The Hopf algebra -/

variable (O) in
/-- The Hopf algebra structure on a subalgebra `O` of the convolution algebra of the linear
functionals on a Hopf algebra `A` that is closed under the transposes of the multiplication and
of the antipode of `A`.  The product of `O` is the convolution product and its unit is the
counit of `A`; the coproduct is `comul O`, which sends `f` to the tensor that acts on `x ⊗ y` as
`f (x * y)`; the counit is `counit O`, the evaluation at `1`; the antipode is `antipode O`,
which sends `f` to `f ∘ S`. -/
@[reducible]
def hopfAlgebra (h : IsClosed O) : HopfAlgebra k O :=
  letI : Coalgebra k O :=
    { comul := comul O
      counit := counit O
      coassoc := comul_coassoc h
      rTensor_counit_comp_comul := counit_rTensor_comul h
      lTensor_counit_comp_comul := counit_lTensor_comul h }
  letI : Bialgebra k O :=
    Bialgebra.mk' k O counit_one (fun {f g} => counit_mul f g) (comul_one h)
      (fun {f g} => comul_mul h f g)
  { antipode := antipode O
    mul_antipode_rTensor_comul := mul'_antipode_rTensor_comul h
    mul_antipode_lTensor_comul := mul'_antipode_lTensor_comul h }

end DualSubalgebra

end Hopf
