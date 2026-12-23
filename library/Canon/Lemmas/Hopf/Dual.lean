/-
The laws of the dual of a finite free bialgebra or Hopf algebra.
-/
import Canon.Hopf.Dual
import Mathlib.RingTheory.Bialgebra.TensorProduct
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Laws of the dual Hopf algebra

For a finite free algebra, bialgebra or Hopf algebra `H` over `R`, the maps `Hopf.Dual.comul`,
`Hopf.Dual.counit` and `Hopf.Dual.antipode` on `Hopf.Dual R H` satisfy the laws of a coalgebra, a
bialgebra and a Hopf algebra. All proofs go through the pairing of `H* ⊗ H*` with `H ⊗ H`.
-/

open TensorProduct Coalgebra

namespace Hopf.Dual

variable (R H : Type*) [CommSemiring R]

section Module

variable [AddCommMonoid H] [Module R H]

variable {R H} in
/-- The underlying linear map of an element of the dual takes the same values. -/
@[simp]
theorem ofConv_apply (f : Dual R H) (x : H) : f.ofConv x = f x := rfl

variable {R H} in
/-- Wrapping a linear form into the dual does not change its values. -/
@[simp]
theorem toConv_apply (φ : H →ₗ[R] R) (x : H) : (WithConv.toConv φ : Dual R H) x = φ x := rfl

variable {R H} in
/-- The linear form underlying an element of the dual takes the same values. -/
@[simp]
theorem linearEquiv_apply (f : Dual R H) (x : H) : linearEquiv R H f x = f x := rfl

variable {R H} in
/-- A linear form, read as an element of the dual, keeps its values. -/
@[simp]
theorem linearEquiv_symm_apply (φ : H →ₗ[R] R) (x : H) : (linearEquiv R H).symm φ x = φ x := rfl

variable {R H} in
/-- Two elements of the dual with the same values are equal. -/
@[ext]
theorem ext {f g : Dual R H} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

variable {R H} in
/-- Sums in the dual are computed pointwise. -/
@[simp]
theorem add_apply (f g : Dual R H) (x : H) : (f + g) x = f x + g x := rfl

variable {R H} in
/-- Scalar multiples in the dual are computed pointwise. -/
@[simp]
theorem smul_apply (c : R) (f : Dual R H) (x : H) : (c • f) x = c * f x := rfl

variable {R H} in
/-- The zero of the dual is the zero form. -/
@[simp]
theorem zero_apply (x : H) : (0 : Dual R H) x = 0 := rfl

/-- The pairing of `H* ⊗ H*` with `H ⊗ H` on pure tensors: `⟨f ⊗ g, x ⊗ y⟩ = f x * g y`. -/
@[simp]
theorem dualDistrib_tmul (f g : Dual R H) (x y : H) :
    dualDistrib R H (f ⊗ₜ g) (x ⊗ₜ y) = f x * g y := rfl

/-- The isomorphism `H* ⊗ H* ≃ (H ⊗ H)*` of a finite free module is the canonical pairing. -/
theorem dualDistribEquiv_apply [Module.Free R H] [Module.Finite R H]
    (t : Dual R H ⊗[R] Dual R H) : dualDistribEquiv R H t = dualDistrib R H t := rfl

/-- For a finite free module the pairing of `H* ⊗ H*` with `H ⊗ H` is non-degenerate on the
left. -/
theorem dualDistrib_injective [Module.Free R H] [Module.Finite R H] :
    Function.Injective (dualDistrib R H) :=
  fun _ _ h => (dualDistribEquiv R H).injective h

variable {R H} in
/-- Two elements of `H* ⊗ H*` that pair equally with all pure tensors are equal. -/
theorem tensor_ext [Module.Free R H] [Module.Finite R H] {s t : Dual R H ⊗[R] Dual R H}
    (h : ∀ x y, dualDistrib R H s (x ⊗ₜ y) = dualDistrib R H t (x ⊗ₜ y)) : s = t :=
  dualDistrib_injective R H (TensorProduct.ext' h)

/-- The pairing of `(H* ⊗ H*) ⊗ H*` with `(H ⊗ H) ⊗ H`:
`⟨(f ⊗ g) ⊗ h, (x ⊗ y) ⊗ z⟩ = f x * g y * h z`. -/
def dualDistrib₃ :
    (Dual R H ⊗[R] Dual R H) ⊗[R] Dual R H →ₗ[R] Module.Dual R ((H ⊗[R] H) ⊗[R] H) :=
  TensorProduct.dualDistrib R (H ⊗[R] H) H ∘ₗ
    TensorProduct.map (dualDistrib R H) (linearEquiv R H).toLinearMap

/-- The triple pairing on pure tensors. -/
@[simp]
theorem dualDistrib₃_tmul (s : Dual R H ⊗[R] Dual R H) (h : Dual R H) (u : H ⊗[R] H) (z : H) :
    dualDistrib₃ R H (s ⊗ₜ h) (u ⊗ₜ z) = dualDistrib R H s u * h z := rfl

/-- For a finite free module the triple pairing is non-degenerate on the left. -/
theorem dualDistrib₃_injective [Module.Free R H] [Module.Finite R H] :
    Function.Injective (dualDistrib₃ R H) := by
  have h : dualDistrib₃ R H =
      ((TensorProduct.congr (dualDistribEquiv R H) (linearEquiv R H)) ≪≫ₗ
        TensorProduct.dualDistribEquiv R (H ⊗[R] H) H).toLinearMap := by
    ext s h u z
    rfl
  rw [h]
  exact LinearEquiv.injective _

variable {R H} in
/-- Two elements of `(H* ⊗ H*) ⊗ H*` that pair equally with all pure tensors are equal. -/
theorem tensor₃_ext [Module.Free R H] [Module.Finite R H]
    {s t : (Dual R H ⊗[R] Dual R H) ⊗[R] Dual R H}
    (h : ∀ x y z, dualDistrib₃ R H s ((x ⊗ₜ y) ⊗ₜ z) = dualDistrib₃ R H t ((x ⊗ₜ y) ⊗ₜ z)) :
    s = t :=
  dualDistrib₃_injective R H (TensorProduct.ext_threefold h)

/-- Pairing the flip of `t` with `x ⊗ y` is pairing `t` with `y ⊗ x`. -/
theorem dualDistrib_comm_tmul (t : Dual R H ⊗[R] Dual R H) (x y : H) :
    dualDistrib R H (TensorProduct.comm R (Dual R H) (Dual R H) t) (x ⊗ₜ y) =
      dualDistrib R H t (y ⊗ₜ x) := by
  induction t with
  | zero => simp
  | tmul a b => simp [mul_comm]
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]

end Module

section Ring

variable {R H : Type*} [CommRing R] [AddCommMonoid H] [Module R H]

/-- Negation in the dual is computed pointwise. -/
@[simp]
theorem neg_apply (f : Dual R H) (x : H) : (-f) x = -f x := rfl

/-- Differences in the dual are computed pointwise. -/
@[simp]
theorem sub_apply (f g : Dual R H) (x : H) : (f - g) x = f x - g x := rfl

end Ring

section Algebra

variable [Semiring H] [Algebra R H]

/-- The counit of the dual is evaluation at `1`. -/
@[simp]
theorem counit_apply (f : Dual R H) : counit R H f = f 1 := rfl

/-- The triple pairing after reassociating `a ⊗ (b ⊗ c)`. -/
theorem dualDistrib₃_assoc_symm_tmul (a : Dual R H) (u : Dual R H ⊗[R] Dual R H) (x y z : H) :
    dualDistrib₃ R H ((TensorProduct.assoc R (Dual R H) (Dual R H) (Dual R H)).symm (a ⊗ₜ u))
      ((x ⊗ₜ y) ⊗ₜ z) = a x * dualDistrib R H u (y ⊗ₜ z) := by
  induction u with
  | zero => simp
  | tmul b c => simp [mul_assoc]
  | add s t hs ht => simp only [tmul_add, map_add, LinearMap.add_apply, hs, ht, mul_add]

/-- Contracting the first leg of `t` with the counit, and evaluating at `x`, is pairing `t`
with `1 ⊗ x`. -/
theorem lid_rTensor_counit_apply (t : Dual R H ⊗[R] Dual R H) (x : H) :
    TensorProduct.lid R (Dual R H) ((counit R H).rTensor (Dual R H) t) x =
      dualDistrib R H t (1 ⊗ₜ x) := by
  induction t with
  | zero => simp
  | tmul a b => simp
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, add_apply, hs, ht]

/-- Contracting the second leg of `t` with the counit, and evaluating at `x`, is pairing `t`
with `x ⊗ 1`. -/
theorem rid_lTensor_counit_apply (t : Dual R H ⊗[R] Dual R H) (x : H) :
    TensorProduct.rid R (Dual R H) ((counit R H).lTensor (Dual R H) t) x =
      dualDistrib R H t (x ⊗ₜ 1) := by
  induction t with
  | zero => simp
  | tmul a b => simp [mul_comm]
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, add_apply, hs, ht]

variable [Module.Free R H] [Module.Finite R H]

/-- The coproduct of the dual is the transpose of the product: `⟨Δ f, u⟩ = f (μ u)` for every
`u` in `H ⊗ H`, where `μ` is the multiplication of `H`. -/
theorem dualDistrib_comul (f : Dual R H) (u : H ⊗[R] H) :
    dualDistrib R H (comul R H f) u = f (LinearMap.mul' R H u) := by
  rw [← dualDistribEquiv_apply, comul]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.apply_symm_apply]
  rfl

/-- The coproduct of the dual on pure tensors: `⟨Δ f, x ⊗ y⟩ = f (x * y)`. -/
@[simp]
theorem dualDistrib_comul_tmul (f : Dual R H) (x y : H) :
    dualDistrib R H (comul R H f) (x ⊗ₜ y) = f (x * y) := by
  rw [dualDistrib_comul, LinearMap.mul'_apply]

/-- The coproduct of the dual is characterised by `⟨Δ f, x ⊗ y⟩ = f (x * y)`. -/
theorem comul_eq_iff (f : Dual R H) (t : Dual R H ⊗[R] Dual R H) :
    comul R H f = t ↔ ∀ x y, dualDistrib R H t (x ⊗ₜ y) = f (x * y) := by
  constructor
  · rintro rfl x y
    exact dualDistrib_comul_tmul R H f x y
  · intro h
    exact tensor_ext fun x y => by rw [dualDistrib_comul_tmul, h]

/-- Pairing `(Δ ⊗ id) t` with `(x ⊗ y) ⊗ z` is pairing `t` with `(x * y) ⊗ z`. -/
theorem dualDistrib₃_rTensor_comul (t : Dual R H ⊗[R] Dual R H) (x y z : H) :
    dualDistrib₃ R H ((comul R H).rTensor (Dual R H) t) ((x ⊗ₜ y) ⊗ₜ z) =
      dualDistrib R H t ((x * y) ⊗ₜ z) := by
  induction t with
  | zero => simp
  | tmul a b => simp
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]

/-- Pairing `(id ⊗ Δ) t`, reassociated, with `(x ⊗ y) ⊗ z` is pairing `t` with `x ⊗ (y * z)`. -/
theorem dualDistrib₃_assoc_symm_lTensor_comul (t : Dual R H ⊗[R] Dual R H) (x y z : H) :
    dualDistrib₃ R H ((TensorProduct.assoc R (Dual R H) (Dual R H) (Dual R H)).symm
      ((comul R H).lTensor (Dual R H) t)) ((x ⊗ₜ y) ⊗ₜ z) =
      dualDistrib R H t (x ⊗ₜ (y * z)) := by
  induction t with
  | zero => simp
  | tmul a b => simp [dualDistrib₃_assoc_symm_tmul]
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]

/-- The coproduct of the dual of a finite free algebra is coassociative. -/
theorem comul_coassoc :
    (TensorProduct.assoc R (Dual R H) (Dual R H) (Dual R H)).toLinearMap ∘ₗ
        (comul R H).rTensor (Dual R H) ∘ₗ comul R H =
      (comul R H).lTensor (Dual R H) ∘ₗ comul R H := by
  refine LinearMap.ext fun f => ?_
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
  rw [← LinearEquiv.eq_symm_apply]
  refine tensor₃_ext fun x y z => ?_
  rw [dualDistrib₃_rTensor_comul, dualDistrib₃_assoc_symm_lTensor_comul,
    dualDistrib_comul_tmul, dualDistrib_comul_tmul, mul_assoc]

/-- Left counit law for the dual of a finite free algebra. -/
theorem rTensor_counit_comp_comul :
    (counit R H).rTensor (Dual R H) ∘ₗ comul R H = TensorProduct.mk R R (Dual R H) 1 := by
  refine LinearMap.ext fun f => ?_
  apply (TensorProduct.lid R (Dual R H)).injective
  refine ext fun x => ?_
  simp [lid_rTensor_counit_apply]

/-- Right counit law for the dual of a finite free algebra. -/
theorem lTensor_counit_comp_comul :
    (counit R H).lTensor (Dual R H) ∘ₗ comul R H = (TensorProduct.mk R (Dual R H) R).flip 1 := by
  refine LinearMap.ext fun f => ?_
  apply (TensorProduct.rid R (Dual R H)).injective
  refine ext fun x => ?_
  simp [rid_lTensor_counit_apply]

/-- Left counit law for the dual, on elements: `∑ ε f₁ • f₂ = f`. -/
theorem lid_rTensor_counit_comul (f : Dual R H) :
    TensorProduct.lid R (Dual R H) ((counit R H).rTensor (Dual R H) (comul R H f)) = f := by
  have h := congrArg (fun φ => TensorProduct.lid R (Dual R H) (φ f))
    (rTensor_counit_comp_comul R H)
  simpa using h

/-- Right counit law for the dual, on elements: `∑ ε f₂ • f₁ = f`. -/
theorem rid_lTensor_counit_comul (f : Dual R H) :
    TensorProduct.rid R (Dual R H) ((counit R H).lTensor (Dual R H) (comul R H f)) = f := by
  have h := congrArg (fun φ => TensorProduct.rid R (Dual R H) (φ f))
    (lTensor_counit_comp_comul R H)
  simpa using h

end Algebra

section Coalgebra

variable [AddCommMonoid H] [Module R H] [Coalgebra R H]

variable {R H} in
/-- The product of the dual is convolution: `(f * g) x = ∑ f x₁ * g x₂` for any way of writing
`Δ x = ∑ x₁ ⊗ x₂`. -/
theorem mul_apply {ι : Type*} (f g : Dual R H) {x : H} (s : Finset ι) (a b : ι → H)
    (hx : Coalgebra.comul (R := R) x = ∑ i ∈ s, a i ⊗ₜ[R] b i) :
    (f * g) x = ∑ i ∈ s, f (a i) * g (b i) := by
  have h : (f * g) x =
      LinearMap.mul' R R (TensorProduct.map f.ofConv g.ofConv (Coalgebra.comul (R := R) x)) := rfl
  rw [h, hx, map_sum, map_sum]
  rfl

variable {R H} in
/-- The product of the dual is the transpose of the coproduct of `H`:
`(f * g) x = ⟨f ⊗ g, Δ x⟩`. -/
theorem mul_apply_eq_dualDistrib (f g : Dual R H) (x : H) :
    (f * g) x = dualDistrib R H (f ⊗ₜ g) (Coalgebra.comul x) := by
  have h : (f * g) x =
      LinearMap.mul' R R (TensorProduct.map f.ofConv g.ofConv (Coalgebra.comul (R := R) x)) := rfl
  rw [h]
  generalize Coalgebra.comul (R := R) x = u
  induction u with
  | zero => simp
  | tmul a b => rfl
  | add s t hs ht => simp only [map_add, hs, ht]

variable {R H} in
/-- The unit of the dual is the counit of `H`. -/
@[simp]
theorem one_apply (x : H) : (1 : Dual R H) x = Coalgebra.counit (R := R) x := rfl

end Coalgebra

section Bialgebra

variable [Semiring H] [Bialgebra R H]

/-- The counit of the dual sends the unit to `1`. -/
theorem counit_one : counit R H 1 = 1 := by
  simp

/-- The counit of the dual is multiplicative. -/
theorem counit_mul (f g : Dual R H) : counit R H (f * g) = counit R H f * counit R H g := by
  have h : (f * g) (1 : H) =
      LinearMap.mul' R R (TensorProduct.map f.ofConv g.ofConv (Coalgebra.comul (R := R) 1)) := rfl
  rw [counit_apply, h, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  simp

/-- The pairing of a product in `H* ⊗ H*` with `x ⊗ y`, computed from any way of writing
`Δ x = ∑ x₁ ⊗ x₂` and `Δ y = ∑ y₁ ⊗ y₂`: it is `∑ ⟨s, x₁ ⊗ y₁⟩ * ⟨t, x₂ ⊗ y₂⟩`. -/
theorem dualDistrib_mul {ι κ : Type*} (s t : Dual R H ⊗[R] Dual R H) {x y : H}
    (I : Finset ι) (x₁ x₂ : ι → H) (hx : Coalgebra.comul (R := R) x = ∑ i ∈ I, x₁ i ⊗ₜ[R] x₂ i)
    (J : Finset κ) (y₁ y₂ : κ → H) (hy : Coalgebra.comul (R := R) y = ∑ j ∈ J, y₁ j ⊗ₜ[R] y₂ j) :
    dualDistrib R H (s * t) (x ⊗ₜ y) =
      ∑ i ∈ I, ∑ j ∈ J,
        dualDistrib R H s (x₁ i ⊗ₜ y₁ j) * dualDistrib R H t (x₂ i ⊗ₜ y₂ j) := by
  induction s with
  | zero => simp
  | add s₁ s₂ h₁ h₂ =>
    simp only [add_mul, map_add, LinearMap.add_apply, h₁, h₂, Finset.sum_add_distrib]
  | tmul a b =>
    induction t with
    | zero => simp
    | add t₁ t₂ h₁ h₂ =>
      simp only [mul_add, map_add, LinearMap.add_apply, h₁, h₂, Finset.sum_add_distrib]
    | tmul c d =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, dualDistrib_tmul, mul_apply a c I x₁ x₂ hx,
        mul_apply b d J y₁ y₂ hy, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [dualDistrib_tmul]
      ring

variable [Module.Free R H] [Module.Finite R H]

/-- The coproduct of the dual sends the unit to `1`. -/
theorem comul_one : comul R H 1 = 1 := by
  rw [comul_eq_iff, Algebra.TensorProduct.one_def]
  intro x y
  simp

/-- The coproduct of the dual is multiplicative. -/
theorem comul_mul (f g : Dual R H) : comul R H (f * g) = comul R H f * comul R H g := by
  rw [comul_eq_iff]
  intro x y
  have hxy : Coalgebra.comul (R := R) (x * y) =
      ∑ p ∈ (ℛ R x).index ×ˢ (ℛ R y).index,
        ((ℛ R x).left p.1 * (ℛ R y).left p.2) ⊗ₜ[R] ((ℛ R x).right p.1 * (ℛ R y).right p.2) := by
    rw [Bialgebra.comul_mul, ← (ℛ R x).eq, ← (ℛ R y).eq, Finset.sum_mul_sum, Finset.sum_product]
    simp only [Algebra.TensorProduct.tmul_mul_tmul]
  rw [dualDistrib_mul R H _ _ _ _ _ (ℛ R x).eq.symm _ _ _ (ℛ R y).eq.symm,
    mul_apply f g _ _ _ hxy, Finset.sum_product]
  simp

end Bialgebra

section HopfAlgebra

variable [Semiring H] [HopfAlgebra R H]

/-- The antipode of the dual is the transpose of the antipode `S` of `H`: `(S f) x = f (S x)`. -/
@[simp]
theorem antipode_apply (f : Dual R H) (x : H) :
    antipode R H f x = f (HopfAlgebra.antipode R x) := rfl

/-- Applying the antipode of the dual to the first leg of `t` and multiplying, then evaluating
at `x`, is `∑ ⟨t, S x₁ ⊗ x₂⟩`. -/
theorem mul_rTensor_antipode_apply {ι : Type*} (t : Dual R H ⊗[R] Dual R H) {x : H}
    (I : Finset ι) (x₁ x₂ : ι → H) (hx : Coalgebra.comul (R := R) x = ∑ i ∈ I, x₁ i ⊗ₜ[R] x₂ i) :
    LinearMap.mul' R (Dual R H) ((antipode R H).rTensor (Dual R H) t) x =
      ∑ i ∈ I, dualDistrib R H t (HopfAlgebra.antipode R (x₁ i) ⊗ₜ x₂ i) := by
  induction t with
  | zero => simp
  | add s t hs ht =>
    simp only [map_add, LinearMap.add_apply, add_apply, hs, ht, Finset.sum_add_distrib]
  | tmul a b => simp [mul_apply _ _ I x₁ x₂ hx]

/-- Applying the antipode of the dual to the second leg of `t` and multiplying, then evaluating
at `x`, is `∑ ⟨t, x₁ ⊗ S x₂⟩`. -/
theorem mul_lTensor_antipode_apply {ι : Type*} (t : Dual R H ⊗[R] Dual R H) {x : H}
    (I : Finset ι) (x₁ x₂ : ι → H) (hx : Coalgebra.comul (R := R) x = ∑ i ∈ I, x₁ i ⊗ₜ[R] x₂ i) :
    LinearMap.mul' R (Dual R H) ((antipode R H).lTensor (Dual R H) t) x =
      ∑ i ∈ I, dualDistrib R H t (x₁ i ⊗ₜ HopfAlgebra.antipode R (x₂ i)) := by
  induction t with
  | zero => simp
  | add s t hs ht =>
    simp only [map_add, LinearMap.add_apply, add_apply, hs, ht, Finset.sum_add_distrib]
  | tmul a b => simp [mul_apply _ _ I x₁ x₂ hx]

variable [Module.Free R H] [Module.Finite R H]

/-- First antipode law for the dual of a finite free Hopf algebra: `∑ S f₁ * f₂ = f 1 • 1`. -/
theorem mul_antipode_rTensor_comul :
    LinearMap.mul' R (Dual R H) ∘ₗ (antipode R H).rTensor (Dual R H) ∘ₗ comul R H =
      Algebra.linearMap R (Dual R H) ∘ₗ counit R H := by
  refine LinearMap.ext fun f => ext fun x => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Algebra.linearMap_apply, counit_apply,
    Algebra.algebraMap_eq_smul_one, smul_apply, one_apply]
  rw [mul_rTensor_antipode_apply R H _ _ _ _ (ℛ R x).eq.symm]
  simp only [dualDistrib_comul_tmul, ← map_sum]
  rw [HopfAlgebra.sum_antipode_mul_eq_smul, map_smul, smul_eq_mul, mul_comm]

/-- Second antipode law for the dual of a finite free Hopf algebra: `∑ f₁ * S f₂ = f 1 • 1`. -/
theorem mul_antipode_lTensor_comul :
    LinearMap.mul' R (Dual R H) ∘ₗ (antipode R H).lTensor (Dual R H) ∘ₗ comul R H =
      Algebra.linearMap R (Dual R H) ∘ₗ counit R H := by
  refine LinearMap.ext fun f => ext fun x => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Algebra.linearMap_apply, counit_apply,
    Algebra.algebraMap_eq_smul_one, smul_apply, one_apply]
  rw [mul_lTensor_antipode_apply R H _ _ _ _ (ℛ R x).eq.symm]
  simp only [dualDistrib_comul_tmul, ← map_sum]
  rw [HopfAlgebra.sum_mul_antipode_eq_smul, map_smul, smul_eq_mul, mul_comm]

end HopfAlgebra

end Hopf.Dual
