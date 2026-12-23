/-
The coproduct, counit and antipode of the Drinfeld double of a finite free Hopf algebra with
invertible antipode, on the tensor product of the linear forms and the algebra, and their laws.
-/
import Canon.Lemmas.Hopf.DoubleProduct
import Canon.Hopf.DualHopfAlgebra
import Mathlib.RingTheory.Coalgebra.TensorProduct

/-!
# The Hopf algebra structure of the Drinfeld double

Let `H` be a Hopf algebra over a commutative semiring `k` that is finite and free as a module
and whose antipode `S` has an inverse `T` (a linear map with `T ∘ S = id = S ∘ T`), and let
`H⋆ = Hopf.Dual k H` be its dual Hopf algebra. `Canon.Lemmas.Hopf.DoubleProduct` constructs the
product `Hopf.doubleMul` of the Drinfeld double on `H⋆ ⊗ H`. This file adds the coproduct, the
counit and the antipode,

`Δ (f ⊗ h) = ∑ (f₂ ⊗ h₁) ⊗ (f₁ ⊗ h₂)`, `ε (f ⊗ h) = f 1 * ε h`,
`S (f ⊗ h) = (1 ⊗ S h) (f ∘ T ⊗ 1)`,

and proves the laws of a Hopf algebra for them. Everything is stated on the module `H⋆ ⊗ H`
with linear maps, so that no algebra structure on `H⋆ ⊗ H` has to be chosen.

## Main definitions

* `Hopf.copCoalgebra`: the co-opposite of a coalgebra.
* `Hopf.doubleComul`, `Hopf.doubleCounit`, `Hopf.doubleAntipode`: the coproduct, the counit and
  the antipode of the Drinfeld double.

## Main results

* `Hopf.sum_antipodeInv_mul`, `Hopf.sum_mul_antipodeInv`: `∑ T x₂ * x₁ = ε x = ∑ x₂ * T x₁`.
* `Hopf.comul_translate`: the coproduct of a two-sided translate of a linear form.
* `Hopf.doubleComul_coassoc`, `Hopf.rTensor_doubleCounit_comp_doubleComul`,
  `Hopf.lTensor_doubleCounit_comp_doubleComul`: the laws of a coalgebra: as a coalgebra, the
  double is the tensor product of the co-opposite of `H⋆` with `H`.
* `Hopf.doubleCounit_doubleMul`, `Hopf.doubleComul_doubleMul`: the counit and the coproduct are
  multiplicative; the product on `(H⋆ ⊗ H) ⊗ (H⋆ ⊗ H)` is the componentwise one,
  `TensorProduct.map₂` of the product with itself.
* `Hopf.lift_doubleMul_rTensor_doubleAntipode_doubleComul`,
  `Hopf.lift_doubleMul_lTensor_doubleAntipode_doubleComul`: the antipode identities
  `∑ S s₁ * s₂ = ε s = ∑ s₁ * S s₂`.

## Implementation notes

The multiplicativity of the coproduct is proved in the convolution algebra of linear maps from
`H` to the endomorphisms of `(H⋆ ⊗ H) ⊗ (H⋆ ⊗ H)`. The action of `h` on `H⋆ ⊗ H` is the
convolution product of three commuting actions of the algebra `H`: right translation of the
forms, left multiplication on `H`, and left translation of the forms by `T`. The coproduct
intertwines each of them with an action on `(H⋆ ⊗ H) ⊗ (H⋆ ⊗ H)`, and the two actions that are
left over cancel on its range, because `∑ h₂ * T h₁ = ε h`.
-/

open Coalgebra HopfAlgebra TensorProduct

noncomputable section

namespace Hopf

section InverseAntipode

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H] {T : H →ₗ[k] H}

/-- For an inverse `T` of the antipode and `Δ x = ∑ aᵢ ⊗ bᵢ`: `∑ T bᵢ * aᵢ = ε x`. -/
theorem sum_antipodeInv_mul (hT : ∀ x, T (antipode k x) = x) (hT' : ∀ x, antipode k (T x) = x)
    {ι : Type*} {x : H} (s : Finset ι) (a b : ι → H)
    (hx : ∑ i ∈ s, a i ⊗ₜ[k] b i = comul x) :
    ∑ i ∈ s, T (b i) * a i = algebraMap k H (counit x) := by
  have h1 : ∑ i ∈ s, antipode k (a i) * b i = algebraMap k H (counit x) := by
    have := congr($(mul_antipode_rTensor_comul (R := k) (A := H)) x)
    simpa [← hx] using this
  have h2 := congr(T $h1)
  simpa [antipodeInv_mul hT hT', hT, Algebra.algebraMap_eq_smul_one, antipodeInv_one hT]
    using h2

/-- For an inverse `T` of the antipode and `Δ x = ∑ aᵢ ⊗ bᵢ`: `∑ bᵢ * T aᵢ = ε x`. -/
theorem sum_mul_antipodeInv (hT : ∀ x, T (antipode k x) = x) (hT' : ∀ x, antipode k (T x) = x)
    {ι : Type*} {x : H} (s : Finset ι) (a b : ι → H)
    (hx : ∑ i ∈ s, a i ⊗ₜ[k] b i = comul x) :
    ∑ i ∈ s, b i * T (a i) = algebraMap k H (counit x) := by
  have h1 : ∑ i ∈ s, a i * antipode k (b i) = algebraMap k H (counit x) := by
    have := congr($(mul_antipode_lTensor_comul (R := k) (A := H)) x)
    simpa [← hx] using this
  have h2 := congr(T $h1)
  simpa [antipodeInv_mul hT hT', hT, Algebra.algebraMap_eq_smul_one, antipodeInv_one hT]
    using h2

end InverseAntipode

section Cop

variable (R A : Type*) [CommSemiring R] [AddCommMonoid A] [Module R A]

/-- `a ⊗ (b ⊗ c) ↦ c ⊗ (b ⊗ a)`. -/
private def reverse₃ : A ⊗[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
    ((TensorProduct.comm R A A).toLinearMap.rTensor A) ∘ₗ
    (TensorProduct.comm R A (A ⊗[R] A)).toLinearMap

variable [Coalgebra R A]

/-- The co-opposite coalgebra: the coproduct with its two legs exchanged, and the same
counit. -/
@[instance_reducible]
def copCoalgebra : Coalgebra R A where
  comul := (TensorProduct.comm R A A).toLinearMap ∘ₗ comul
  counit := counit
  coassoc := by
    have h1 : (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
        ((TensorProduct.comm R A A).toLinearMap ∘ₗ comul).rTensor A ∘ₗ
          (TensorProduct.comm R A A).toLinearMap = reverse₃ R A ∘ₗ comul.lTensor A := by
      ext a b
      simp only [TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
        LinearMap.coe_restrictScalars, LinearMap.comp_apply, LinearEquiv.coe_coe,
        TensorProduct.comm_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
      induction comul (R := R) b with
      | zero => simp
      | add x y hx hy => simp only [map_add, add_tmul, tmul_add, hx, hy]
      | tmul x y => rfl
    have h2 : ((TensorProduct.comm R A A).toLinearMap ∘ₗ comul).lTensor A ∘ₗ
        (TensorProduct.comm R A A).toLinearMap =
          reverse₃ R A ∘ₗ (TensorProduct.assoc R A A A).toLinearMap ∘ₗ comul.rTensor A := by
      ext a b
      simp only [TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
        LinearMap.coe_restrictScalars, LinearMap.comp_apply, LinearEquiv.coe_coe,
        TensorProduct.comm_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
      induction comul (R := R) a with
      | zero => simp
      | add x y hx hy => simp only [map_add, add_tmul, tmul_add, hx, hy]
      | tmul x y => rfl
    have h1' := congr($h1 ∘ₗ comul)
    have h2' := congr($h2 ∘ₗ comul)
    simp only [LinearMap.comp_assoc] at h1' h2'
    rw [h1', h2', Coalgebra.coassoc]
  rTensor_counit_comp_comul := by
    have h : (counit (R := R) (A := A)).rTensor A ∘ₗ (TensorProduct.comm R A A).toLinearMap =
        (TensorProduct.comm R A R).toLinearMap ∘ₗ counit.lTensor A := by
      ext a b
      simp
    rw [← LinearMap.comp_assoc, h, LinearMap.comp_assoc, Coalgebra.lTensor_counit_comp_comul]
    ext a
    simp
  lTensor_counit_comp_comul := by
    have h : (counit (R := R) (A := A)).lTensor A ∘ₗ (TensorProduct.comm R A A).toLinearMap =
        (TensorProduct.comm R R A).toLinearMap ∘ₗ counit.rTensor A := by
      ext a b
      simp
    rw [← LinearMap.comp_assoc, h, LinearMap.comp_assoc, Coalgebra.rTensor_counit_comp_comul]
    ext a
    simp

end Cop

section Intertwine

variable {k C M N : Type*} [CommSemiring k] [AddCommMonoid C] [Module k C] [Coalgebra k C]
  [AddCommMonoid M] [Module k M] [AddCommMonoid N] [Module k N]

/-- If a linear map intertwines two pairs of families of endomorphisms parametrised by a
coalgebra, it intertwines their convolution products. -/
theorem intertwine_convMul (Δ' : M →ₗ[k] N) {F F' : WithConv (C →ₗ[k] Module.End k M)}
    {G G' : WithConv (C →ₗ[k] Module.End k N)}
    (h : ∀ c t, Δ' (F c t) = G c (Δ' t)) (h' : ∀ c t, Δ' (F' c t) = G' c (Δ' t)) (c : C) (t : M) :
    Δ' ((F * F') c t) = (G * G') c (Δ' t) := by
  rw [(ℛ k c).convMul_apply, (ℛ k c).convMul_apply]
  simp [LinearMap.sum_apply, map_sum, h, h']

/-- On the range of a linear map `Δ'`, a convolution product only depends on the values of its
second factor on that range. -/
theorem convMul_apply_congr (Δ' : M →ₗ[k] N) (X : WithConv (C →ₗ[k] Module.End k N))
    {Y Y' : WithConv (C →ₗ[k] Module.End k N)}
    (h : ∀ c t, Y c (Δ' t) = Y' c (Δ' t)) (c : C) (t : M) :
    (X * Y) c (Δ' t) = (X * Y') c (Δ' t) := by
  rw [(ℛ k c).convMul_apply, (ℛ k c).convMul_apply]
  simp [LinearMap.sum_apply, h]

/-- A family of endomorphisms that acts on the range of a linear map `Δ'` through the counit,
and commutes with a second family, disappears from their convolution product on that range. -/
theorem convMul_apply_of_commute (Δ' : M →ₗ[k] N)
    {Y Q : WithConv (C →ₗ[k] Module.End k N)}
    (h : ∀ c t, Y c (Δ' t) = counit (R := k) c • Δ' t) (hc : ∀ a b, Commute (Y a) (Q b))
    (c : C) (t : M) :
    (Y * Q) c (Δ' t) = Q c (Δ' t) := by
  rw [(ℛ k c).convMul_apply]
  conv_rhs => rw [← sum_counit_smul (ℛ k c)]
  simp only [LinearMap.sum_apply, (hc _ _).eq, Module.End.mul_apply, h, map_smul, map_sum,
    LinearMap.smul_apply]

/-- An endomorphism that commutes with all members of two families commutes with their
convolution product. -/
theorem commute_convMul_left {F F' : WithConv (C →ₗ[k] Module.End k N)} {Y : Module.End k N}
    (h : ∀ a, Commute (F a) Y) (h' : ∀ a, Commute (F' a) Y) (a : C) :
    Commute ((F * F') a) Y := by
  rw [(ℛ k a).convMul_apply]
  exact Commute.sum_left _ _ _ fun i _ => (h _).mul_left (h' _)

end Intertwine

section DualTranslate

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]

/-- Pairing a tensor of two translated forms: the translations pass to the arguments. -/
theorem dualDistrib_map_translate (c a c' a' : H) (u : Dual k H ⊗[k] Dual k H) (y z : H) :
    Dual.dualDistrib k H (TensorProduct.map (translate k c a) (translate k c' a') u) (y ⊗ₜ z) =
      Dual.dualDistrib k H u ((c * y * a) ⊗ₜ (c' * z * a')) := by
  induction u with
  | zero => simp
  | tmul f g => simp
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]

variable [Module.Free k H] [Module.Finite k H]

/-- The coproduct of a two-sided translate: `Δ (g (c * · * a)) = ∑ g₁ (c * ·) ⊗ g₂ (· * a)`. -/
theorem comul_translate (c a : H) (g : Dual k H) :
    Dual.comul k H (translate k c a g) =
      TensorProduct.map (translate k c 1) (translate k 1 a) (Dual.comul k H g) := by
  rw [Dual.comul_eq_iff]
  intro y z
  rw [dualDistrib_map_translate, Dual.dualDistrib_comul_tmul]
  simp [mul_assoc]

variable {T : H →ₗ[k] H} (hT : ∀ x, T (antipode k x) = x) (hT' : ∀ x, antipode k (T x) = x)

include hT hT' in
/-- For an inverse `T` of the antipode and `Δ c = ∑ aᵢ ⊗ bᵢ`, the translations
`∑ g₁ (· * bᵢ) ⊗ g₂ (T aᵢ * ·)` of the coproduct `∑ g₁ ⊗ g₂` of a linear form `g` cancel:
their sum is `ε c • Δ g`. -/
theorem sum_map_translate_comul (g : Dual k H) {ι : Type*} {c : H} (s : Finset ι)
    (a b : ι → H) (hc : ∑ i ∈ s, a i ⊗ₜ[k] b i = comul c) :
    ∑ i ∈ s, TensorProduct.map (translate k 1 (b i)) (translate k (T (a i)) 1)
      (Dual.comul k H g) = counit (R := k) c • Dual.comul k H g := by
  refine Dual.tensor_ext fun y z => ?_
  simp only [map_sum, LinearMap.sum_apply, dualDistrib_map_translate, map_smul,
    LinearMap.smul_apply, Dual.dualDistrib_comul_tmul, one_mul, mul_one]
  have h1 : ∀ i ∈ s, g (y * b i * (T (a i) * z)) = g (LinearMap.mulLeft k y
      (LinearMap.mulRight k z (b i * T (a i)))) := fun i _ => by simp [mul_assoc]
  rw [Finset.sum_congr rfl h1, ← map_sum, ← map_sum, ← map_sum,
    sum_mul_antipodeInv hT hT' s a b hc]
  simp [Algebra.algebraMap_eq_smul_one]

end DualTranslate

section Counit

variable (k H : Type*) [CommSemiring k] [Semiring H] [HopfAlgebra k H]

/-- The counit of the Drinfeld double on `H⋆ ⊗ H`: `ε (f ⊗ h) = f 1 * ε h`. -/
def doubleCounit : Dual k H ⊗[k] H →ₗ[k] k :=
  (TensorProduct.lid k k).toLinearMap ∘ₗ TensorProduct.map (Dual.counit k H) counit

/-- The counit of the Drinfeld double on a pure tensor. -/
theorem doubleCounit_tmul (f : Dual k H) (h : H) :
    doubleCounit k H (f ⊗ₜ[k] h) = f 1 * counit h := rfl

/-- The counit of the Drinfeld double sends `1 ⊗ 1` to `1`. -/
theorem doubleCounit_one_tmul_one : doubleCounit k H ((1 : Dual k H) ⊗ₜ[k] (1 : H)) = 1 := by
  simp [doubleCounit_tmul]

variable {k H} {T : H →ₗ[k] H} (hT : ∀ x, T (antipode k x) = x)
  (hT' : ∀ x, antipode k (T x) = x)

include hT hT' in
/-- The counit of the Drinfeld double on a product `(1 ⊗ h) (f ⊗ 1)`. -/
theorem doubleCounit_doubleMul_one_tmul_tmul_one (h : H) (f : Dual k H) :
    doubleCounit k H (doubleMul k hT hT' (1 ⊗ₜ[k] h) (f ⊗ₜ[k] 1)) = counit h * f 1 := by
  rw [doubleMul_tmul_tmul' hT hT' 1 f h 1 (ℛ k h).index (ℛ k h).left (ℛ k h).right (ℛ k h).eq
    (fun i => (ℛ k ((ℛ k h).right i)).index) (fun i => (ℛ k ((ℛ k h).right i)).left)
    (fun i => (ℛ k ((ℛ k h).right i)).right) (fun i _ => (ℛ k _).eq)]
  simp only [map_sum, doubleCounit_tmul, one_mul, mul_one, translate_apply]
  have h1 : ∀ i ∈ (ℛ k h).index, ∑ j ∈ (ℛ k ((ℛ k h).right i)).index,
      f (T ((ℛ k ((ℛ k h).right i)).right j) * (ℛ k h).left i) *
        counit (R := k) ((ℛ k ((ℛ k h).right i)).left j) =
      f (T ((ℛ k h).right i) * (ℛ k h).left i) := by
    intro i _
    conv_rhs => rw [← sum_counit_smul (ℛ k ((ℛ k h).right i))]
    simp [map_sum, Finset.sum_mul, mul_comm]
  rw [Finset.sum_congr rfl h1, ← map_sum, sum_antipodeInv_mul hT hT' _ _ _ (ℛ k h).eq]
  simp [Algebra.algebraMap_eq_smul_one]

variable [Module.Free k H] [Module.Finite k H]

/-- The counit of the Drinfeld double is multiplicative. -/
theorem doubleCounit_doubleMul (s t : Dual k H ⊗[k] H) :
    doubleCounit k H (doubleMul k hT hT' s t) = doubleCounit k H s * doubleCounit k H t :=
  doubleLift_doubleMul hT hT' (Bialgebra.counitAlgHom k (Dual k H)) (Bialgebra.counitAlgHom k H)
    (doubleCounit_doubleMul_one_tmul_tmul_one hT hT') s t

end Counit

section Coalgebra

variable (k H : Type*) [CommSemiring k] [Semiring H] [HopfAlgebra k H]
  [Module.Free k H] [Module.Finite k H]

/-- The coproduct of the Drinfeld double on `H⋆ ⊗ H`:
`Δ (f ⊗ h) = ∑ (f₂ ⊗ h₁) ⊗ (f₁ ⊗ h₂)`. -/
def doubleComul : Dual k H ⊗[k] H →ₗ[k] (Dual k H ⊗[k] H) ⊗[k] (Dual k H ⊗[k] H) :=
  (TensorProduct.tensorTensorTensorComm k (Dual k H) (Dual k H) H H).toLinearMap ∘ₗ
    TensorProduct.map
      ((TensorProduct.comm k (Dual k H) (Dual k H)).toLinearMap ∘ₗ Dual.comul k H) comul

/-- The coproduct of the Drinfeld double on a pure tensor. -/
theorem doubleComul_tmul (f : Dual k H) (h : H) :
    doubleComul k H (f ⊗ₜ[k] h) =
      TensorProduct.tensorTensorTensorComm k (Dual k H) (Dual k H) H H
        (TensorProduct.comm k (Dual k H) (Dual k H) (Dual.comul k H f) ⊗ₜ[k] comul h) := rfl

/-- The coalgebra structure of the Drinfeld double on `H⋆ ⊗ H`: the tensor product of the
co-opposite of the coalgebra `H⋆` with the coalgebra `H`. -/
@[instance_reducible]
private def doubleCoalgebra : Coalgebra k (Dual k H ⊗[k] H) :=
  letI := copCoalgebra k (Dual k H)
  TensorProduct.instCoalgebra

private theorem doubleCoalgebra_comul : (doubleCoalgebra k H).comul = doubleComul k H := by
  ext f h
  rfl

private theorem doubleCoalgebra_counit : (doubleCoalgebra k H).counit = doubleCounit k H := by
  ext f h
  simp only [TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
        LinearMap.coe_restrictScalars, doubleCounit_tmul]
  exact mul_comm _ _

/-- The coproduct of the Drinfeld double is coassociative. -/
theorem doubleComul_coassoc :
    (TensorProduct.assoc k _ _ _).toLinearMap ∘ₗ (doubleComul k H).rTensor _ ∘ₗ doubleComul k H =
      (doubleComul k H).lTensor _ ∘ₗ doubleComul k H :=
  (doubleCoalgebra k H).coassoc

/-- The counit of the Drinfeld double is a left counit for its coproduct. -/
theorem rTensor_doubleCounit_comp_doubleComul :
    (doubleCounit k H).rTensor _ ∘ₗ doubleComul k H = (TensorProduct.mk k _ _) 1 := by
  rw [← doubleCoalgebra_counit]
  exact (doubleCoalgebra k H).rTensor_counit_comp_comul

/-- The counit of the Drinfeld double is a right counit for its coproduct. -/
theorem lTensor_doubleCounit_comp_doubleComul :
    (doubleCounit k H).lTensor _ ∘ₗ doubleComul k H = (TensorProduct.mk k _ _).flip 1 := by
  rw [← doubleCoalgebra_counit]
  exact (doubleCoalgebra k H).lTensor_counit_comp_comul

/-- The coproduct of the Drinfeld double sends `1 ⊗ 1` to `(1 ⊗ 1) ⊗ (1 ⊗ 1)`. -/
theorem doubleComul_one_tmul_one :
    doubleComul k H ((1 : Dual k H) ⊗ₜ[k] (1 : H)) =
      ((1 : Dual k H) ⊗ₜ[k] (1 : H)) ⊗ₜ[k] ((1 : Dual k H) ⊗ₜ[k] (1 : H)) := by
  rw [doubleComul_tmul, Dual.comul_one, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
    Algebra.TensorProduct.one_def]
  rfl

end Coalgebra

section ComulMul

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]
  {T : H →ₗ[k] H} (hT : ∀ x, T (antipode k x) = x) (hT' : ∀ x, antipode k (T x) = x)

variable (k H) in
/-- Right translation of the linear forms in `H⋆ ⊗ H`: `a • (g ⊗ x) = g (· * a) ⊗ x`. -/
private def actRight : H →ₐ[k] Module.End k (Dual k H ⊗[k] H) :=
  (Module.End.rTensorAlgHom k (Dual k H) H).comp (rightTranslate k H)

variable (k H) in
/-- Left multiplication on the second factor of `H⋆ ⊗ H`: `b • (g ⊗ x) = g ⊗ b * x`. -/
private def actMul : H →ₐ[k] Module.End k (Dual k H ⊗[k] H) :=
  (Module.End.lTensorAlgHom k H (Dual k H)).comp (Algebra.lmul k H)

/-- Left translation of the linear forms in `H⋆ ⊗ H` by the inverse of the antipode:
`c • (g ⊗ x) = g (T c * ·) ⊗ x`. -/
private def actLeftInv : H →ₐ[k] Module.End k (Dual k H ⊗[k] H) :=
  (Module.End.rTensorAlgHom k (Dual k H) H).comp (leftTranslateInv k hT hT')

private theorem actRight_apply_tmul (a : H) (g : Dual k H) (x : H) :
    actRight k H a (g ⊗ₜ[k] x) = translate k 1 a g ⊗ₜ[k] x := rfl

private theorem actMul_apply_tmul (b : H) (g : Dual k H) (x : H) :
    actMul k H b (g ⊗ₜ[k] x) = g ⊗ₜ[k] (b * x) := rfl

private theorem actLeftInv_apply_tmul (c : H) (g : Dual k H) (x : H) :
    actLeftInv hT hT' c (g ⊗ₜ[k] x) = translate k (T c) 1 g ⊗ₜ[k] x := rfl

private theorem commute_actRight_actMul (a b : H) : Commute (actRight k H a) (actMul k H b) := by
  ext g x
  rfl

private theorem commute_actRight_actLeftInv (a c : H) :
    Commute (actRight k H a) (actLeftInv hT hT' c) := by
  ext g x
  simp only [TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
    LinearMap.coe_restrictScalars, Module.End.mul_apply, actRight_apply_tmul,
    actLeftInv_apply_tmul]
  congr 1
  ext y
  simp [mul_assoc]

/-- The action of `H` on `H⋆ ⊗ H` is the convolution product of the three commuting actions. -/
private theorem doubleRight_eq_convMul :
    WithConv.toConv (doubleRight k hT hT').toLinearMap =
      WithConv.toConv (actRight k H).toLinearMap *
        (WithConv.toConv (actMul k H).toLinearMap *
          WithConv.toConv (actLeftInv hT hT').toLinearMap) := by
  ext h : 2
  rw [(ℛ k h).convMul_apply,
    Finset.sum_congr rfl fun i _ => by rw [(ℛ k ((ℛ k h).right i)).convMul_apply]]
  simp only [AlgHom.toLinearMap_apply]
  ext g x
  simp only [TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
    LinearMap.coe_restrictScalars]
  rw [← doubleMul_one_tmul, doubleMul_tmul_tmul' hT hT' 1 g h x (ℛ k h).index (ℛ k h).left
    (ℛ k h).right (ℛ k h).eq (fun i => (ℛ k ((ℛ k h).right i)).index)
    (fun i => (ℛ k ((ℛ k h).right i)).left) (fun i => (ℛ k ((ℛ k h).right i)).right)
    (fun i _ => (ℛ k _).eq)]
  simp only [LinearMap.sum_apply, Finset.mul_sum, Module.End.mul_apply, actLeftInv_apply_tmul,
    actMul_apply_tmul, actRight_apply_tmul, one_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ext y
  simp [mul_assoc]

omit [HopfAlgebra k H] in
/-- Naturality of the shuffle `(p ⊗ q) ⊗ (x ⊗ y) ↦ (q ⊗ x) ⊗ (p ⊗ y)`. -/
private theorem shuffle_comm_map [Module k H] (φ ψ : Module.End k (Dual k H))
    (l r : Module.End k H) (u : Dual k H ⊗[k] Dual k H) (v : H ⊗[k] H) :
    TensorProduct.tensorTensorTensorComm k (Dual k H) (Dual k H) H H
        (TensorProduct.comm k _ _ (TensorProduct.map φ ψ u) ⊗ₜ[k] TensorProduct.map l r v) =
      TensorProduct.map (TensorProduct.map ψ l) (TensorProduct.map φ r)
        (TensorProduct.tensorTensorTensorComm k (Dual k H) (Dual k H) H H
          (TensorProduct.comm k _ _ u ⊗ₜ[k] v)) := by
  induction u with
  | zero => simp
  | add u u' hu hu' => simp only [map_add, add_tmul, hu, hu']
  | tmul p q =>
    induction v with
    | zero => simp
    | add v v' hv hv' => simp only [map_add, tmul_add, hv, hv']
    | tmul x y => rfl

private theorem translate_one_one : translate k (1 : H) 1 = LinearMap.id := by
  ext f y
  simp

variable [Module.Free k H] [Module.Finite k H]

private theorem doubleComul_actRight (a : H) (t : Dual k H ⊗[k] H) :
    doubleComul k H (actRight k H a t) = (actRight k H a).rTensor _ (doubleComul k H t) := by
  induction t with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul g x =>
    rw [actRight_apply_tmul, doubleComul_tmul, comul_translate, doubleComul_tmul]
    have h := shuffle_comm_map (translate k 1 1) (translate k 1 a) LinearMap.id LinearMap.id
      (Dual.comul k H g) (comul x)
    simp only [translate_one_one, TensorProduct.map_id, LinearMap.id_apply] at h
    rw [translate_one_one, h]
    rfl

private theorem doubleComul_actLeftInv (c : H) (t : Dual k H ⊗[k] H) :
    doubleComul k H (actLeftInv hT hT' c t) =
      (actLeftInv hT hT' c).lTensor _ (doubleComul k H t) := by
  induction t with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul g x =>
    rw [actLeftInv_apply_tmul, doubleComul_tmul, comul_translate, doubleComul_tmul]
    have h := shuffle_comm_map (translate k (T c) 1) (translate k 1 1) LinearMap.id LinearMap.id
      (Dual.comul k H g) (comul x)
    simp only [translate_one_one, TensorProduct.map_id, LinearMap.id_apply] at h
    rw [translate_one_one, h]
    rfl

omit [Module.Free k H] [Module.Finite k H] in
private theorem tmul_mul_eq_map (a b : H) (v : H ⊗[k] H) :
    a ⊗ₜ[k] b * v = TensorProduct.map (LinearMap.mulLeft k a) (LinearMap.mulLeft k b) v := by
  induction v with
  | zero => simp
  | add v v' hv hv' => simp only [mul_add, map_add, hv, hv']
  | tmul x y => simp

/-- A family of endomorphisms of `H⋆ ⊗ H` acting on the first factor of
`(H⋆ ⊗ H) ⊗ (H⋆ ⊗ H)`. -/
private def pushFst (F : WithConv (H →ₗ[k] Module.End k (Dual k H ⊗[k] H))) :
    WithConv (H →ₗ[k] Module.End k ((Dual k H ⊗[k] H) ⊗[k] (Dual k H ⊗[k] H))) :=
  WithConv.toConv ((Module.End.rTensorAlgHom k _ _).toLinearMap ∘ₗ F.ofConv)

/-- A family of endomorphisms of `H⋆ ⊗ H` acting on the second factor of
`(H⋆ ⊗ H) ⊗ (H⋆ ⊗ H)`. -/
private def pushSnd (F : WithConv (H →ₗ[k] Module.End k (Dual k H ⊗[k] H))) :
    WithConv (H →ₗ[k] Module.End k ((Dual k H ⊗[k] H) ⊗[k] (Dual k H ⊗[k] H))) :=
  WithConv.toConv ((Module.End.lTensorAlgHom k _ _).toLinearMap ∘ₗ F.ofConv)

omit [Module.Free k H] [Module.Finite k H] in
private theorem pushFst_apply (F : WithConv (H →ₗ[k] Module.End k (Dual k H ⊗[k] H))) (h : H) :
    pushFst F h = (F h).rTensor _ := rfl

omit [Module.Free k H] [Module.Finite k H] in
private theorem pushSnd_apply (F : WithConv (H →ₗ[k] Module.End k (Dual k H ⊗[k] H))) (h : H) :
    pushSnd F h = (F h).lTensor _ := rfl

omit [Module.Free k H] [Module.Finite k H] in
private theorem pushFst_mul (F G : WithConv (H →ₗ[k] Module.End k (Dual k H ⊗[k] H))) :
    pushFst (F * G) = pushFst F * pushFst G := by
  unfold pushFst
  rw [LinearMap.algHom_comp_convMul_distrib]

omit [Module.Free k H] [Module.Finite k H] in
private theorem pushSnd_mul (F G : WithConv (H →ₗ[k] Module.End k (Dual k H ⊗[k] H))) :
    pushSnd (F * G) = pushSnd F * pushSnd G := by
  unfold pushSnd
  rw [LinearMap.algHom_comp_convMul_distrib]

private theorem doubleComul_actMul (b : H) (t : Dual k H ⊗[k] H) :
    doubleComul k H (actMul k H b t) =
      (pushFst (WithConv.toConv (actMul k H).toLinearMap) *
        pushSnd (WithConv.toConv (actMul k H).toLinearMap)) b (doubleComul k H t) := by
  induction t with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul g x =>
    rw [actMul_apply_tmul, doubleComul_tmul, doubleComul_tmul, Bialgebra.comul_mul,
      (ℛ k b).convMul_apply, ← (ℛ k b).eq]
    simp only [Finset.sum_mul, tmul_sum, map_sum, LinearMap.sum_apply, tmul_mul_eq_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := shuffle_comm_map LinearMap.id LinearMap.id (LinearMap.mulLeft k ((ℛ k b).left i))
      (LinearMap.mulLeft k ((ℛ k b).right i)) (Dual.comul k H g) (comul x)
    simp only [TensorProduct.map_id, LinearMap.id_apply] at h
    rw [h, pushFst_apply, pushSnd_apply, Module.End.mul_apply, ← LinearMap.comp_apply,
      LinearMap.rTensor_comp_lTensor]
    rfl

private theorem pushFst_mul_pushSnd_doubleComul (c : H) (t : Dual k H ⊗[k] H) :
    (pushFst (WithConv.toConv (actLeftInv hT hT').toLinearMap) *
        pushSnd (WithConv.toConv (actRight k H).toLinearMap)) c (doubleComul k H t) =
      counit (R := k) c • doubleComul k H t := by
  induction t with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht', smul_add]
  | tmul g x =>
    rw [doubleComul_tmul, (ℛ k c).convMul_apply]
    have h : ∀ i, (pushFst (WithConv.toConv (actLeftInv hT hT').toLinearMap) ((ℛ k c).left i) *
        pushSnd (WithConv.toConv (actRight k H).toLinearMap) ((ℛ k c).right i))
          (TensorProduct.tensorTensorTensorComm k (Dual k H) (Dual k H) H H
            (TensorProduct.comm k (Dual k H) (Dual k H) (Dual.comul k H g) ⊗ₜ[k] comul x)) =
        TensorProduct.tensorTensorTensorComm k (Dual k H) (Dual k H) H H
          (TensorProduct.comm k (Dual k H) (Dual k H)
            (TensorProduct.map (translate k 1 ((ℛ k c).right i))
              (translate k (T ((ℛ k c).left i)) 1) (Dual.comul k H g)) ⊗ₜ[k] comul x) := by
      intro i
      have h := shuffle_comm_map (translate k 1 ((ℛ k c).right i))
        (translate k (T ((ℛ k c).left i)) 1) LinearMap.id LinearMap.id (Dual.comul k H g) (comul x)
      simp only [TensorProduct.map_id, LinearMap.id_apply] at h
      rw [h, pushFst_apply, pushSnd_apply, Module.End.mul_apply, ← LinearMap.comp_apply,
        LinearMap.rTensor_comp_lTensor]
      rfl
    simp only [LinearMap.sum_apply, h]
    rw [← map_sum, ← sum_tmul, ← map_sum, sum_map_translate_comul hT hT' g _ _ _ (ℛ k c).eq,
      map_smul, ← smul_tmul', map_smul]

omit [Module.Free k H] [Module.Finite k H] in
private theorem commute_pushFst_pushSnd
    (F G : WithConv (H →ₗ[k] Module.End k (Dual k H ⊗[k] H))) (x y : H) :
    Commute (pushFst F x) (pushSnd G y) := by
  rw [pushFst_apply, pushSnd_apply]
  change _ * _ = _ * _
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.rTensor_comp_lTensor,
    LinearMap.lTensor_comp_rTensor]

omit [Module.Free k H] [Module.Finite k H] in
private theorem commute_pushSnd_pushSnd
    {F G : WithConv (H →ₗ[k] Module.End k (Dual k H ⊗[k] H))} {x y : H}
    (h : Commute (F x) (G y)) : Commute (pushSnd F x) (pushSnd G y) :=
  h.map (Module.End.lTensorAlgHom k _ _)

/-- The coproduct of the Drinfeld double intertwines the action of `h` on `H⋆ ⊗ H` with the
action of `Δ h` on `(H⋆ ⊗ H) ⊗ (H⋆ ⊗ H)`. -/
private theorem doubleComul_doubleRight (h : H) (t : Dual k H ⊗[k] H) :
    doubleComul k H (doubleRight k hT hT' h t) =
      (pushFst (WithConv.toConv (doubleRight k hT hT').toLinearMap) *
        pushSnd (WithConv.toConv (doubleRight k hT hT').toLinearMap)) h (doubleComul k H t) := by
  have h0 := intertwine_convMul (doubleComul k H)
    (F := WithConv.toConv (actMul k H).toLinearMap)
    (F' := WithConv.toConv (actLeftInv hT hT').toLinearMap)
    (G := pushFst (WithConv.toConv (actMul k H).toLinearMap) *
      pushSnd (WithConv.toConv (actMul k H).toLinearMap))
    (G' := pushSnd (WithConv.toConv (actLeftInv hT hT').toLinearMap))
    doubleComul_actMul (doubleComul_actLeftInv hT hT')
  have h1 := intertwine_convMul (doubleComul k H)
    (F := WithConv.toConv (actRight k H).toLinearMap)
    (G := pushFst (WithConv.toConv (actRight k H).toLinearMap))
    doubleComul_actRight h0 h t
  rw [← doubleRight_eq_convMul] at h1
  rw [doubleRight_eq_convMul]
  simp only [pushFst_mul, pushSnd_mul]
  refine h1.trans ?_
  have hC := pushFst_mul_pushSnd_doubleComul (k := k) (H := H) hT hT'
  have hcomm : ∀ x y, Commute
      ((pushFst (WithConv.toConv (actLeftInv hT hT').toLinearMap) *
        pushSnd (WithConv.toConv (actRight k H).toLinearMap)) x)
      ((pushSnd (WithConv.toConv (actMul k H).toLinearMap) *
        pushSnd (WithConv.toConv (actLeftInv hT hT').toLinearMap)) y) := by
    intro x y
    refine commute_convMul_left (fun x' => ?_) (fun x' => ?_) x
    · exact (commute_convMul_left (fun y' => (commute_pushFst_pushSnd _ _ _ _).symm)
        (fun y' => (commute_pushFst_pushSnd _ _ _ _).symm) y).symm
    · exact (commute_convMul_left
        (fun y' => (commute_pushSnd_pushSnd (commute_actRight_actMul x' y')).symm)
        (fun y' => (commute_pushSnd_pushSnd (commute_actRight_actLeftInv hT hT' x' y')).symm)
        y).symm
  set a := WithConv.toConv (actRight k H).toLinearMap
  set b := WithConv.toConv (actMul k H).toLinearMap
  set c := WithConv.toConv (actLeftInv hT hT').toLinearMap
  have h2 : (pushFst a * (pushFst b * pushFst c)) * (pushSnd a * (pushSnd b * pushSnd c)) =
      (pushFst a * pushFst b) * ((pushFst c * pushSnd a) * (pushSnd b * pushSnd c)) := by
    simp only [mul_assoc]
  have h3 : pushFst a * ((pushFst b * pushSnd b) * pushSnd c) =
      (pushFst a * pushFst b) * (pushSnd b * pushSnd c) := by
    simp only [mul_assoc]
  rw [h2, h3]
  exact (convMul_apply_congr (doubleComul k H) _
    (convMul_apply_of_commute (doubleComul k H) hC hcomm) h t).symm

omit [Module.Free k H] [Module.Finite k H] in
private theorem shuffle_mul_tmul (u w : Dual k H ⊗[k] Dual k H) (v : H ⊗[k] H) :
    TensorProduct.tensorTensorTensorComm k (Dual k H) (Dual k H) H H ((u * w) ⊗ₜ[k] v) =
      TensorProduct.map₂ (doubleLeft k H).toLinearMap (doubleLeft k H).toLinearMap u
        (TensorProduct.tensorTensorTensorComm k (Dual k H) (Dual k H) H H (w ⊗ₜ[k] v)) := by
  induction u with
  | zero => simp
  | add u u' hu hu' => simp only [add_mul, add_tmul, map_add, LinearMap.add_apply, hu, hu']
  | tmul p q =>
    induction w with
    | zero => simp
    | add w w' hw hw' => simp only [mul_add, add_tmul, map_add, hw, hw']
    | tmul p' q' =>
      induction v with
      | zero => simp
      | add v v' hv hv' => simp only [tmul_add, map_add, hv, hv']
      | tmul x y =>
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        rfl

/-- The coproduct of the Drinfeld double intertwines left multiplication by a linear form `f`
with the action of the flipped coproduct of `f`. -/
private theorem doubleComul_doubleLeft (f : Dual k H) (t : Dual k H ⊗[k] H) :
    doubleComul k H (doubleLeft k H f t) =
      TensorProduct.map₂ (doubleLeft k H).toLinearMap (doubleLeft k H).toLinearMap
        (TensorProduct.comm k (Dual k H) (Dual k H) (Dual.comul k H f)) (doubleComul k H t) := by
  induction t with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul g x =>
    rw [doubleLeft_apply_tmul, doubleComul_tmul, doubleComul_tmul, Dual.comul_mul,
      ← shuffle_mul_tmul]
    exact congr(TensorProduct.tensorTensorTensorComm k (Dual k H) (Dual k H) H H
      ($(map_mul (Algebra.TensorProduct.comm k (Dual k H) (Dual k H)) _ _) ⊗ₜ[k] comul x))

omit [Module.Free k H] [Module.Finite k H] in
private theorem map₂_doubleMul_shuffle (u : Dual k H ⊗[k] Dual k H) (h : H) :
    TensorProduct.map₂ (doubleMul k hT hT') (doubleMul k hT hT')
        (TensorProduct.tensorTensorTensorComm k (Dual k H) (Dual k H) H H (u ⊗ₜ[k] comul h)) =
      TensorProduct.map₂ (doubleLeft k H).toLinearMap (doubleLeft k H).toLinearMap u *
        (pushFst (WithConv.toConv (doubleRight k hT hT').toLinearMap) *
          pushSnd (WithConv.toConv (doubleRight k hT hT').toLinearMap)) h := by
  rw [(ℛ k h).convMul_apply, ← (ℛ k h).eq]
  induction u with
  | zero => simp
  | add u u' hu hu' => simp only [add_tmul, map_add, add_mul, hu, hu']
  | tmul p q =>
    simp only [tmul_sum, map_sum, tensorTensorTensorComm_tmul, map₂_apply_tmul, doubleMul_tmul,
      Finset.mul_sum, pushFst_apply, pushSnd_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.map_mul, Module.End.mul_eq_comp (LinearMap.rTensor _ _),
      LinearMap.rTensor_comp_lTensor]
    rfl

/-- The coproduct of the Drinfeld double is multiplicative: `Δ (s t) = Δ s * Δ t`, where the
product on `(H⋆ ⊗ H) ⊗ (H⋆ ⊗ H)` is the componentwise one. -/
theorem doubleComul_doubleMul (s t : Dual k H ⊗[k] H) :
    doubleComul k H (doubleMul k hT hT' s t) =
      TensorProduct.map₂ (doubleMul k hT hT') (doubleMul k hT hT') (doubleComul k H s)
        (doubleComul k H t) := by
  induction s with
  | zero => simp
  | add s s' hs hs' => simp only [map_add, LinearMap.add_apply, hs, hs']
  | tmul f h =>
    rw [doubleMul_tmul, Module.End.mul_apply, doubleComul_doubleLeft, doubleComul_doubleRight,
      doubleComul_tmul, map₂_doubleMul_shuffle, Module.End.mul_apply]

end ComulMul

section Antipode

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]

variable (k) in
/-- Composition of linear forms with a linear endomorphism `φ` of `H`: `f ↦ f ∘ φ`. -/
def dualPrecomp (φ : H →ₗ[k] H) : Dual k H →ₗ[k] Dual k H :=
  (Dual.linearEquiv k H).symm.toLinearMap ∘ₗ φ.dualMap ∘ₗ (Dual.linearEquiv k H).toLinearMap

/-- The value of a composed linear form. -/
@[simp]
theorem dualPrecomp_apply (φ : H →ₗ[k] H) (f : Dual k H) (y : H) :
    dualPrecomp k φ f y = f (φ y) := rfl

variable {T : H →ₗ[k] H} (hT : ∀ x, T (antipode k x) = x) (hT' : ∀ x, antipode k (T x) = x)

variable (k) in
/-- The antipode of the Drinfeld double on `H⋆ ⊗ H`: `S (f ⊗ h) = (1 ⊗ S h) (f ∘ T ⊗ 1)`, with
`T` the inverse of the antipode of `H`. -/
def doubleAntipode : Dual k H ⊗[k] H →ₗ[k] Dual k H ⊗[k] H :=
  TensorProduct.lift (doubleMul k hT hT') ∘ₗ
    (TensorProduct.comm k (Dual k H ⊗[k] H) (Dual k H ⊗[k] H)).toLinearMap ∘ₗ
    TensorProduct.map ((TensorProduct.mk k (Dual k H) H).flip 1 ∘ₗ dualPrecomp k T)
      (TensorProduct.mk k (Dual k H) H 1 ∘ₗ antipode k)

/-- The antipode of the Drinfeld double on a pure tensor. -/
theorem doubleAntipode_tmul (f : Dual k H) (h : H) :
    doubleAntipode k hT hT' (f ⊗ₜ[k] h) =
      doubleMul k hT hT' (1 ⊗ₜ[k] antipode k h) (dualPrecomp k T f ⊗ₜ[k] 1) := rfl

variable [Module.Free k H] [Module.Finite k H]

include hT' in
/-- Composition with an inverse `T` of the antipode of `H` is a left inverse of the antipode
of the dual. -/
theorem dualPrecomp_antipode (f : Dual k H) : dualPrecomp k T (antipode k f) = f := by
  ext y
  rw [dualPrecomp_apply]
  exact congr(f $(hT' y))

include hT in
/-- Composition with an inverse `T` of the antipode of `H` is a right inverse of the antipode
of the dual. -/
theorem antipode_dualPrecomp (f : Dual k H) : antipode k (dualPrecomp k T f) = f := by
  ext y
  exact congr(f $(hT y))

/-- The antipode of the Drinfeld double is a left convolution inverse of the identity:
`∑ S s₁ * s₂ = ε s • (1 ⊗ 1)`. -/
theorem lift_doubleMul_rTensor_doubleAntipode_doubleComul :
    TensorProduct.lift (doubleMul k hT hT') ∘ₗ (doubleAntipode k hT hT').rTensor _ ∘ₗ
        doubleComul k H =
      LinearMap.toSpanSingleton k _ ((1 : Dual k H) ⊗ₜ[k] (1 : H)) ∘ₗ doubleCounit k H := by
  ext f h
  have hf : Dual.comul k H f =
      ∑ j ∈ (ℛ k f).index, (ℛ k f).left j ⊗ₜ[k] (ℛ k f).right j := (ℛ k f).eq.symm
  simp only [TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
    LinearMap.coe_restrictScalars, LinearMap.comp_apply, doubleComul_tmul, hf, ← (ℛ k h).eq,
    map_sum, tmul_sum, sum_tmul, TensorProduct.comm_tmul, tensorTensorTensorComm_tmul,
    LinearMap.rTensor_tmul, TensorProduct.lift.tmul, doubleAntipode_tmul, doubleMul_assoc,
    doubleMul_tmul_one_tmul]
  simp only [← map_sum, ← sum_tmul]
  rw [sum_antipodeInv_mul (dualPrecomp_antipode hT') (antipode_dualPrecomp hT) _ _ _ (ℛ k f).eq]
  simp only [Algebra.algebraMap_eq_smul_one, ← smul_tmul', map_smul, doubleMul_tmul_one_tmul',
    ← Finset.smul_sum, ← tmul_sum, sum_antipode_mul_eq_algebraMap_counit,
    LinearMap.toSpanSingleton_apply, doubleCounit_tmul, mul_smul, tmul_smul]
  rfl

/-- The antipode of the Drinfeld double is a right convolution inverse of the identity:
`∑ s₁ * S s₂ = ε s • (1 ⊗ 1)`. -/
theorem lift_doubleMul_lTensor_doubleAntipode_doubleComul :
    TensorProduct.lift (doubleMul k hT hT') ∘ₗ (doubleAntipode k hT hT').lTensor _ ∘ₗ
        doubleComul k H =
      LinearMap.toSpanSingleton k _ ((1 : Dual k H) ⊗ₜ[k] (1 : H)) ∘ₗ doubleCounit k H := by
  ext f h
  have hf : Dual.comul k H f =
      ∑ j ∈ (ℛ k f).index, (ℛ k f).left j ⊗ₜ[k] (ℛ k f).right j := (ℛ k f).eq.symm
  simp only [TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
    LinearMap.coe_restrictScalars, LinearMap.comp_apply, doubleComul_tmul, hf, ← (ℛ k h).eq,
    map_sum, tmul_sum, sum_tmul, TensorProduct.comm_tmul, tensorTensorTensorComm_tmul,
    LinearMap.lTensor_tmul, TensorProduct.lift.tmul, doubleAntipode_tmul, ← doubleMul_assoc,
    doubleMul_tmul_one_tmul']
  rw [Finset.sum_comm]
  simp only [← LinearMap.sum_apply, ← map_sum, ← tmul_sum]
  rw [sum_mul_antipode_eq_algebraMap_counit]
  simp only [Algebra.algebraMap_eq_smul_one, tmul_smul, map_smul, LinearMap.smul_apply,
    doubleMul_tmul_one_tmul, ← Finset.smul_sum, ← sum_tmul]
  rw [sum_mul_antipodeInv (dualPrecomp_antipode hT') (antipode_dualPrecomp hT) _ _ _ (ℛ k f).eq]
  simp only [Algebra.algebraMap_eq_smul_one, ← smul_tmul', LinearMap.toSpanSingleton_apply,
    doubleCounit_tmul, mul_smul]
  exact smul_comm _ _ _

end Antipode

end Hopf
