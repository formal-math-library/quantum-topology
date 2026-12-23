/-
The product of the Drinfeld double of a Hopf algebra with invertible antipode, on the tensor
product of the linear forms and the algebra: associativity, units, universal property.
-/
import Canon.Lemmas.Hopf.Antipode
import Canon.Lemmas.Hopf.Dual
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The product of the Drinfeld double

Let `H` be a Hopf algebra over a commutative semiring `k` whose antipode `S` has an inverse `T`
(given as a linear map with `T ∘ S = id = S ∘ T`; over a field every finite-dimensional Hopf
algebra has one), and let `H⋆ = Hopf.Dual k H` be the algebra of linear forms on `H` under
convolution. This file constructs the product of the Drinfeld double on `H⋆ ⊗ H`,

`(f ⊗ h) (g ⊗ x) = ∑ f * g (T h₃ * · * h₁) ⊗ h₂ * x`,

and proves that it is associative with unit `1 ⊗ 1`. No finiteness is needed for this.

## Main definitions

* `Hopf.biTranslate`: the action `(a ⊗ c) • f = f (T c * · * a)` of the algebra `H ⊗ H` on `H⋆`.
* `Hopf.doubleLeft`: left multiplication of `H⋆` on the first factor of `H⋆ ⊗ H`.
* `Hopf.doubleRight`: the action `h • (g ⊗ x) = ∑ g (T h₃ * · * h₁) ⊗ h₂ * x` of the algebra
  `H` on `H⋆ ⊗ H`.
* `Hopf.doubleLift`: the linear map `f ⊗ h ↦ φ f * ψ h` on `H⋆ ⊗ H` attached to two algebra maps.
* `Hopf.doubleMul`: the product of the Drinfeld double, the map
  `f ⊗ h ↦ doubleLeft f ∘ doubleRight h` from `H⋆ ⊗ H` to its linear endomorphisms.

## Main results

* `Hopf.biTranslate_tmul_mul`: `(a ⊗ c) • (f * g) = ∑ ((a₁ ⊗ c₂) • f) * ((a₂ ⊗ c₁) • g)`.
* `Hopf.doubleRight_mul_doubleLeft`: the commutation relation of the two actions.
* `Hopf.doubleMul_tmul_tmul`: the product formula displayed above.
* `Hopf.doubleLift_doubleMul`: the universal property: `f ⊗ h ↦ φ f * ψ h` is multiplicative
  as soon as it respects the products `(1 ⊗ h) (f ⊗ 1)`.
* `Hopf.doubleMul_assoc`, `Hopf.doubleMul_one_tmul_one`, `Hopf.doubleMul_apply_one_tmul_one`:
  the product is associative and `1 ⊗ 1` is a two-sided unit.
* `Hopf.doubleMul_tmul_one_tmul`, `Hopf.doubleMul_tmul_one_tmul'`: `f ↦ f ⊗ 1` and
  `h ↦ 1 ⊗ h` are multiplicative and `(f ⊗ 1) (1 ⊗ h) = f ⊗ h`.
-/

open Coalgebra HopfAlgebra TensorProduct

noncomputable section

namespace Hopf

section InverseAntipode

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H] {T : H →ₗ[k] H}

/-- An inverse of the antipode reverses products. -/
theorem antipodeInv_mul (hT : ∀ x, T (antipode k x) = x) (hT' : ∀ x, antipode k (T x) = x)
    (x y : H) : T (x * y) = T y * T x := by
  rw [← hT (T y * T x), antipode_mul_antidistrib, hT', hT']

/-- An inverse of the antipode fixes the unit. -/
theorem antipodeInv_one (hT : ∀ x, T (antipode k x) = x) : T 1 = 1 := by
  have h := hT 1
  rwa [antipode_one] at h

/-- An inverse of the antipode preserves the counit. -/
theorem counit_antipodeInv (hT' : ∀ x, antipode k (T x) = x) (x : H) :
    counit (R := k) (T x) = counit x := by
  rw [← counit_antipode (R := k) (T x), hT']

/-- An inverse of the antipode reverses the coproduct: if `Δ x = ∑ aᵢ ⊗ bᵢ` then
`Δ (T x) = ∑ T bᵢ ⊗ T aᵢ`. -/
theorem comul_antipodeInv (hT : ∀ x, T (antipode k x) = x) (hT' : ∀ x, antipode k (T x) = x)
    {ι : Type*} {x : H} (s : Finset ι) (a b : ι → H)
    (hx : ∑ i ∈ s, a i ⊗ₜ[k] b i = comul x) :
    comul (T x) = ∑ i ∈ s, T (b i) ⊗ₜ[k] T (a i) := by
  have h1 := comul_antipode_eq_sum (R := k) _ _ _ (ℛ k (T x)).eq.symm
  rw [hT'] at h1
  have h2 : (TensorProduct.map T T) (TensorProduct.comm k H H (comul x)) = comul (T x) := by
    rw [h1, ← (ℛ k (T x)).eq]
    simp [hT]
  rw [← h2, ← hx]
  simp

end InverseAntipode

/-- Finite sums in the dual are computed pointwise. -/
theorem Dual.finsetSum_apply {k H : Type*} [CommSemiring k] [AddCommMonoid H] [Module k H]
    {ι : Type*} (s : Finset ι) (F : ι → Dual k H) (y : H) :
    (∑ i ∈ s, F i) y = ∑ i ∈ s, F i y :=
  map_sum (LinearMap.applyₗ y ∘ₗ (Dual.linearEquiv k H).toLinearMap) F s

section Translate

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]

variable (k) in
/-- The two-sided translate `y ↦ f (c * y * a)` of a linear form `f` on `H`. -/
def translate (c a : H) : Dual k H →ₗ[k] Dual k H :=
  (Dual.linearEquiv k H).symm.toLinearMap ∘ₗ
    (LinearMap.mulLeft k c ∘ₗ LinearMap.mulRight k a).dualMap ∘ₗ
    (Dual.linearEquiv k H).toLinearMap

@[simp]
theorem translate_apply (c a : H) (f : Dual k H) (y : H) :
    translate k c a f y = f (c * y * a) := by
  rw [mul_assoc]
  rfl

variable (k H) in
/-- Right translation of linear forms, `a ↦ (f ↦ f (· * a))`: an action of the algebra `H` on
its linear forms. -/
def rightTranslate : H →ₐ[k] Module.End k (Dual k H) where
  toFun a := translate k 1 a
  map_one' := by
    ext f y
    simp
  map_mul' a b := by
    ext f y
    simp [mul_assoc]
  map_zero' := by
    ext f y
    simp
  map_add' a b := by
    ext f y
    simp [mul_add]
  commutes' r := by
    ext f y
    simp [Algebra.algebraMap_eq_smul_one]

@[simp]
theorem rightTranslate_apply (a : H) (f : Dual k H) (y : H) :
    rightTranslate k H a f y = f (y * a) := by
  simp [rightTranslate]

variable {T : H →ₗ[k] H} (hT : ∀ x, T (antipode k x) = x) (hT' : ∀ x, antipode k (T x) = x)

variable (k) in
/-- Left translation of linear forms by the image of an inverse `T` of the antipode,
`c ↦ (f ↦ f (T c * ·))`: an action of the algebra `H` on its linear forms. -/
def leftTranslateInv : H →ₐ[k] Module.End k (Dual k H) where
  toFun c := translate k (T c) 1
  map_one' := by
    ext f y
    simp [antipodeInv_one hT]
  map_mul' a b := by
    ext f y
    simp [antipodeInv_mul hT hT', mul_assoc]
  map_zero' := by
    ext f y
    simp
  map_add' a b := by
    ext f y
    simp [add_mul]
  commutes' r := by
    ext f y
    simp [Algebra.algebraMap_eq_smul_one, antipodeInv_one hT]

@[simp]
theorem leftTranslateInv_apply (c : H) (f : Dual k H) (y : H) :
    leftTranslateInv k hT hT' c f y = f (T c * y) := by
  simp [leftTranslateInv]

/-- Right translations commute with left translations. -/
theorem commute_rightTranslate_leftTranslateInv (a c : H) :
    Commute (rightTranslate k H a) (leftTranslateInv k hT hT' c) := by
  ext f y
  simp [mul_assoc]

variable (k) in
/-- The two-sided translation `a ⊗ c ↦ (f ↦ f (T c * · * a))`, an action of the algebra `H ⊗ H`
on the linear forms on `H`; here `T` is an inverse of the antipode. -/
def biTranslate : H ⊗[k] H →ₐ[k] Module.End k (Dual k H) :=
  Algebra.TensorProduct.lift (rightTranslate k H) (leftTranslateInv k hT hT')
    (commute_rightTranslate_leftTranslateInv hT hT')

@[simp]
theorem biTranslate_tmul_apply (a c : H) (f : Dual k H) (y : H) :
    biTranslate k hT hT' (a ⊗ₜ[k] c) f y = f (T c * y * a) := by
  simp [biTranslate, mul_assoc]

/-- The two-sided translation by a pure tensor is a two-sided translate. -/
theorem biTranslate_tmul (a c : H) (f : Dual k H) :
    biTranslate k hT hT' (a ⊗ₜ[k] c) f = translate k (T c) a f := by
  ext y
  simp

/-- The two-sided translation acts on a convolution product through the coproducts of its two
arguments: `(a ⊗ c) • (f * g) = ∑ ((a₁ ⊗ c₂) • f) * ((a₂ ⊗ c₁) • g)`. -/
theorem biTranslate_tmul_mul {a c : H} (f g : Dual k H) {ι κ : Type*}
    (s : Finset ι) (a₁ a₂ : ι → H) (t : Finset κ) (c₁ c₂ : κ → H)
    (ha : ∑ i ∈ s, a₁ i ⊗ₜ[k] a₂ i = comul a) (hc : ∑ j ∈ t, c₁ j ⊗ₜ[k] c₂ j = comul c) :
    biTranslate k hT hT' (a ⊗ₜ[k] c) (f * g) =
      ∑ i ∈ s, ∑ j ∈ t, biTranslate k hT hT' (a₁ i ⊗ₜ[k] c₂ j) f *
        biTranslate k hT hT' (a₂ i ⊗ₜ[k] c₁ j) g := by
  ext y
  have hy : ∀ f' g' : Dual k H, (f' * g') y =
      ∑ l ∈ (ℛ k y).index, f' ((ℛ k y).left l) * g' ((ℛ k y).right l) := fun f' g' =>
    Dual.mul_apply f' g' _ _ _ (ℛ k y).eq.symm
  rw [biTranslate_tmul_apply, Dual.mul_apply_eq_dualDistrib, Bialgebra.comul_mul,
    Bialgebra.comul_mul, comul_antipodeInv hT hT' t c₁ c₂ hc, ← ha, ← (ℛ k y).eq]
  simp only [Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, map_sum,
    Dual.dualDistrib_tmul, Dual.finsetSum_apply, hy, biTranslate_tmul_apply]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]

/-- The two-sided translates of the unit of the convolution algebra, the counit of `H`. -/
theorem biTranslate_tmul_one (a c : H) :
    biTranslate k hT hT' (a ⊗ₜ[k] c) 1 = (counit (R := k) a * counit (R := k) c) • 1 := by
  ext y
  simp [counit_antipodeInv hT', mul_comm, mul_left_comm]

end Translate

section Double

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]
  {T : H →ₗ[k] H} (hT : ∀ x, T (antipode k x) = x) (hT' : ∀ x, antipode k (T x) = x)

variable (k H) in
/-- Left multiplication by a linear form on the first factor of `H⋆ ⊗ H`, as an algebra map
from `H⋆` to the linear endomorphisms of `H⋆ ⊗ H`. -/
def doubleLeft : Dual k H →ₐ[k] Module.End k (Dual k H ⊗[k] H) :=
  (Module.End.rTensorAlgHom k (Dual k H) H).comp
    (Algebra.lmul k (Dual k H))

@[simp]
theorem doubleLeft_apply_tmul (f g : Dual k H) (x : H) :
    doubleLeft k H f (g ⊗ₜ[k] x) = (f * g) ⊗ₜ[k] x :=
  rfl

variable (k) in
/-- The action of the algebra `(H ⊗ H) ⊗ H` on `H⋆ ⊗ H`: the first factor acts on the linear
forms by two-sided translation, the second one on `H` by left multiplication. -/
def tripleAct : (H ⊗[k] H) ⊗[k] H →ₐ[k] Module.End k (Dual k H ⊗[k] H) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
    (Algebra.TensorProduct.map (biTranslate k hT hT') (Algebra.lmul k H))

@[simp]
theorem tripleAct_tmul_apply (p : H ⊗[k] H) (b : H) (g : Dual k H) (x : H) :
    tripleAct k hT hT' (p ⊗ₜ[k] b) (g ⊗ₜ[k] x) = biTranslate k hT hT' p g ⊗ₜ[k] (b * x) := by
  simp [tripleAct, Module.endTensorEndAlgHom_apply]

/-- The action of `(H ⊗ H) ⊗ H` commutes with right multiplication on the second factor. -/
theorem tripleAct_apply_mulRight (m : (H ⊗[k] H) ⊗[k] H) (x : H)
    (z : Dual k H ⊗[k] H) :
    tripleAct k hT hT' m ((LinearMap.mulRight k x).lTensor _ z) =
      (LinearMap.mulRight k x).lTensor _ (tripleAct k hT hT' m z) := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | add m n hm hn => simp only [map_add, LinearMap.add_apply, hm, hn]
  | tmul p b =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul g y => simp [mul_assoc]

variable (k H) in
/-- The algebra map `h ↦ ∑ (h₁ ⊗ h₃) ⊗ h₂` from `H` to `(H ⊗ H) ⊗ H`: the iterated coproduct
with its middle leg moved to the end. -/
def comulOuter : H →ₐ[k] (H ⊗[k] H) ⊗[k] H :=
  ((Algebra.TensorProduct.assoc k k k H H H).symm.toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k H) (Algebra.TensorProduct.comm k H H).toAlgHom)).comp
    ((Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.comulAlgHom k H)).comp
      (Bialgebra.comulAlgHom k H))

variable (k) in
/-- The action of the algebra `H` on `H⋆ ⊗ H` in the Drinfeld double:
`h • (g ⊗ x) = ∑ g (T h₃ * · * h₁) ⊗ h₂ * x`, with `T` an inverse of the antipode. -/
def doubleRight : H →ₐ[k] Module.End k (Dual k H ⊗[k] H) :=
  (tripleAct k hT hT').comp (comulOuter k H)

theorem doubleRight_apply (h : H) (z : Dual k H ⊗[k] H) :
    doubleRight k hT hT' h z = tripleAct k hT hT' (comulOuter k H h) z :=
  rfl

/-- The action of `H` on `H⋆ ⊗ H` commutes with right multiplication on the second factor. -/
theorem doubleRight_apply_mulRight (h x : H) (z : Dual k H ⊗[k] H) :
    doubleRight k hT hT' h ((LinearMap.mulRight k x).lTensor _ z) =
      (LinearMap.mulRight k x).lTensor _ (doubleRight k hT hT' h z) :=
  tripleAct_apply_mulRight hT hT' _ x z

/-- The linear map `f ⊗ h ↦ φ f * ψ h` on `H⋆ ⊗ H` attached to two algebra maps `φ` and `ψ`
into the same algebra. -/
def doubleLift {A : Type*} [Semiring A] [Algebra k A] (φ : Dual k H →ₐ[k] A)
    (ψ : H →ₐ[k] A) : Dual k H ⊗[k] H →ₗ[k] A :=
  LinearMap.mul' k A ∘ₗ TensorProduct.map φ.toLinearMap ψ.toLinearMap

section Lift

variable {A : Type*} [Semiring A] [Algebra k A] (φ : Dual k H →ₐ[k] A)
  (ψ : H →ₐ[k] A)

@[simp]
theorem doubleLift_tmul (f : Dual k H) (h : H) :
    doubleLift φ ψ (f ⊗ₜ[k] h) = φ f * ψ h := by
  simp [doubleLift]

/-- `f ⊗ h ↦ φ f * ψ h` turns left multiplication by a linear form into left multiplication by
its image. -/
theorem doubleLift_doubleLeft (f : Dual k H) (z : Dual k H ⊗[k] H) :
    doubleLift φ ψ (doubleLeft k H f z) = φ f * doubleLift φ ψ z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw, mul_add]
  | tmul g y => simp [mul_assoc]

/-- `f ⊗ h ↦ φ f * ψ h` turns right multiplication on the second factor into right
multiplication by the image. -/
theorem doubleLift_mulRight (z : Dual k H ⊗[k] H) (x : H) :
    doubleLift φ ψ ((LinearMap.mulRight k x).lTensor _ z) = doubleLift φ ψ z * ψ x := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw, add_mul]
  | tmul g y => simp [mul_assoc]

end Lift

variable (k) in
/-- The product of the Drinfeld double of a Hopf algebra `H` whose antipode has the inverse `T`,
as a linear map from `H⋆ ⊗ H` to its linear endomorphisms: `doubleMul k hT hT' s t` is the
product of `s` and `t`, and `(f ⊗ h) (g ⊗ x) = ∑ f * g (T h₃ * · * h₁) ⊗ h₂ * x`. -/
def doubleMul :
    Dual k H ⊗[k] H →ₗ[k] Module.End k (Dual k H ⊗[k] H) :=
  doubleLift (doubleLeft k H) (doubleRight k hT hT')

theorem doubleMul_tmul (f : Dual k H) (h : H) :
    doubleMul k hT hT' (f ⊗ₜ[k] h) = doubleLeft k H f * doubleRight k hT hT' h :=
  doubleLift_tmul _ _ f h

/-- In the Drinfeld double, `(s · x) = s * (1 ⊗ x)` is compatible with products:
`s * (z · x) = (s * z) · x`, where `· x` multiplies the second factor on the right. -/
theorem doubleMul_apply_mulRight (s z : Dual k H ⊗[k] H) (x : H) :
    doubleMul k hT hT' s ((LinearMap.mulRight k x).lTensor _ z) =
      (LinearMap.mulRight k x).lTensor _ (doubleMul k hT hT' s z) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  | tmul f h =>
    rw [doubleMul_tmul, Module.End.mul_apply, Module.End.mul_apply, doubleRight_apply_mulRight]
    generalize doubleRight k hT hT' h z = w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul g y => simp

/-- The action of `a ⊗ (b ⊗ c)` on `H⋆ ⊗ H`: two-sided translation by `a ⊗ c` and left
multiplication by `b`. -/
private def act3 : H ⊗[k] (H ⊗[k] H) →ₗ[k] Module.End k (Dual k H ⊗[k] H) :=
  (tripleAct k hT hT').toLinearMap ∘ₗ (TensorProduct.assoc k H H H).symm.toLinearMap ∘ₗ
    (TensorProduct.comm k H H).toLinearMap.lTensor H

private theorem act3_tmul (a b c : H) :
    act3 hT hT' (a ⊗ₜ[k] (b ⊗ₜ[k] c)) = tripleAct k hT hT' ((a ⊗ₜ[k] c) ⊗ₜ[k] b) :=
  rfl

private theorem doubleRight_eq_act3 (h : H) :
    doubleRight k hT hT' h = act3 hT hT' (comul.lTensor H (comul h)) :=
  rfl

/-- `a ⊗ c ↦` left multiplication by the two-sided translate of `f` by `a ⊗ c`. -/
private def leftMulTranslate (f : Dual k H) :
    H ⊗[k] H →ₗ[k] Module.End k (Dual k H ⊗[k] H) :=
  (doubleLeft k H).toLinearMap ∘ₗ LinearMap.applyₗ f ∘ₗ (biTranslate k hT hT').toLinearMap

/-- `a ⊗ (m ⊗ c) ↦` left multiplication by the two-sided translate of `f` by `a ⊗ c`, after
the action of `m`. -/
private def sandwich (f : Dual k H) :
    H ⊗[k] ((H ⊗[k] (H ⊗[k] H)) ⊗[k] H) →ₗ[k] Module.End k (Dual k H ⊗[k] H) :=
  LinearMap.mul' k _ ∘ₗ TensorProduct.map (leftMulTranslate hT hT' f) (act3 hT hT') ∘ₗ
    (TensorProduct.assoc k H H (H ⊗[k] (H ⊗[k] H))).symm.toLinearMap ∘ₗ
    (TensorProduct.comm k (H ⊗[k] (H ⊗[k] H)) H).toLinearMap.lTensor H

private theorem sandwich_tmul (f : Dual k H) (a c : H) (m : H ⊗[k] (H ⊗[k] H)) :
    sandwich hT hT' f (a ⊗ₜ[k] (m ⊗ₜ[k] c)) =
      doubleLeft k H (biTranslate k hT hT' (a ⊗ₜ[k] c) f) * act3 hT hT' m :=
  rfl

variable (k H) in
/-- `a ⊗ (b ⊗ c) ↦ ∑ a₁ ⊗ ((a₂ ⊗ (b ⊗ c₁)) ⊗ c₂)`. -/
private def spread₁ : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] ((H ⊗[k] (H ⊗[k] H)) ⊗[k] H) :=
  ((TensorProduct.assoc k H (H ⊗[k] H) H).symm.toLinearMap ∘ₗ
      (TensorProduct.assoc k H H H).symm.toLinearMap.lTensor H).lTensor H ∘ₗ
    (TensorProduct.assoc k H H (H ⊗[k] (H ⊗[k] H))).toLinearMap ∘ₗ
    TensorProduct.map comul (comul.lTensor H)

variable (k H) in
/-- `a ⊗ (b ⊗ c) ↦ ∑ a ⊗ ((b₁ ⊗ (b₂ ⊗ b₃)) ⊗ c)`. -/
private def spread₂ : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] ((H ⊗[k] (H ⊗[k] H)) ⊗[k] H) :=
  ((comul.lTensor H ∘ₗ comul).rTensor H).lTensor H

private theorem spread_comul (h : H) :
    spread₁ k H (comul.lTensor H (comul h)) = spread₂ k H (comul.lTensor H (comul h)) := by
  have : spread₁ k H ∘ₗ comul.lTensor H ∘ₗ comul = spread₂ k H ∘ₗ comul.lTensor H ∘ₗ comul := by
    unfold spread₁ spread₂
    simp only [coassoc_simps]
  exact congr($this h)

private theorem act3_mul_doubleLeft (f : Dual k H) (X : H ⊗[k] (H ⊗[k] H)) :
    act3 hT hT' X * doubleLeft k H f = sandwich hT hT' f (spread₁ k H X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X Y hX hY => rw [map_add, add_mul, hX, hY, map_add, map_add]
  | tmul a Y =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add X Y hX hY => rw [tmul_add, map_add, add_mul, hX, hY, map_add, map_add]
    | tmul b c =>
      have h1 : spread₁ k H (a ⊗ₜ[k] (b ⊗ₜ[k] c)) =
          ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k c).index, (ℛ k a).left i ⊗ₜ[k]
            (((ℛ k a).right i ⊗ₜ[k] (b ⊗ₜ[k] (ℛ k c).left j)) ⊗ₜ[k] (ℛ k c).right j) := by
        unfold spread₁
        simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.lTensor_tmul]
        conv_lhs => rw [← (ℛ k a).eq, ← (ℛ k c).eq]
        simp only [sum_tmul, tmul_sum, map_sum, LinearMap.lTensor_tmul, LinearMap.comp_apply,
          LinearEquiv.coe_coe, TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul]
        exact Finset.sum_comm
      rw [h1]
      simp only [map_sum, sandwich_tmul, act3_tmul]
      ext g x
      simp only [TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
        LinearMap.coe_restrictScalars, Module.End.mul_apply, doubleLeft_apply_tmul,
        tripleAct_tmul_apply, LinearMap.sum_apply]
      rw [biTranslate_tmul_mul hT hT' f g _ _ _ _ _ _ (ℛ k a).eq (ℛ k c).eq]
      simp [sum_tmul]

private theorem doubleMul_act3 (f : Dual k H) (X : H ⊗[k] (H ⊗[k] H)) :
    doubleMul k hT hT' (act3 hT hT' X (f ⊗ₜ[k] 1)) = sandwich hT hT' f (spread₂ k H X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X Y hX hY => rw [map_add, LinearMap.add_apply, map_add, hX, hY, map_add, map_add]
  | tmul a Y =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add X Y hX hY =>
      rw [tmul_add, map_add, LinearMap.add_apply, map_add, hX, hY, map_add, map_add]
    | tmul b c =>
      rw [act3_tmul, tripleAct_tmul_apply, mul_one, doubleMul_tmul, doubleRight_eq_act3]
      rfl

/-- The commutation relation of the two actions on `H⋆ ⊗ H`: the action of `h` after left
multiplication by `f` is the product in the Drinfeld double by `h • (f ⊗ 1)`; in symbols,
`h • (f * g ⊗ x) = ∑ f (T h₅ * · * h₁) * g (T h₄ * · * h₂) ⊗ h₃ * x`. -/
theorem doubleRight_mul_doubleLeft (h : H) (f : Dual k H) :
    doubleRight k hT hT' h * doubleLeft k H f =
      doubleMul k hT hT' (doubleRight k hT hT' h (f ⊗ₜ[k] 1)) := by
  rw [doubleRight_eq_act3, act3_mul_doubleLeft, spread_comul, ← doubleMul_act3]

/-- In the Drinfeld double, `(1 ⊗ h) (f ⊗ 1)` is the action of `h` on `f ⊗ 1`. -/
theorem doubleMul_one_tmul (h : H) :
    doubleMul k hT hT' (1 ⊗ₜ[k] h) = doubleRight k hT hT' h := by
  rw [doubleMul_tmul, map_one, one_mul]

/-- The universal property of the product of the Drinfeld double. For algebra maps `φ` on `H⋆`
and `ψ` on `H` into the same algebra, the map `f ⊗ h ↦ φ f * ψ h` is multiplicative as soon as
it sends the products `(1 ⊗ h) (f ⊗ 1)` to `ψ h * φ f`. -/
theorem doubleLift_doubleMul {A : Type*} [Semiring A] [Algebra k A]
    (φ : Dual k H →ₐ[k] A) (ψ : H →ₐ[k] A)
    (hφψ : ∀ (h : H) (f : Dual k H),
      doubleLift φ ψ (doubleMul k hT hT' (1 ⊗ₜ[k] h) (f ⊗ₜ[k] 1)) = ψ h * φ f)
    (s t : Dual k H ⊗[k] H) :
    doubleLift φ ψ (doubleMul k hT hT' s t) = doubleLift φ ψ s * doubleLift φ ψ t := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s s' hs hs' => simp only [map_add, LinearMap.add_apply, hs, hs', add_mul]
  | tmul f h =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => simp only [map_add, ht, ht', mul_add]
    | tmul g x =>
      have h1 : g ⊗ₜ[k] x = (LinearMap.mulRight k x).lTensor _ (g ⊗ₜ[k] (1 : H)) := by simp
      have h2 := hφψ h g
      rw [doubleMul_one_tmul] at h2
      rw [h1, doubleMul_apply_mulRight, doubleLift_mulRight, doubleMul_tmul, Module.End.mul_apply,
        doubleLift_doubleLeft, h2, doubleLift_mulRight, doubleLift_tmul, doubleLift_tmul, map_one,
        mul_one]
      simp only [mul_assoc]

/-- The product of the Drinfeld double turns into composition of endomorphisms of `H⋆ ⊗ H`:
the left regular representation is multiplicative. -/
theorem doubleMul_doubleMul (s t : Dual k H ⊗[k] H) :
    doubleMul k hT hT' (doubleMul k hT hT' s t) = doubleMul k hT hT' s * doubleMul k hT hT' t :=
  doubleLift_doubleMul hT hT' _ _
    (fun h f => by rw [doubleMul_one_tmul, doubleRight_mul_doubleLeft]; rfl) s t

/-- The product of the Drinfeld double is associative. -/
theorem doubleMul_assoc (s t u : Dual k H ⊗[k] H) :
    doubleMul k hT hT' (doubleMul k hT hT' s t) u =
      doubleMul k hT hT' s (doubleMul k hT hT' t u) := by
  rw [doubleMul_doubleMul]
  rfl

/-- `1 ⊗ 1` is a left unit of the product of the Drinfeld double. -/
theorem doubleMul_one_tmul_one :
    doubleMul k hT hT' ((1 : Dual k H) ⊗ₜ[k] (1 : H)) = 1 := by
  rw [doubleMul_tmul, map_one, map_one, mul_one]

variable (k H) in
/-- `a ⊗ (b ⊗ c) ↦ ε a • ε c • b`. -/
private def middle : H ⊗[k] (H ⊗[k] H) →ₗ[k] H :=
  (TensorProduct.lid k H).toLinearMap ∘ₗ
    TensorProduct.map counit ((TensorProduct.rid k H).toLinearMap ∘ₗ counit.lTensor H)

private theorem middle_comul (h : H) : middle k H (comul.lTensor H (comul h)) = h := by
  have h2 : TensorProduct.map (counit (R := k) (A := H))
        ((TensorProduct.rid k H).toLinearMap ∘ₗ counit.lTensor H) ∘ₗ comul.lTensor H =
      counit.rTensor H := by
    ext a b
    simp
  have : middle k H ∘ₗ comul.lTensor H ∘ₗ comul = LinearMap.id := by
    unfold middle
    rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc _ (comul.lTensor H), h2]
    ext x
    simp
  exact congr($this h)

private theorem act3_apply_one (X : H ⊗[k] (H ⊗[k] H)) :
    act3 hT hT' X ((1 : Dual k H) ⊗ₜ[k] (1 : H)) = 1 ⊗ₜ[k] middle k H X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X Y hX hY => rw [map_add, LinearMap.add_apply, hX, hY, map_add, tmul_add]
  | tmul a Y =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add X Y hX hY => rw [tmul_add, map_add, LinearMap.add_apply, hX, hY, map_add, tmul_add]
    | tmul b c =>
      rw [act3_tmul, tripleAct_tmul_apply, biTranslate_tmul_one]
      simp [middle, smul_tmul, mul_smul, smul_comm (counit (R := k) a)]

/-- `1 ⊗ 1` is a right unit of the product of the Drinfeld double. -/
theorem doubleMul_apply_one_tmul_one (s : Dual k H ⊗[k] H) :
    doubleMul k hT hT' s ((1 : Dual k H) ⊗ₜ[k] (1 : H)) = s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => rw [map_add, LinearMap.add_apply, hs, ht]
  | tmul f h =>
    rw [doubleMul_tmul, Module.End.mul_apply, doubleRight_eq_act3, act3_apply_one, middle_comul,
      doubleLeft_apply_tmul, mul_one]

/-- The action of `h` on `g ⊗ x`, for a decomposition `∑ aᵢ ⊗ (bᵢ ⊗ cᵢ)` of the iterated
coproduct `∑ h₁ ⊗ (h₂ ⊗ h₃)` of `h`: it is `∑ g (T cᵢ * · * aᵢ) ⊗ bᵢ * x`. -/
theorem doubleRight_apply_tmul (h x : H) (g : Dual k H) {ι : Type*} (s : Finset ι)
    (a b c : ι → H) (hs : ∑ i ∈ s, a i ⊗ₜ[k] (b i ⊗ₜ[k] c i) = comul.lTensor H (comul h)) :
    doubleRight k hT hT' h (g ⊗ₜ[k] x) =
      ∑ i ∈ s, translate k (T (c i)) (a i) g ⊗ₜ[k] (b i * x) := by
  rw [doubleRight_eq_act3, ← hs]
  simp only [map_sum, act3_tmul, LinearMap.sum_apply, tripleAct_tmul_apply, biTranslate_tmul]

/-- The product of the Drinfeld double on pure tensors, for a decomposition
`∑ aᵢ ⊗ (bᵢ ⊗ cᵢ)` of the iterated coproduct `∑ h₁ ⊗ (h₂ ⊗ h₃)` of `h`:
`(f ⊗ h) (g ⊗ x) = ∑ f * g (T cᵢ * · * aᵢ) ⊗ bᵢ * x`. -/
theorem doubleMul_tmul_tmul (f g : Dual k H) (h x : H) {ι : Type*} (s : Finset ι)
    (a b c : ι → H) (hs : ∑ i ∈ s, a i ⊗ₜ[k] (b i ⊗ₜ[k] c i) = comul.lTensor H (comul h)) :
    doubleMul k hT hT' (f ⊗ₜ[k] h) (g ⊗ₜ[k] x) =
      ∑ i ∈ s, (f * translate k (T (c i)) (a i) g) ⊗ₜ[k] (b i * x) := by
  rw [doubleMul_tmul, Module.End.mul_apply, doubleRight_apply_tmul hT hT' h x g s a b c hs]
  simp

/-- The product of the Drinfeld double on pure tensors, for a decomposition `∑ aᵢ ⊗ bᵢ` of the
coproduct of `h` and decompositions `∑ b'ᵢⱼ ⊗ b''ᵢⱼ` of the coproducts of the `bᵢ`:
`(f ⊗ h) (g ⊗ x) = ∑ f * g (T b''ᵢⱼ * · * aᵢ) ⊗ b'ᵢⱼ * x`. -/
theorem doubleMul_tmul_tmul' (f g : Dual k H) (h x : H) {ι κ : Type*}
    (s : Finset ι) (a b : ι → H) (hs : ∑ i ∈ s, a i ⊗ₜ[k] b i = comul h) (t : ι → Finset κ)
    (b₁ b₂ : ι → κ → H) (ht : ∀ i ∈ s, ∑ j ∈ t i, b₁ i j ⊗ₜ[k] b₂ i j = comul (b i)) :
    doubleMul k hT hT' (f ⊗ₜ[k] h) (g ⊗ₜ[k] x) =
      ∑ i ∈ s, ∑ j ∈ t i, (f * translate k (T (b₂ i j)) (a i) g) ⊗ₜ[k] (b₁ i j * x) := by
  rw [doubleMul_tmul_tmul hT hT' f g h x (s.sigma t) (fun p => a p.1) (fun p => b₁ p.1 p.2)
    (fun p => b₂ p.1 p.2), Finset.sum_sigma]
  rw [Finset.sum_sigma, ← hs, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [LinearMap.lTensor_tmul, ← ht i hi, tmul_sum]

/-- The straightening relation of the Drinfeld double, for a decomposition
`∑ aᵢ ⊗ (bᵢ ⊗ cᵢ)` of the iterated coproduct `∑ h₁ ⊗ (h₂ ⊗ h₃)` of `h`:
`(1 ⊗ h) (f ⊗ 1) = ∑ f (T cᵢ * · * aᵢ) ⊗ bᵢ`. -/
theorem doubleMul_one_tmul_tmul_one (f : Dual k H) (h : H) {ι : Type*}
    (s : Finset ι) (a b c : ι → H)
    (hs : ∑ i ∈ s, a i ⊗ₜ[k] (b i ⊗ₜ[k] c i) = comul.lTensor H (comul h)) :
    doubleMul k hT hT' (1 ⊗ₜ[k] h) (f ⊗ₜ[k] 1) =
      ∑ i ∈ s, translate k (T (c i)) (a i) f ⊗ₜ[k] b i := by
  rw [doubleMul_tmul_tmul hT hT' 1 f h 1 s a b c hs]
  simp

/-- In the Drinfeld double, `(f ⊗ 1) (g ⊗ x) = (f * g) ⊗ x`: the linear forms are a subalgebra
and `(f ⊗ 1) (1 ⊗ x) = f ⊗ x`. -/
theorem doubleMul_tmul_one_tmul (f g : Dual k H) (x : H) :
    doubleMul k hT hT' (f ⊗ₜ[k] 1) (g ⊗ₜ[k] x) = (f * g) ⊗ₜ[k] x := by
  rw [doubleMul_tmul, map_one, mul_one, doubleLeft_apply_tmul]

/-- In the Drinfeld double, `(f ⊗ h) (1 ⊗ x) = f ⊗ (h * x)`: `H` is a subalgebra. -/
theorem doubleMul_tmul_one_tmul' (f : Dual k H) (h x : H) :
    doubleMul k hT hT' (f ⊗ₜ[k] h) (1 ⊗ₜ[k] x) = f ⊗ₜ[k] (h * x) := by
  have h1 : (1 : Dual k H) ⊗ₜ[k] x =
      (LinearMap.mulRight k x).lTensor _ ((1 : Dual k H) ⊗ₜ[k] (1 : H)) := by simp
  rw [h1, doubleMul_apply_mulRight, doubleMul_apply_one_tmul_one]
  simp

end Double

end Hopf
