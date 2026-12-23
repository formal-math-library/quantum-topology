/-
Extension of scalars of bimodules along a homomorphism of commutative rings.
-/
import Canon.Morita.TensorInterchange
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Extension of scalars of bimodules

Let `K` be a commutative algebra over a commutative ring `k`. For an `(A, B)`-bimodule `X` over `k`
the `K`-module `K ⊗ X` is a `(K ⊗ A, K ⊗ B)`-bimodule over `K`, and extension of scalars commutes
with the relative tensor product.

## Main definitions

* `FurtherTheory.MoritaBaseChange.bimodule K s`: the bimodule `K ⊗ X`.
* `FurtherTheory.MoritaBaseChange.tensorEquiv K s t`: the isomorphism
  `(K ⊗ X) ⊗_{K ⊗ B} (K ⊗ Y) ≃ K ⊗ (X ⊗_B Y)`, `(q ⊗ x) ⊗ (r ⊗ y) ↦ r q ⊗ (x ⊗ y)`.
-/

universe u

open scoped TensorProduct
open MulOpposite Morita Morita.Bimodule

namespace FurtherTheory.MoritaBaseChange

variable {k : Type u} [CommRing k] (K : Type*) [CommRing K] [Algebra k K]
  {A B C : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B] [Ring C] [Algebra k C]
  {X Y Z : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Z] [Module k Z]

/-- The action of `K ⊗ A` on `K ⊗ X` by `(r ⊗ a) (q ⊗ x) = r q ⊗ a x`, for an action of `A` on
`X`. -/
def act (ρ : A →ₐ[k] Module.End k X) : K ⊗[k] A →ₐ[K] Module.End K (K ⊗[k] X) :=
  ((Module.End.baseChangeHom k K X).comp ρ).liftEquiv k K A _

/-- The extended action at pure tensors. -/
@[simp]
theorem act_tmul (ρ : A →ₐ[k] Module.End k X) (r q : K) (a : A) (x : X) :
    act K ρ (r ⊗ₜ[k] a) (q ⊗ₜ[k] x) = (r * q) ⊗ₜ[k] ρ a x :=
  rfl

/-- The isomorphism `(K ⊗ B)ᵒᵖ ≃ K ⊗ Bᵒᵖ` of algebras. -/
def opEquiv (B : Type*) [Ring B] [Algebra k B] : (K ⊗[k] B)ᵐᵒᵖ ≃ₐ[K] K ⊗[k] Bᵐᵒᵖ :=
  ((Algebra.TensorProduct.congr (AlgEquiv.toOpposite K K) AlgEquiv.refl).trans
    (Algebra.TensorProduct.opAlgEquiv k K K B)).symm

/-- The comparison of opposite algebras at a pure tensor. -/
@[simp]
theorem opEquiv_op_tmul (r : K) (b : B) : opEquiv K B (op (r ⊗ₜ[k] b)) = r ⊗ₜ[k] op b :=
  rfl

/-- The bimodule `K ⊗ X` over `K ⊗ A` and `K ⊗ B`, with
`(r ⊗ a) · (q ⊗ x) · (p ⊗ b) = r q p ⊗ a x b`. -/
def bimodule (s : Bimodule k A B X) : Bimodule K (K ⊗[k] A) (K ⊗[k] B) (K ⊗[k] X) where
  lsmul := act K s.lsmul
  rsmul := (act K s.rsmul).comp (opEquiv K B).toAlgHom
  lsmul_rsmul a b x := by
    obtain ⟨b, rfl⟩ := op_surjective b
    induction a using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add a₁ a₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | tmul r a =>
      induction b using TensorProduct.induction_on with
      | zero => simp only [op_zero, map_zero, LinearMap.zero_apply]
      | add b₁ b₂ h₁ h₂ => simp only [op_add, map_add, LinearMap.add_apply, h₁, h₂]
      | tmul p b =>
        induction x using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | tmul q x =>
          show (r * (p * q)) ⊗ₜ[k] s.lsmul a (s.rsmul (op b) x) =
            (p * (r * q)) ⊗ₜ[k] s.rsmul (op b) (s.lsmul a x)
          rw [s.lsmul_rsmul, mul_left_comm]

/-- The left action on the extended bimodule at pure tensors. -/
@[simp]
theorem bimodule_lsmul_tmul (s : Bimodule k A B X) (r q : K) (a : A) (x : X) :
    (bimodule K s).lsmul (r ⊗ₜ[k] a) (q ⊗ₜ[k] x) = (r * q) ⊗ₜ[k] s.lsmul a x :=
  rfl

/-- The right action on the extended bimodule at pure tensors. -/
@[simp]
theorem bimodule_rsmul_tmul (s : Bimodule k A B X) (r q : K) (b : B) (x : X) :
    (bimodule K s).rsmul (op (r ⊗ₜ[k] b)) (q ⊗ₜ[k] x) = (r * q) ⊗ₜ[k] s.rsmul (op b) x :=
  rfl

/-- A pure tensor `r ⊗ x` is `r` times `1 ⊗ x`. -/
theorem tmul_eq_smul_one (r : K) (x : X) : r ⊗ₜ[k] x = r • ((1 : K) ⊗ₜ[k] x) := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Two `K`-linear maps out of `K ⊗ X` that agree at the elements `1 ⊗ x` are equal. -/
theorem ext_one_tmul {Q : Type*} [AddCommGroup Q] [Module K Q] {f g : K ⊗[k] X →ₗ[K] Q}
    (h : ∀ x, f ((1 : K) ⊗ₜ[k] x) = g ((1 : K) ⊗ₜ[k] x)) : f = g := by
  refine LinearMap.ext fun p => ?_
  induction p using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | tmul r x => rw [tmul_eq_smul_one, map_smul, map_smul, h]

/-- A `K`-linear map between two bimodules over extended algebras is a map of bimodules as soon as
it commutes with the actions of the elements `1 ⊗ a` and `1 ⊗ b`. -/
theorem isHom_of_one_tmul {P Q : Type*} [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q]
    {u : Bimodule K (K ⊗[k] A) (K ⊗[k] B) P} {v : Bimodule K (K ⊗[k] A) (K ⊗[k] B) Q}
    {f : P →ₗ[K] Q}
    (hl : ∀ (a : A) p, f (u.lsmul ((1 : K) ⊗ₜ[k] a) p) = v.lsmul ((1 : K) ⊗ₜ[k] a) (f p))
    (hr : ∀ (b : B) p, f (u.rsmul (op ((1 : K) ⊗ₜ[k] b)) p) =
      v.rsmul (op ((1 : K) ⊗ₜ[k] b)) (f p)) : IsHom u v f := by
  refine ⟨fun a p => ?_, fun b p => ?_⟩
  · induction a using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add a₁ a₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | tmul r a => 
      rw [tmul_eq_smul_one, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
        map_smul, hl]
  · obtain ⟨b, rfl⟩ := op_surjective b
    induction b using TensorProduct.induction_on with
    | zero => simp only [op_zero, map_zero, LinearMap.zero_apply]
    | add b₁ b₂ h₁ h₂ => simp only [op_add, map_add, LinearMap.add_apply, h₁, h₂]
    | tmul r b =>
      rw [tmul_eq_smul_one, op_smul, map_smul, map_smul, LinearMap.smul_apply,
        LinearMap.smul_apply, map_smul, hr]

/-- The extension of scalars of a map of bimodules is a map of bimodules. -/
theorem baseChange_isHom {s : Bimodule k A B X} {t : Bimodule k A B Y} {f : X →ₗ[k] Y}
    (hf : IsHom s t f) : IsHom (bimodule K s) (bimodule K t) (f.baseChange K) :=
  isHom_of_one_tmul K
    (fun a p => by
      induction p using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add p q hp hq => simp only [map_add, hp, hq]
      | tmul r x => exact congrArg (fun y => ((1 : K) * r) ⊗ₜ[k] y) (hf.1 a x))
    fun b p => by
      induction p using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add p q hp hq => simp only [map_add, hp, hq]
      | tmul r x => exact congrArg (fun y => ((1 : K) * r) ⊗ₜ[k] y) (hf.2 (op b) x)

/-- The extension of scalars of the regular bimodule of `A` is the regular bimodule of `K ⊗ A`. -/
theorem regular_isHom : IsHom (bimodule K (regular k A)) (regular K (K ⊗[k] A)) LinearMap.id :=
  isHom_of_one_tmul K
    (fun a p => by
      induction p using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add p q hp hq => simp only [map_add, hp, hq]
      | tmul r x => exact (Algebra.TensorProduct.tmul_mul_tmul (1 : K) r a x).symm)
    fun b p => by
      induction p using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add p q hp hq => simp only [map_add, hp, hq]
      | tmul r x =>
        exact (congrArg (fun q : K => q ⊗ₜ[k] (x * b)) (mul_comm 1 r)).trans
          (Algebra.TensorProduct.tmul_mul_tmul r (1 : K) x b).symm

section Tensor

variable (s : Bimodule k A B X) (t : Bimodule k B C Y)

/-- The `K`-bilinear map `(q ⊗ x, r ⊗ y) ↦ r q ⊗ (x ⊗ y)`. -/
def tensorHomAux : K ⊗[k] X →ₗ[K] K ⊗[k] Y →ₗ[K] K ⊗[k] Tensor s t :=
  (TensorProduct.mk K (K ⊗[k] X) (K ⊗[k] Y)).compr₂
    ((TensorProduct.lift (tmul s t)).baseChange K ∘ₗ
      (TensorProduct.AlgebraTensorModule.distribBaseChange k K X Y).symm.toLinearMap)

/-- The bilinear map to the extended tensor product at pure tensors. -/
theorem tensorHomAux_tmul (q r : K) (x : X) (y : Y) :
    tensorHomAux K s t (q ⊗ₜ[k] x) (r ⊗ₜ[k] y) = (r * q) ⊗ₜ[k] tmul s t x y :=
  rfl

/-- The bilinear map to the extended tensor product is balanced over `K ⊗ B`. -/
theorem tensorHomAux_balanced (b : K ⊗[k] B) (p : K ⊗[k] X) (q : K ⊗[k] Y) :
    tensorHomAux K s t ((bimodule K s).rsmul (op b) p) q =
      tensorHomAux K s t p ((bimodule K t).lsmul b q) := by
  induction b using TensorProduct.induction_on with
  | zero => simp only [op_zero, map_zero, LinearMap.zero_apply]
  | add b₁ b₂ h₁ h₂ => simp only [op_add, map_add, LinearMap.add_apply, h₁, h₂]
  | tmul a b =>
    induction p using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add p₁ p₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | tmul r x =>
      induction q using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | tmul r' y =>
        rw [bimodule_rsmul_tmul, bimodule_lsmul_tmul, tensorHomAux_tmul, tensorHomAux_tmul,
          tmul_rsmul, mul_left_comm, mul_assoc]

/-- The `K`-linear map `(q ⊗ x) ⊗ (r ⊗ y) ↦ r q ⊗ (x ⊗ y)`. -/
def tensorHom : Tensor (bimodule K s) (bimodule K t) →ₗ[K] K ⊗[k] Tensor s t :=
  Tensor.lift (tensorHomAux K s t) (tensorHomAux_balanced K s t)

/-- The module `(K ⊗ X) ⊗_{K ⊗ B} (K ⊗ Y)` over `k`, by restriction of scalars. -/
abbrev tensorRestrict : Module k (Tensor (bimodule K s) (bimodule K t)) :=
  Module.compHom _ (algebraMap k K)

/-- The tensor product of the extended bimodules is a scalar tower over `k` and `K`. -/
theorem tensorRestrict_isScalarTower :
    letI := tensorRestrict K s t
    IsScalarTower k K (Tensor (bimodule K s) (bimodule K t)) :=
  letI := tensorRestrict K s t
  ⟨fun a r z => by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩

/-- The `K`-linear map `r ⊗ (x ⊗ y) ↦ r ((1 ⊗ x) ⊗ (1 ⊗ y))`. -/
def tensorInv : K ⊗[k] Tensor s t →ₗ[K] Tensor (bimodule K s) (bimodule K t) :=
  letI := tensorRestrict K s t
  haveI := tensorRestrict_isScalarTower K s t
  LinearMap.liftBaseChange K <| Tensor.lift
    (LinearMap.mk₂ k
      (fun x y => tmul (bimodule K s) (bimodule K t) ((1 : K) ⊗ₜ[k] x) ((1 : K) ⊗ₜ[k] y))
      (fun x x' y => by rw [TensorProduct.tmul_add, map_add, LinearMap.add_apply])
      (fun a x y => by
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
        rw [tmul_eq_smul_one, map_smul]
        rfl)
      (fun x y y' => by rw [TensorProduct.tmul_add, map_add])
      (fun a x y => by
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
        rw [tmul_eq_smul_one (k := k) K ((algebraMap k K) a), map_smul]
        rfl))
    (fun b x y => by
      show tmul (bimodule K s) (bimodule K t) ((1 : K) ⊗ₜ[k] s.rsmul (op b) x) ((1 : K) ⊗ₜ[k] y) =
        tmul (bimodule K s) (bimodule K t) ((1 : K) ⊗ₜ[k] x) ((1 : K) ⊗ₜ[k] t.lsmul b y)
      have h := tmul_rsmul (s := bimodule K s) (t := bimodule K t) ((1 : K) ⊗ₜ[k] b)
        ((1 : K) ⊗ₜ[k] x) ((1 : K) ⊗ₜ[k] y)
      rwa [bimodule_rsmul_tmul, bimodule_lsmul_tmul, mul_one] at h)

/-- The inverse of the comparison of tensor products at a pure tensor. -/
theorem tensorInv_tmul (r : K) (x : X) (y : Y) : tensorInv K s t (r ⊗ₜ[k] tmul s t x y) =
    r • tmul (bimodule K s) (bimodule K t) ((1 : K) ⊗ₜ[k] x) ((1 : K) ⊗ₜ[k] y) :=
  rfl

/-- Two `K`-linear maps out of `(K ⊗ X) ⊗_{K ⊗ B} (K ⊗ Y)` that agree at the elements
`(1 ⊗ x) ⊗ (1 ⊗ y)` are equal. -/
theorem tensor_ext {Q : Type*} [AddCommGroup Q] [Module K Q]
    {f g : Tensor (bimodule K s) (bimodule K t) →ₗ[K] Q}
    (h : ∀ x y, f (tmul (bimodule K s) (bimodule K t) ((1 : K) ⊗ₜ[k] x) ((1 : K) ⊗ₜ[k] y)) =
      g (tmul (bimodule K s) (bimodule K t) ((1 : K) ⊗ₜ[k] x) ((1 : K) ⊗ₜ[k] y))) : f = g := by
  refine Tensor.ext (LinearMap.ext₂ fun p q => ?_)
  show f (tmul (bimodule K s) (bimodule K t) p q) = g (tmul (bimodule K s) (bimodule K t) p q)
  induction p using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add p₁ p₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul r x =>
    induction q using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul r' y =>
      rw [tmul_eq_smul_one K r x, tmul_eq_smul_one K r' y]
      simp only [map_smul, LinearMap.smul_apply, h]

/-- Two `K`-linear maps out of `K ⊗ (X ⊗_B Y)` that agree at the elements `1 ⊗ (x ⊗ y)` are
equal. -/
theorem ext_one_tensor {Q : Type*} [AddCommGroup Q] [Module K Q] {f g : K ⊗[k] Tensor s t →ₗ[K] Q}
    (h : ∀ x y, f ((1 : K) ⊗ₜ[k] tmul s t x y) = g ((1 : K) ⊗ₜ[k] tmul s t x y)) : f = g := by
  refine ext_one_tmul K fun z => ?_
  induction z using Tensor.induction_on with
  | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
  | add z w hz hw => rw [TensorProduct.tmul_add, map_add, map_add, hz, hw]
  | tmul x y => exact h x y

/-- The isomorphism `(K ⊗ X) ⊗_{K ⊗ B} (K ⊗ Y) ≃ K ⊗ (X ⊗_B Y)`,
`(q ⊗ x) ⊗ (r ⊗ y) ↦ r q ⊗ (x ⊗ y)`. -/
def tensorEquiv : Tensor (bimodule K s) (bimodule K t) ≃ₗ[K] K ⊗[k] Tensor s t :=
  LinearEquiv.ofLinearMap (tensorHom K s t) (tensorInv K s t)
    (by
      ext x y
      show ((1 : K) • ((1 * 1 : K) ⊗ₜ[k] tmul s t x y)) = (1 : K) ⊗ₜ[k] tmul s t x y
      rw [one_smul, one_mul])
    (tensor_ext K s t fun x y => by
      show (1 * 1 : K) • tmul (bimodule K s) (bimodule K t) ((1 : K) ⊗ₜ[k] x) ((1 : K) ⊗ₜ[k] y) = _
      rw [one_mul, one_smul]
      rfl)

/-- The comparison of tensor products at a pure tensor. -/
theorem tensorEquiv_tmul (q r : K) (x : X) (y : Y) :
    tensorEquiv K s t (tmul (bimodule K s) (bimodule K t) (q ⊗ₜ[k] x) (r ⊗ₜ[k] y)) =
      (r * q) ⊗ₜ[k] tmul s t x y :=
  rfl

/-- The inverse comparison of tensor products at a pure tensor. -/
theorem tensorEquiv_symm_tmul (r : K) (x : X) (y : Y) :
    (tensorEquiv K s t).symm (r ⊗ₜ[k] tmul s t x y) =
      r • tmul (bimodule K s) (bimodule K t) ((1 : K) ⊗ₜ[k] x) ((1 : K) ⊗ₜ[k] y) :=
  rfl

/-- The isomorphism `(K ⊗ X) ⊗_{K ⊗ B} (K ⊗ Y) ≃ K ⊗ (X ⊗_B Y)` is a map of bimodules. -/
theorem tensorEquiv_isHom :
    IsHom ((bimodule K s).tensor (bimodule K t)) (bimodule K (s.tensor t))
      (tensorEquiv K s t).toLinearMap :=
  isHom_of_one_tmul K
    (fun a p => LinearMap.congr_fun
      (f := (tensorEquiv K s t).toLinearMap ∘ₗ
        ((bimodule K s).tensor (bimodule K t)).lsmul ((1 : K) ⊗ₜ[k] a))
      (g := (bimodule K (s.tensor t)).lsmul ((1 : K) ⊗ₜ[k] a) ∘ₗ (tensorEquiv K s t).toLinearMap)
      (tensor_ext K s t fun x y => by
        show (1 * (1 * 1) : K) ⊗ₜ[k] tmul s t (s.lsmul a x) y =
          (1 * (1 * 1) : K) ⊗ₜ[k] tmul s t (s.lsmul a x) y
        rfl) p)
    fun c p => LinearMap.congr_fun
      (f := (tensorEquiv K s t).toLinearMap ∘ₗ
        ((bimodule K s).tensor (bimodule K t)).rsmul (op ((1 : K) ⊗ₜ[k] c)))
      (g := (bimodule K (s.tensor t)).rsmul (op ((1 : K) ⊗ₜ[k] c)) ∘ₗ
        (tensorEquiv K s t).toLinearMap)
      (tensor_ext K s t fun x y => by
        show (1 * 1 * 1 : K) ⊗ₜ[k] tmul s t x (t.rsmul (op c) y) =
          (1 * (1 * 1) : K) ⊗ₜ[k] tmul s t x (t.rsmul (op c) y)
        rw [mul_assoc]) p

end Tensor

end FurtherTheory.MoritaBaseChange
