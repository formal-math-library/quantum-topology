/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Coordinates on a tensor product of coordinatised spaces

Maps of two spaces into functions on finite types give a map of their tensor product into
functions on the pairs, under which a tensor product of maps becomes the Kronecker product of
their matrices; if the two maps have left inverses, so has this one.
-/

open scoped TensorProduct Kronecker
open Matrix

namespace HQFT.StateSum

variable {K : Type*} [CommSemiring K] {A B A' B' : Type*} [AddCommMonoid A] [Module K A]
  [AddCommMonoid B] [Module K B] [AddCommMonoid A'] [Module K A'] [AddCommMonoid B'] [Module K B']
  {α β α' β' : Type*}

/-- The coordinates of a tensor: the product of the coordinates of the factors. -/
noncomputable def coordProd (f : A →ₗ[K] (α → K)) (g : B →ₗ[K] (β → K)) :
    A ⊗[K] B →ₗ[K] (α × β → K) :=
  TensorProduct.lift
    (LinearMap.mk₂ K (fun a b p => f a p.1 * g b p.2)
      (fun a₁ a₂ b => by ext p; simp [add_mul])
      (fun c a b => by ext p; simp [mul_assoc])
      (fun a b₁ b₂ => by ext p; simp [mul_add])
      fun c a b => by ext p; simp [mul_left_comm])

/-- The coordinates of a pure tensor. -/
@[simp]
theorem coordProd_tmul (f : A →ₗ[K] (α → K)) (g : B →ₗ[K] (β → K)) (a : A) (b : B) (p : α × β) :
    coordProd f g (a ⊗ₜ b) p = f a p.1 * g b p.2 :=
  rfl

variable [Fintype α] [Fintype β]

/-- The Kronecker product acts on a product vector factor by factor. -/
theorem kronecker_mulVec_mul (P : Matrix α' α K) (Q : Matrix β' β K) (v : α → K) (w : β → K)
    (p : α' × β') :
    ((P ⊗ₖ Q) *ᵥ fun q => v q.1 * w q.2) p = (P *ᵥ v) p.1 * (Q *ᵥ w) p.2 := by
  simp only [mulVec, dotProduct]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [kroneckerMap_apply]
  ring

/-- A tensor product of maps is, in coordinates, the Kronecker product of their matrices. -/
theorem coordProd_map (f : A →ₗ[K] (α → K)) (g : B →ₗ[K] (β → K)) (f' : A' →ₗ[K] (α' → K))
    (g' : B' →ₗ[K] (β' → K)) (S : A →ₗ[K] A') (T : B →ₗ[K] B') (P : Matrix α' α K)
    (Q : Matrix β' β K) (hS : ∀ a, f' (S a) = P *ᵥ f a) (hT : ∀ b, g' (T b) = Q *ᵥ g b)
    (t : A ⊗[K] B) :
    coordProd f' g' (TensorProduct.map S T t) = (P ⊗ₖ Q) *ᵥ coordProd f g t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp [map_add, mulVec_add, hs, ht]
  | tmul a b =>
    ext p
    have h : coordProd f g (a ⊗ₜ b) = fun q => f a q.1 * g b q.2 := rfl
    rw [h, kronecker_mulVec_mul, ← hS, ← hT]
    simp

open Classical in
/-- The map back from coordinates of pairs, given maps back from those of the factors. -/
noncomputable def coordProdBack (f : (α → K) →ₗ[K] A) (g : (β → K) →ₗ[K] B) :
    (α × β → K) →ₗ[K] A ⊗[K] B where
  toFun v := ∑ p : α × β, v p • (f (Pi.single p.1 1) ⊗ₜ[K] g (Pi.single p.2 1))
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum, mul_smul]

open Classical in
/-- The map back undoes the coordinates when it does so on both factors. -/
theorem coordProdBack_coordProd (f : A →ₗ[K] (α → K)) (g : B →ₗ[K] (β → K))
    (f' : (α → K) →ₗ[K] A) (g' : (β → K) →ₗ[K] B) (hf : ∀ a, f' (f a) = a)
    (hg : ∀ b, g' (g b) = b) (t : A ⊗[K] B) : coordProdBack f' g' (coordProd f g t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp [map_add, hs, ht]
  | tmul a b =>
    have ha : a = ∑ i, f a i • f' (Pi.single i 1) := by
      conv_lhs => rw [← hf a, pi_eq_sum_univ' (f a)]
      simp only [map_sum, map_smul]
    have hb : b = ∑ j, g b j • g' (Pi.single j 1) := by
      conv_lhs => rw [← hg b, pi_eq_sum_univ' (g b)]
      simp only [map_sum, map_smul]
    conv_rhs => rw [ha, hb, TensorProduct.sum_tmul]
    simp only [TensorProduct.tmul_sum]
    change ∑ p : α × β, (f a p.1 * g b p.2) • (f' (Pi.single p.1 1) ⊗ₜ[K] g' (Pi.single p.2 1)) = _
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← TensorProduct.smul_tmul_smul]

/-- The coordinates of what comes back are the Kronecker product applied. -/
theorem coordProd_coordProdBack (f : A →ₗ[K] (α' → K)) (g : B →ₗ[K] (β' → K))
    (f' : (α → K) →ₗ[K] A) (g' : (β → K) →ₗ[K] B) (P : Matrix α' α K) (Q : Matrix β' β K)
    (hf : ∀ v, f (f' v) = P *ᵥ v) (hg : ∀ v, g (g' v) = Q *ᵥ v) (v : α × β → K) :
    coordProd f g (coordProdBack f' g' v) = (P ⊗ₖ Q) *ᵥ v := by
  classical
  ext p
  change coordProd f g (∑ q : α × β, v q • (f' (Pi.single q.1 1) ⊗ₜ[K] g' (Pi.single q.2 1))) p = _
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coordProd_tmul, hf,
    hg]
  simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [kroneckerMap_apply]
  exact mul_comm _ _

/-- The coordinates are injective when both factors have maps back. -/
theorem coordProd_injective (f : A →ₗ[K] (α → K)) (g : B →ₗ[K] (β → K))
    (f' : (α → K) →ₗ[K] A) (g' : (β → K) →ₗ[K] B) (hf : ∀ a, f' (f a) = a)
    (hg : ∀ b, g' (g b) = b) : Function.Injective (coordProd f g) :=
  Function.LeftInverse.injective (coordProdBack_coordProd f g f' g' hf hg)

omit [Fintype α] [Fintype β] in
/-- The coordinates of the flipped tensor. -/
theorem coordProd_comm (f : A →ₗ[K] (α → K)) (g : B →ₗ[K] (β → K)) (t : A ⊗[K] B) (p : β × α) :
    coordProd g f (TensorProduct.comm K A B t) p = coordProd f g t p.swap := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp [map_add, hs, ht]
  | tmul a b => simp [mul_comm]

omit [Fintype α] [Fintype β] in
/-- The coordinates of a regrouped tensor. -/
theorem coordProd_assoc {C γ : Type*} [AddCommMonoid C] [Module K C] (f : A →ₗ[K] (α → K))
    (g : B →ₗ[K] (β → K)) (h : C →ₗ[K] (γ → K)) (z : (A ⊗[K] B) ⊗[K] C) (a : α) (b : β)
    (c : γ) :
    coordProd f (coordProd g h) (TensorProduct.assoc K A B C z) (a, (b, c)) =
      coordProd (coordProd f g) h z ((a, b), c) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add s s' hs hs' => simp [map_add, hs, hs']
  | tmul q r =>
    induction q using TensorProduct.induction_on with
    | zero => simp [TensorProduct.zero_tmul]
    | add s s' hs hs' =>
      simp only [TensorProduct.add_tmul, map_add, Pi.add_apply] at hs hs' ⊢
      rw [hs, hs']
    | tmul i j => simp [mul_assoc]

end HQFT.StateSum
