/-
The laws of a Hopf triplet for the pairings given by maps of the dual of `H` and of `H` into a
Hopf algebra `K`.
-/
import Canon.Hopf.Triplet
import Canon.Lemmas.Hopf.FormPairings
import Mathlib.RingTheory.Bialgebra.Hom

/-!
# Triplets from maps into a Hopf algebra

Let `H` and `K` be finite-dimensional Hopf algebras and let `f₁ : H* → K`, `f₂ : H → K` be
linear maps.  If `f₁` is a map of Hopf algebras from `H*cop`, `f₂` one from `H`, and
`∑ f₂(h₁) f₁(f (h₂ ·)) = ∑ f₁(f (· h₁)) f₂(h₂)`, then the evaluation and the two pairings given
by `f₂` and `f₁` form a Hopf triplet on `H*cop,op`, `Hcop`, `K*`
(`Hopf.isTriplet_of_maps`).  Both a morphism out of the Drinfeld double and a universal
R-matrix give such maps.
-/

open TensorProduct Coalgebra

noncomputable section

namespace Hopf

universe u

variable {k H K : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  [Ring K] [HopfAlgebra k K] [FiniteDimensional k K]

/-- The evaluation is a doublet pairing. -/
theorem isDoubletPairing_evalPairing :
    IsDoubletPairing (evalPairing (k := k) (H := H)) where
  mul_left x y b := mul'_map_comm_comul_eval (k := k) (H := H) x y b
  mul_right x b c :=
    mul'_map_comm_dual_comul (k := k) (H := H) x LinearMap.id LinearMap.id b c
  one_left b := Dual.one_apply (R := k) (H := H) b
  one_right x := rfl

/-- A map of Hopf algebras `f₂ : H → K` gives a doublet pairing on `Hcop × K*`. -/
theorem isDoubletPairing_rightPairing (f₂ : H →ₗ[k] K)
    (hmul : ∀ x y, f₂ (x * y) = f₂ x * f₂ y) (hone : f₂ 1 = 1)
    (hcomul : ∀ x, Coalgebra.comul (R := k) (f₂ x) = TensorProduct.map f₂ f₂ (Coalgebra.comul x))
    (hcounit : ∀ x, Coalgebra.counit (R := k) (f₂ x) = Coalgebra.counit (R := k) x) :
    IsDoubletPairing (rightPairing f₂) where
  mul_left x y b :=
    have h : ∀ (x y : H) (b : Dual k K), Dual.linearEquiv k K b (f₂ (x * y)) =
        LinearMap.mul' k k (TensorProduct.map
          ((LinearMap.applyₗ (f₂ x)) ∘ₗ (Dual.linearEquiv k K).toLinearMap)
          ((LinearMap.applyₗ (f₂ y)) ∘ₗ (Dual.linearEquiv k K).toLinearMap)
          (Dual.comul k K b)) := fun x y b => by
      rw [hmul, mul'_map_dual_comul]
      rfl
    h x y b
  mul_right x b c :=
    have h : ∀ (x : H) (b c : Dual k K), Dual.linearEquiv k K (b * c) (f₂ x) =
        LinearMap.mul' k k (TensorProduct.map (Dual.linearEquiv k K c ∘ₗ f₂)
          (Dual.linearEquiv k K b ∘ₗ f₂)
          (TensorProduct.comm k H H (Coalgebra.comul (R := k) x))) := fun x b c => by
      rw [mul'_map_comm]
      exact mul_apply_map f₂ b c x _ (hcomul x)
    h x b c
  one_left b :=
    have h : ∀ b : Dual k K, Dual.linearEquiv k K b (f₂ 1) = b 1 := fun b => by rw [hone]; rfl
    h b
  one_right x := (Dual.one_apply (R := k) (H := K) (f₂ x)).trans (hcounit x)

/-- A map of Hopf algebras `f₁ : H*cop → K` gives a doublet pairing on `K* × H*cop,op`. -/
theorem isDoubletPairing_leftPairing (f₁ : Dual k H →ₗ[k] K)
    (hmul : ∀ x y, f₁ (x * y) = f₁ x * f₁ y) (hone : f₁ 1 = 1)
    (hcomul : ∀ x, Coalgebra.comul (R := k) (f₁ x) =
      TensorProduct.map f₁ f₁ (TensorProduct.comm k _ _ (Dual.comul k H x)))
    (hcounit : ∀ x, Coalgebra.counit (R := k) (f₁ x) = Dual.counit k H x) :
    IsDoubletPairing (leftPairing f₁) where
  mul_left x y b :=
    have h : ∀ (x y : Dual k K) (b : Dual k H), Dual.linearEquiv k K (x * y) (f₁ b) =
        LinearMap.mul' k k (TensorProduct.map (Dual.linearEquiv k K x ∘ₗ f₁)
          (Dual.linearEquiv k K y ∘ₗ f₁)
          (TensorProduct.comm k (Dual k H) (Dual k H) (Dual.comul k H b))) := fun x y b =>
      mul_apply_map f₁ x y b _ (hcomul b)
    h x y b
  mul_right x b c :=
    have h : ∀ (x : Dual k K) (b c : Dual k H), Dual.linearEquiv k K x (f₁ (c * b)) =
        LinearMap.mul' k k (TensorProduct.map
          ((LinearMap.applyₗ (f₁ c)) ∘ₗ (Dual.linearEquiv k K).toLinearMap)
          ((LinearMap.applyₗ (f₁ b)) ∘ₗ (Dual.linearEquiv k K).toLinearMap)
          (Dual.comul k K x)) := fun x b c => by
      rw [hmul, mul'_map_dual_comul]
      rfl
    h x b c
  one_left b := (Dual.one_apply (R := k) (H := K) (f₁ b)).trans (hcounit b)
  one_right x :=
    have h : ∀ x : Dual k K, Dual.linearEquiv k K x (f₁ 1) = x 1 := fun x => by rw [hone]; rfl
    h x

/-- **Two maps of Hopf algebras with the relation of the Drinfeld double give a triplet.** -/
theorem isTriplet_of_maps (f₁ : Dual k H →ₗ[k] K) (f₂ : H →ₗ[k] K)
    (h₁mul : ∀ x y, f₁ (x * y) = f₁ x * f₁ y) (h₁one : f₁ 1 = 1)
    (h₁comul : ∀ x, Coalgebra.comul (R := k) (f₁ x) =
      TensorProduct.map f₁ f₁ (TensorProduct.comm k _ _ (Dual.comul k H x)))
    (h₁counit : ∀ x, Coalgebra.counit (R := k) (f₁ x) = Dual.counit k H x)
    (h₂mul : ∀ x y, f₂ (x * y) = f₂ x * f₂ y) (h₂one : f₂ 1 = 1)
    (h₂comul : ∀ x, Coalgebra.comul (R := k) (f₂ x) = TensorProduct.map f₂ f₂ (Coalgebra.comul x))
    (h₂counit : ∀ x, Coalgebra.counit (R := k) (f₂ x) = Coalgebra.counit (R := k) x)
    (hrel : ∀ (f : Dual k H) (h : H) {κ : Type u} (n : Finset κ) (u v : κ → H),
      ∑ j ∈ n, u j ⊗ₜ[k] v j = Coalgebra.comul h →
        ∑ j ∈ n, f₂ (u j) * f₁ (translate k (v j) 1 f) =
          ∑ j ∈ n, f₁ (translate k 1 (u j) f) * f₂ (v j)) :
    IsTriplet (evalPairing (k := k) (H := H)) (rightPairing f₂) (leftPairing f₁) where
  isDoubletPairing_fst := isDoubletPairing_evalPairing
  isDoubletPairing_snd := isDoubletPairing_rightPairing f₂ h₂mul h₂one h₂comul h₂counit
  isDoubletPairing_trd := isDoubletPairing_leftPairing f₁ h₁mul h₁one h₁comul h₁counit
  compat a b c :=
    sum_pairings_eq (k := k) (H := H) (K := K) f₁ f₂ a (ℛ k a).index (ℛ k a).left (ℛ k a).right
      (sum_tmul_swap (k := k) (M := Dual k H) (ℛ k a).index (ℛ k a).left (ℛ k a).right _
        (ℛ k a).eq)
      (ℛ k b).index (ℛ k b).left (ℛ k b).right
      (hrel a b (ℛ k b).index (ℛ k b).right (ℛ k b).left
        (sum_tmul_swap (k := k) (M := H) (ℛ k b).index (ℛ k b).left (ℛ k b).right _ (ℛ k b).eq))
      c (ℛ k c).index (ℛ k c).left (ℛ k c).right (ℛ k c).eq

end Hopf
