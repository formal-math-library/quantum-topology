/-
The Drinfeld double of a doublet of involutory Hopf algebras, by the tensors of a crossing.
-/
import Canon.Lemmas.HandleCalculus.CCC.TripleCode.Doublet
import Canon.Lemmas.FurtherNotions.HopfTriplet.DoubleMaps

/-!
# The double of an involutory doublet

Chaidez, Cotler and Cui build the product and the antipode of the Drinfeld double of an involutory
Hopf doublet from the tensor `T : a ⊗ b ↦ ∑ P a₁ b₂ • a₂ ⊗ b₁`, its inverse and the antipodes.
This file shows that the double of `Canon.Lemmas.FurtherNotions.HopfTriplet.Double` is theirs.

## Main definitions

* `FurtherNotions.crossing P`: the tensor `T`.
* `FurtherNotions.doubleCrossing P`: the tensor `U`, made from `T`, its inverse and the antipodes.

## Main results

* `FurtherNotions.straighten_eq_doubleCrossing`: in the involutory case `U` is the map that straightens
  the products of the double.
* `FurtherNotions.DoubletDouble.of_mul_of_eq_doubleCrossing`,
  `FurtherNotions.DoubletDouble.antipode_eq_doubleCrossing`: the product and the antipode by `U`.
* `FurtherNotions.isInvolutory_op`, `FurtherNotions.isInvolutory_cop`: the opposite and the co-opposite of
  an involutory Hopf algebra are involutory, with the same antipode.
-/

open TensorProduct Coalgebra HopfAlgebra WithConv Hopf

noncomputable section

namespace FurtherNotions

variable {k A B : Type*} [Field k] [Ring A] [HopfAlgebra k A] [Ring B] [HopfAlgebra k B]

/-- The tensor `T : a ⊗ b ↦ ∑ P a₁ b₂ • a₂ ⊗ b₁` of a crossing.  With `P ∘ S` for `P` it is the
inverse tensor. -/
def crossing (P : A →ₗ[k] B →ₗ[k] k) : A ⊗[k] B →ₗ[k] A ⊗[k] B :=
  (TensorProduct.lid k _).toLinearMap ∘ₗ TensorProduct.map (TensorProduct.lift P) LinearMap.id ∘ₗ
    (TensorProduct.tensorTensorTensorComm k A A B B).toLinearMap ∘ₗ
      TensorProduct.map comul ((TensorProduct.comm k B B).toLinearMap ∘ₗ comul)

/-- The tensor of a crossing, for any expressions of the two coproducts as sums. -/
theorem crossing_tmul (P : A →ₗ[k] B →ₗ[k] k) {ι κ : Type*} {a : A} {b : B} {s : Finset ι}
    {l r : ι → A} (ha : ∑ i ∈ s, l i ⊗ₜ[k] r i = comul a) {t : Finset κ} {m n : κ → B}
    (hb : ∑ j ∈ t, m j ⊗ₜ[k] n j = comul b) :
    crossing P (a ⊗ₜ b) = ∑ i ∈ s, ∑ j ∈ t, P (l i) (n j) • r i ⊗ₜ m j := by
  simp only [crossing, LinearMap.comp_apply, TensorProduct.map_tmul, ← ha, ← hb, map_sum,
    TensorProduct.sum_tmul, TensorProduct.tmul_sum]
  rw [Finset.sum_comm]
  rfl

/-- The tensor `U = (S ⊗ 1) ∘ T ∘ (S ⊗ S) ∘ T⁻¹ ∘ (1 ⊗ S)` of two crossings. -/
def doubleCrossing (P : A →ₗ[k] B →ₗ[k] k) : A ⊗[k] B →ₗ[k] A ⊗[k] B :=
  (antipode k).rTensor B ∘ₗ crossing P ∘ₗ TensorProduct.map (antipode k) (antipode k) ∘ₗ
    crossing (P ∘ₗ antipode k) ∘ₗ (antipode k).lTensor A

/-- For involutory algebras the two crossings straighten the products of the double. -/
theorem straighten_eq_doubleCrossing {P : A →ₗ[k] B →ₗ[k] k} (h : IsDoubletPairing P)
    (hA : IsInvolutory k A) (hB : IsInvolutory k B) : straighten P = doubleCrossing P := by
  refine TensorProduct.ext' fun a b => ?_
  have e : ∀ (x : A) (y : B), (toConv LinearMap.id * scalarMap _ (pairingFormInv P) :
      WithConv (A ⊗[k] B →ₗ[k] A ⊗[k] B)) (x ⊗ₜ y) =
      (antipode k).rTensor B (crossing P (antipode k x ⊗ₜ y)) := fun x y => by
    rw [crossing_tmul P (comul_antipode_eq_sum _ _ _ (ℛ k x).eq.symm).symm (ℛ k y).eq,
      convMul_tmul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [scalarMap_apply, ← Algebra.commutes, ← Algebra.smul_def, map_smul, LinearMap.rTensor_tmul,
      hA]
    rfl
  change ((scalarMap _ (pairingForm P) * toConv LinearMap.id * scalarMap _ (pairingFormInv P)) :
    WithConv (A ⊗[k] B →ₗ[k] A ⊗[k] B)) (a ⊗ₜ b) = _
  rw [mul_assoc, convMul_tmul]
  simp only [e]
  simp only [doubleCrossing, LinearMap.comp_apply, LinearMap.lTensor_tmul]
  rw [crossing_tmul (P ∘ₗ antipode k) (ℛ k a).eq
    (comul_antipode_eq_sum _ _ _ (ℛ k b).eq.symm).symm]
  simp only [map_sum, map_smul, TensorProduct.map_tmul, hB _]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [scalarMap_apply, ← Algebra.smul_def, LinearMap.comp_apply,
    HandleCalculus.apply_antipode_eq h hB, hB]
  rfl

/-- The product of the double of an involutory doublet, by the two crossings. -/
theorem DoubletDouble.of_mul_of_eq_doubleCrossing {P : A →ₗ[k] B →ₗ[k] k} (h : IsDoubletPairing P)
    (hA : IsInvolutory k A) (hB : IsInvolutory k B) (a : A) (b : B) (a' : A) (b' : B) :
    of h (a ⊗ₜ b) * of h (a' ⊗ₜ b') =
      of h ((a ⊗ₜ 1) * doubleCrossing P (a' ⊗ₜ b) * (1 ⊗ₜ b')) :=
  straighten_eq_doubleCrossing h hA hB ▸ of_mul_of h a b a' b'

/-- The antipode of the double of an involutory doublet, by the two crossings. -/
theorem DoubletDouble.antipode_eq_doubleCrossing {P : A →ₗ[k] B →ₗ[k] k} (h : IsDoubletPairing P)
    (hA : IsInvolutory k A) (hB : IsInvolutory k B) (a : A) (b : B) :
    antipode k (of h (a ⊗ₜ b)) = of h (doubleCrossing P (antipode k a ⊗ₜ antipode k b)) :=
  (antipode_of_tmul h a b).trans
    ((inr_mul_inl h _ _).trans (straighten_eq_doubleCrossing h hA hB ▸ rfl))

section OpCop

variable [FiniteDimensional k A]

/-- The co-opposite of an involutory algebra has the same antipode. -/
theorem antipode_cop (hA : IsInvolutory k A) (a : A) :
    antipode k (A := Cop k A) a = antipode k (A := A) a := by
  have h := DrinfeldDouble.antipodeInv_antipode k A (antipode k a)
  rwa [hA] at h

/-- The opposite of an involutory algebra has the same antipode. -/
theorem antipode_op (hA : IsInvolutory k A) (a : A) :
    antipode k (A := Op k A) a = antipode k (A := A) a :=
  have h : IsInvolutory k (OpCop k A) := hA
  antipode_cop h a

/-- The co-opposite of an involutory algebra is involutory. -/
theorem isInvolutory_cop (hA : IsInvolutory k A) : IsInvolutory k (Cop k A) := fun a =>
  (antipode_cop hA _).trans ((congrArg (antipode k (A := A)) (antipode_cop hA a)).trans (hA a))

/-- The opposite of an involutory algebra is involutory. -/
theorem isInvolutory_op (hA : IsInvolutory k A) : IsInvolutory k (Op k A) :=
  have h : IsInvolutory k (OpCop k A) := hA
  isInvolutory_cop h

end OpCop

end FurtherNotions
