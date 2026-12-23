/-
The braided antipode of a quasitriangular Hopf algebra in terms of the Drinfeld element.
-/
import Canon.Lemmas.Hopf.BraidedAntipode
import Canon.Lemmas.Hopf.Drinfeld

/-!
# The braided antipode and the Drinfeld element

Let `A` be a Hopf algebra over `k` with antipode `S`, adjoint action `▷` and a universal R-matrix
`R = ∑ α ⊗ β`, with Drinfeld element `u = ∑ S(β) α`. The braided antipode `S̲ z = ∑ β S(α ▷ z)`
of the transmutation of `A` is also

`S̲ z = u⁻¹ ∑ S(β) S(z) α`.

## Main results

* `Hopf.braidedAntipode_eq_antipodeTwist`: `S̲_T z` is computed from `(Δ ⊗ id)(T)`.
* `Hopf.IsUniversalRMatrix.braidedAntipode_apply`: the displayed formula.
-/

open Coalgebra HopfAlgebra TensorProduct

namespace Hopf

variable {k : Type*} {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- `S(∑ p y S(q)) = ∑ S²(q) S(y) S(p)`: the antipode of the map that gives the adjoint
action. -/
theorem antipode_adjointAux (y : A) (P : A ⊗[k] A) :
    antipode k (adjointAux k y P) =
      antipodeSandwich k (TensorProduct.map (antipode k) (antipode k) P) (antipode k y) := by
  induction P using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp [antipode_mul_antidistrib, mul_assoc]
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]

variable (k) in
/-- The linear map `(p ⊗ q) ⊗ b ↦ b S²(q) y S(p)`. -/
noncomputable def antipodeTwist (y : A) : (A ⊗[k] A) ⊗[k] A →ₗ[k] A :=
  LinearMap.mul' k A ∘ₗ (TensorProduct.comm k A A).toLinearMap ∘ₗ
    ((antipodeSandwich k).flip y ∘ₗ TensorProduct.map (antipode k) (antipode k)).rTensor A

/-- The value of `Hopf.antipodeTwist` on a pure tensor. -/
theorem antipodeTwist_tmul (y : A) (P : A ⊗[k] A) (b : A) :
    antipodeTwist k y (P ⊗ₜ[k] b) =
      b * antipodeSandwich k (TensorProduct.map (antipode k) (antipode k) P) y := by
  simp [antipodeTwist]

/-- The map `z ↦ ∑ β S(α ▷ z)` attached to a two-tensor `T = ∑ α ⊗ β` is computed from
`(Δ ⊗ id)(T)`. -/
theorem braidedAntipode_eq_antipodeTwist (T : A ⊗[k] A) (z : A) :
    braidedAntipode k T z =
      antipodeTwist k (antipode k z) ((comul (R := k) (A := A)).rTensor A T) := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [braidedAntipode_tmul, LinearMap.rTensor_tmul, antipodeTwist_tmul, ← antipode_adjointAux,
      ← adjoint_apply]
    rfl
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- For a universal R-matrix `R = ∑ α ⊗ β` with Drinfeld element `u`, the braided antipode is
`S̲ z = u⁻¹ ∑ S(β) S(z) α`. -/
theorem IsUniversalRMatrix.braidedAntipode_apply {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R)
    (z : A) :
    braidedAntipode k R z =
      Ring.inverse (drinfeldElement k R) * antipodeSandwich k R (antipode k z) := by
  have hD : ∀ x : A,
      x * drinfeldInvMap k R = drinfeldInvMap k R * antipode k (antipode k x) := by
    intro x
    rw [hR.antipode_antipode_eq, drinfeldElement_eq, ← mul_assoc, ← mul_assoc,
      hR.drinfeldInvMap_mul_drinfeldMap, one_mul]
  rw [braidedAntipode_eq_antipodeTwist, hR.comul_fst, hR.inverse_drinfeldElement]
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset R
  have h1 : drinfeldInvMap k R = ∑ j ∈ s, j.2 * antipode k (antipode k j.1) := by
    conv_lhs => rw [hs]
    simp only [map_sum, drinfeldInvMap_tmul]
  have h2 : antipodeTwist k (antipode k z) (leg13 k R * leg23 k R) =
      ∑ i ∈ s, i.2 * drinfeldInvMap k R * antipode k z * antipode k i.1 := by
    rw [h1]
    conv_lhs => rw [hs]
    simp only [map_sum, leg13_tmul, leg23_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul, antipodeTwist_tmul, TensorProduct.map_tmul, antipodeSandwich_tmul,
      Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have h3 : antipodeSandwich k R (antipode k z) =
      ∑ i ∈ s, antipode k (antipode k i.2) * antipode k z * antipode k i.1 := by
    conv_lhs => rw [← hR.map_antipode, hs]
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.sum_apply, antipodeSandwich_tmul]
  rw [h2, h3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hD, mul_assoc, mul_assoc, mul_assoc]

end Hopf
