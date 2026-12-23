/-
A right integral on a Hopf algebra that is not unimodular vanishes on the centre, when the fourth
power of the antipode is the identity.
-/
import Canon.Lemmas.Hopf.IntegralField

/-!
# Right integrals at central elements and unimodularity

Let `H` be a finite-dimensional Hopf algebra over a field, with antipode `S`, and suppose that
`S⁴ = id`; this holds when `H` is commutative or cocommutative, and in Sweedler's and Nichols'
Hopf algebras.  If a right integral `φ` on `H` does not vanish at some central element, then `H`
is unimodular.

The proof is Radford's formula for the left integral `σ = φ ∘ S`: with `α` the distinguished
character of `H`, `σ ((∑ α x₂ • x₁) * y) = σ (y * S² x)`.  For a central element `w` and any `h`,
the sum `∑ σ ((∑ α h₃ • h₂) * w * S³ h₁)` is `α h • σ w` by `∑ h₂ * S³ h₁ = ε h`, which uses
`S⁴ = id`, and it is `ε h • σ w` by the formula and `∑ S h₁ * h₂ = ε h`.  So `α = ε` as soon as
`σ w ≠ 0`.

## Main results

* `Hopf.isUnimodular_of_rightIntegralOn_central_ne_zero`
-/

open Coalgebra HopfAlgebra TensorProduct

namespace Hopf

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

/-- If `S⁴ = id`, then `∑ b₂ * S³ b₁ = ε b` for every `b`, with `Δ b = ∑ b₁ ⊗ b₂`. -/
theorem sum_mul_antipode_cube_eq_smul
    (hS : ∀ x : H, antipode k (antipode k (antipode k (antipode k x))) = x) (b : H) :
    ∑ i ∈ (ℛ k b).index,
        (ℛ k b).right i * antipode k (antipode k (antipode k ((ℛ k b).left i))) =
      counit (R := k) b • (1 : H) := by
  have h := congrArg (fun y => antipode k (antipode k (antipode k y)))
    (sum_mul_antipode_eq_smul (ℛ k b))
  simp only [map_sum, map_smul, antipode_mul_antidistrib, antipode_one, hS] at h
  exact h

variable [FiniteDimensional k H]

/-- Let `H` be a finite-dimensional Hopf algebra over a field whose antipode `S` satisfies
`S⁴ = id`.  If a right integral `φ` on `H` does not vanish at some central element `z`, then `H`
is unimodular. -/
theorem isUnimodular_of_rightIntegralOn_central_ne_zero
    (hS : ∀ x : H, antipode k (antipode k (antipode k (antipode k x))) = x)
    {φ : H →ₗ[k] k} (hφ : IsRightIntegralOn k φ) {z : H} (hz : ∀ x : H, z * x = x * z)
    (hφz : φ z ≠ 0) : IsUnimodular k H := by
  have hσ : IsLeftIntegralOn k (φ ∘ₗ (antipode k : H →ₗ[k] H)) :=
    isLeftIntegralOn_comp_antipode_iff.2 hφ
  obtain ⟨Λ, hΛ0, hΛ⟩ := exists_isLeftIntegral_ne_zero k H
  obtain ⟨α, hα⟩ := hΛ.exists_algHom_mul hΛ0
  rw [isUnimodular_iff_algHom_eq_counit hΛ hΛ0 hα]
  intro h
  -- the central element `w = S³ z`, with `σ w = φ z`
  have hS3 : ∀ a b : H, antipode k (antipode k (antipode k (a * b))) =
      antipode k (antipode k (antipode k b)) * antipode k (antipode k (antipode k a)) :=
    fun a b => by simp only [antipode_mul_antidistrib]
  have hS2 : ∀ a b : H, antipode k (antipode k (a * b)) =
      antipode k (antipode k a) * antipode k (antipode k b) :=
    fun a b => by simp only [antipode_mul_antidistrib]
  set w : H := antipode k (antipode k (antipode k z)) with hw
  have hwc : ∀ x : H, w * x = x * w := fun x => by
    conv_lhs => rw [← hS x]
    conv_rhs => rw [← hS x]
    rw [hw, ← hS3, ← hS3, hz]
  have hσw : (φ ∘ₗ (antipode k : H →ₗ[k] H)) w = φ z := by
    rw [LinearMap.comp_apply, hw, hS]
  set σ : H →ₗ[k] k := φ ∘ₗ (antipode k : H →ₗ[k] H) with hσdef
  -- the sum, computed with Radford's formula
  have h2 : ∑ j ∈ (ℛ k h).index,
      σ (TensorProduct.rid k H (α.toLinearMap.lTensor H (comul ((ℛ k h).right j))) *
        (w * antipode k (antipode k (antipode k ((ℛ k h).left j))))) =
      counit (R := k) h * σ w := by
    have e : ∀ j, σ (TensorProduct.rid k H (α.toLinearMap.lTensor H (comul ((ℛ k h).right j))) *
        (w * antipode k (antipode k (antipode k ((ℛ k h).left j))))) =
        σ (w * antipode k (antipode k (antipode k ((ℛ k h).left j) * (ℛ k h).right j))) :=
      fun j => by
        rw [hσ.mul_comm_of_algHom hΛ hΛ0 hα, hS2, mul_assoc]
    rw [Finset.sum_congr rfl fun j _ => e j, ← map_sum, ← Finset.mul_sum, ← map_sum, ← map_sum,
      sum_antipode_mul_eq_smul]
    simp
  -- the same sum, computed with the centrality of `w`
  have hB : ∑ j ∈ (ℛ k h).index,
      TensorProduct.rid k H (α.toLinearMap.lTensor H (comul ((ℛ k h).right j))) *
        antipode k (antipode k (antipode k ((ℛ k h).left j))) = α h • (1 : H) := by
    set Ψ : H ⊗[k] (H ⊗[k] H) →ₗ[k] H :=
      LinearMap.mul' k H ∘ₗ (TensorProduct.comm k H H).toLinearMap ∘ₗ
        TensorProduct.map ((antipode k : H →ₗ[k] H) ∘ₗ antipode k ∘ₗ antipode k)
          ((TensorProduct.rid k H).toLinearMap ∘ₗ α.toLinearMap.lTensor H) with hΨ
    have hΨt : ∀ a b c : H, Ψ (a ⊗ₜ[k] (b ⊗ₜ[k] c)) =
        α c • (b * antipode k (antipode k (antipode k a))) := fun a b c => by
      simp [hΨ]
    have key := congrArg Ψ (sum_tmul_tmul_eq (ℛ k h) (fun j => ℛ k ((ℛ k h).left j))
      (fun j => ℛ k ((ℛ k h).right j)))
    simp only [map_sum, hΨt] at key
    have e1 : ∀ j, TensorProduct.rid k H
        (α.toLinearMap.lTensor H (comul ((ℛ k h).right j))) *
        antipode k (antipode k (antipode k ((ℛ k h).left j))) =
        ∑ i ∈ (ℛ k ((ℛ k h).right j)).index, α ((ℛ k ((ℛ k h).right j)).right i) •
          ((ℛ k ((ℛ k h).right j)).left i *
            antipode k (antipode k (antipode k ((ℛ k h).left j)))) := fun j => by
      conv_lhs => rw [← (ℛ k ((ℛ k h).right j)).eq]
      simp [Finset.sum_mul]
    rw [Finset.sum_congr rfl fun j _ => e1 j, ← key]
    have e2 : ∀ j, ∑ i ∈ (ℛ k ((ℛ k h).left j)).index, α ((ℛ k h).right j) •
        ((ℛ k ((ℛ k h).left j)).right i *
          antipode k (antipode k (antipode k ((ℛ k ((ℛ k h).left j)).left i)))) =
        α (counit (R := k) ((ℛ k h).left j) • (ℛ k h).right j) • (1 : H) := fun j => by
      rw [← Finset.smul_sum, sum_mul_antipode_cube_eq_smul hS, map_smul, smul_smul,
        smul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl fun j _ => e2 j, ← Finset.sum_smul, ← map_sum, sum_counit_smul]
  have h1 : ∑ j ∈ (ℛ k h).index,
      σ (TensorProduct.rid k H (α.toLinearMap.lTensor H (comul ((ℛ k h).right j))) *
        (w * antipode k (antipode k (antipode k ((ℛ k h).left j))))) = α h * σ w := by
    have e : ∀ j, TensorProduct.rid k H (α.toLinearMap.lTensor H (comul ((ℛ k h).right j))) *
        (w * antipode k (antipode k (antipode k ((ℛ k h).left j)))) =
        w * (TensorProduct.rid k H (α.toLinearMap.lTensor H (comul ((ℛ k h).right j))) *
          antipode k (antipode k (antipode k ((ℛ k h).left j)))) := fun j => by
      rw [← mul_assoc, ← hwc, mul_assoc]
    rw [Finset.sum_congr rfl fun j _ => congrArg σ (e j), ← map_sum, ← Finset.mul_sum, hB]
    simp
  have h3 : α h * σ w = counit (R := k) h * σ w := h1.symm.trans h2
  exact mul_right_cancel₀ (by rw [hσw]; exact hφz) h3

end Hopf
