/-
A right integral on a Hopf algebra that is not unimodular vanishes at `g² z`, for every pivotal
element `g` and every central element `z`.
-/
import Canon.Lemmas.Hopf.IntegralField
import Canon.Lemmas.Hopf.QuantumTrace

/-!
# Right integrals, pivotal elements and unimodularity

Let `H` be a finite-dimensional Hopf algebra over a field, with antipode `S`, and let `g` be a
pivotal element: a group-like element with `S² x = g x g⁻¹`.  If a right integral `φ` on `H` does
not vanish at `g² z` for some central element `z`, then `H` is unimodular.

The proof is Radford's formula for the left integral `σ = φ ∘ S`: with `α` the distinguished
character of `H`, `σ ((∑ α x₂ • x₁) * y) = σ (y * S² x)`.  For a central element `w`, the element
`c = g⁻²` and any `h`, the sum `∑ σ ((∑ α h₃ • h₂) * w * c * S³ h₁)` is `α h • σ (w c)` by
`∑ h₂ * g⁻¹ * S h₁ * g = ε h`, and it is `ε h • σ (w c)` by the formula and
`∑ S h₁ * h₂ = ε h`.  So `α = ε` as soon as `σ (w c) ≠ 0`, and `σ (S z * c) = φ (g² z)`.

When `S⁴ = id` the element `g²` is central, and this is
`Hopf.isUnimodular_of_rightIntegralOn_central_ne_zero` for Hopf algebras with a pivotal element.

## Main results

* `Hopf.isUnimodular_of_rightIntegralOn_pivotal_sq_mul_central_ne_zero`
-/

open Coalgebra HopfAlgebra TensorProduct

namespace Hopf

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

/-- For a pivotal element `g`, `∑ b₂ * (g⁻¹ * S b₁ * g) = ε b` for every `b`, with
`Δ b = ∑ b₁ ⊗ b₂`: the law of the inverse of the antipode, `∑ b₂ * S⁻¹ b₁ = ε b`. -/
theorem IsPivotalElem.sum_mul_antipode_conj_eq_smul {g : H} (hg : IsPivotalElem k g) (b : H) :
    ∑ i ∈ (ℛ k b).index,
        (ℛ k b).right i * (antipode k g * antipode k ((ℛ k b).left i) * g) =
      counit (R := k) b • (1 : H) := by
  have h := congrArg (fun y => antipode k g * antipode k y * g)
    (sum_mul_antipode_eq_smul (ℛ k b))
  simp only [map_sum, map_smul, antipode_mul_antidistrib, antipode_one, Finset.mul_sum,
    Finset.sum_mul, mul_smul_comm, smul_mul_assoc, mul_one, hg.antipode_mul_cancel] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hg.antipode_antipode ((ℛ k b).right i)]
  simp only [mul_assoc]
  rw [← mul_assoc (antipode k g) g, hg.antipode_mul_cancel, one_mul]

variable [FiniteDimensional k H]

/-- Let `H` be a finite-dimensional Hopf algebra over a field and `g` a pivotal element of `H`:
a group-like element with `S² x = g x g⁻¹`.  If a right integral `φ` on `H` does not vanish at
`g² z` for some central element `z`, then `H` is unimodular. -/
theorem isUnimodular_of_rightIntegralOn_pivotal_sq_mul_central_ne_zero {g : H}
    (hg : IsPivotalElem k g) {φ : H →ₗ[k] k} (hφ : IsRightIntegralOn k φ) {z : H}
    (hz : ∀ x : H, z * x = x * z) (hφz : φ (g * g * z) ≠ 0) : IsUnimodular k H := by
  have hσ : IsLeftIntegralOn k (φ ∘ₗ (antipode k : H →ₗ[k] H)) :=
    isLeftIntegralOn_comp_antipode_iff.2 hφ
  obtain ⟨Λ, hΛ0, hΛ⟩ := exists_isLeftIntegral_ne_zero k H
  obtain ⟨α, hα⟩ := hΛ.exists_algHom_mul hΛ0
  rw [isUnimodular_iff_algHom_eq_counit hΛ hΛ0 hα]
  intro h
  have hS2 : ∀ a b : H, antipode k (antipode k (a * b)) =
      antipode k (antipode k a) * antipode k (antipode k b) :=
    fun a b => by simp only [antipode_mul_antidistrib]
  have hSg : antipode k (antipode k g) = g := by
    rw [hg.antipode_antipode, mul_assoc, hg.mul_antipode_cancel, mul_one]
  -- the central element `w = S z` and the element `c = g⁻²`
  set w : H := antipode k z with hw
  have hwc : ∀ x : H, w * x = x * w := fun x => by
    have hx : x = antipode k (antipode k (antipode k g * x * g)) := by
      rw [hg.antipode_antipode]
      simp only [mul_assoc]
      rw [hg.mul_antipode_cancel, mul_one, ← mul_assoc, hg.mul_antipode_cancel, one_mul]
    rw [hx, hw, ← antipode_mul_antidistrib, ← antipode_mul_antidistrib, hz]
  set c : H := antipode k g * antipode k g with hc
  set σ : H →ₗ[k] k := φ ∘ₗ (antipode k : H →ₗ[k] H) with hσdef
  have hσw : σ (w * c) = φ (g * g * z) := by
    have hSz : antipode k (antipode k z) = z := by
      rw [hg.antipode_antipode, ← hz, mul_assoc, hg.mul_antipode_cancel, mul_one]
    rw [hσdef, LinearMap.comp_apply, hw, hc]
    simp only [antipode_mul_antidistrib, hSg, hSz]
  -- `c * S³ a = (g⁻¹ * S a * g) * c`
  have hcS : ∀ a : H, c * antipode k (antipode k (antipode k a)) =
      antipode k g * antipode k a * g * c := fun a => by
    rw [hg.antipode_antipode (antipode k a), hc]
    simp only [mul_assoc]
    rw [← mul_assoc g (antipode k g), hg.mul_antipode_cancel, one_mul,
      ← mul_assoc (antipode k g) g, hg.antipode_mul_cancel, one_mul]
  -- the sum, computed with Radford's formula
  have h2 : ∑ j ∈ (ℛ k h).index,
      σ (TensorProduct.rid k H (α.toLinearMap.lTensor H (comul ((ℛ k h).right j))) *
        (w * c * antipode k (antipode k (antipode k ((ℛ k h).left j))))) =
      counit (R := k) h * σ (w * c) := by
    have e : ∀ j, σ (TensorProduct.rid k H (α.toLinearMap.lTensor H (comul ((ℛ k h).right j))) *
        (w * c * antipode k (antipode k (antipode k ((ℛ k h).left j))))) =
        σ (w * c * antipode k (antipode k (antipode k ((ℛ k h).left j) * (ℛ k h).right j))) :=
      fun j => by
        rw [hσ.mul_comm_of_algHom hΛ hΛ0 hα, hS2, mul_assoc]
    rw [Finset.sum_congr rfl fun j _ => e j, ← map_sum, ← Finset.mul_sum, ← map_sum, ← map_sum,
      sum_antipode_mul_eq_smul]
    simp
  -- the same sum, computed with the centrality of `w`
  have hB : ∑ j ∈ (ℛ k h).index,
      TensorProduct.rid k H (α.toLinearMap.lTensor H (comul ((ℛ k h).right j))) *
        (antipode k g * antipode k ((ℛ k h).left j) * g) = α h • (1 : H) := by
    set Ψ : H ⊗[k] (H ⊗[k] H) →ₗ[k] H :=
      LinearMap.mul' k H ∘ₗ (TensorProduct.comm k H H).toLinearMap ∘ₗ
        TensorProduct.map
          (LinearMap.mulRight k g ∘ₗ LinearMap.mulLeft k (antipode k g) ∘ₗ
            (antipode k : H →ₗ[k] H))
          ((TensorProduct.rid k H).toLinearMap ∘ₗ α.toLinearMap.lTensor H) with hΨ
    have hΨt : ∀ a b c' : H, Ψ (a ⊗ₜ[k] (b ⊗ₜ[k] c')) =
        α c' • (b * (antipode k g * antipode k a * g)) := fun a b c' => by
      simp [hΨ]
    have key := congrArg Ψ (sum_tmul_tmul_eq (ℛ k h) (fun j => ℛ k ((ℛ k h).left j))
      (fun j => ℛ k ((ℛ k h).right j)))
    simp only [map_sum, hΨt] at key
    have e1 : ∀ j, TensorProduct.rid k H
        (α.toLinearMap.lTensor H (comul ((ℛ k h).right j))) *
        (antipode k g * antipode k ((ℛ k h).left j) * g) =
        ∑ i ∈ (ℛ k ((ℛ k h).right j)).index, α ((ℛ k ((ℛ k h).right j)).right i) •
          ((ℛ k ((ℛ k h).right j)).left i *
            (antipode k g * antipode k ((ℛ k h).left j) * g)) := fun j => by
      conv_lhs => rw [← (ℛ k ((ℛ k h).right j)).eq]
      simp [Finset.sum_mul]
    rw [Finset.sum_congr rfl fun j _ => e1 j, ← key]
    have e2 : ∀ j, ∑ i ∈ (ℛ k ((ℛ k h).left j)).index, α ((ℛ k h).right j) •
        ((ℛ k ((ℛ k h).left j)).right i *
          (antipode k g * antipode k ((ℛ k ((ℛ k h).left j)).left i) * g)) =
        α (counit (R := k) ((ℛ k h).left j) • (ℛ k h).right j) • (1 : H) := fun j => by
      rw [← Finset.smul_sum, hg.sum_mul_antipode_conj_eq_smul, map_smul, smul_smul,
        smul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl fun j _ => e2 j, ← Finset.sum_smul, ← map_sum, sum_counit_smul]
  have h1 : ∑ j ∈ (ℛ k h).index,
      σ (TensorProduct.rid k H (α.toLinearMap.lTensor H (comul ((ℛ k h).right j))) *
        (w * c * antipode k (antipode k (antipode k ((ℛ k h).left j))))) = α h * σ (w * c) := by
    have e : ∀ j, TensorProduct.rid k H (α.toLinearMap.lTensor H (comul ((ℛ k h).right j))) *
        (w * c * antipode k (antipode k (antipode k ((ℛ k h).left j)))) =
        w * (TensorProduct.rid k H (α.toLinearMap.lTensor H (comul ((ℛ k h).right j))) *
          (antipode k g * antipode k ((ℛ k h).left j) * g)) * c := fun j => by
      rw [mul_assoc w c, hcS, ← mul_assoc, ← hwc]
      simp only [mul_assoc]
    rw [Finset.sum_congr rfl fun j _ => congrArg σ (e j), ← map_sum, ← Finset.sum_mul,
      ← Finset.mul_sum, hB]
    simp
  have h3 : α h * σ (w * c) = counit (R := k) h * σ (w * c) := h1.symm.trans h2
  exact mul_right_cancel₀ (by rw [hσw]; exact hφz) h3

end Hopf
