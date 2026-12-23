/-
The antipode under a right integral on a unimodular ribbon Hopf algebra.
-/
import Canon.Lemmas.Hopf.IntegralField
import Canon.Lemmas.Hopf.TwistElement

/-!
# The antipode under a right integral on a unimodular ribbon Hopf algebra

Let `H` be a finite-dimensional Hopf algebra over a field, with antipode `S`, a universal
R-matrix `R` with Drinfeld element `u`, a ribbon element `v` and the balancing element
`g = u v⁻¹`.  If `H` is unimodular, a right integral `φ` on `H` satisfies

`φ (S x) = φ (g² x)`  for all `x`:

the element `g² = u S(u)⁻¹` is the distinguished group-like element of `H` (Drinfeld, Radford).
Together with `φ (x y) = φ (S² y x)` (`Hopf.IsRightIntegralOn.mul_comm`) this is what makes the
scalars of the Hennings algorithm independent of the base points and of the directions of the
components.

The proof pairs `φ` with a two-sided integral `Λ` in `H`.  With `γ = (id ⊗ φ) (Δ Λ)`, the
Frobenius formula `∑ φ (Λ₁ x) Λ₂ = φ Λ • S x` gives `φ Λ • φ (S x) = φ (γ x)`, and applying
`id ⊗ φ` to `R Δ(Λ) = Δᵒᵖ(Λ) R` gives `S(u) γ = φ Λ • u`; since `g² S(u) = u`, `γ = φ Λ • g²`.

## Main results

* `Hopf.sum_apply_mul_leftIntegral`: `∑ φ (x Λ₂) Λ₁ = S x * ∑ φ (Λ₂) Λ₁` for a left integral
  `Λ` in a Hopf algebra and any linear form `φ`.
* `Hopf.IsRibbonElement.rightIntegralOn_antipode`: `φ (S x) = φ (g² x)`.
-/

open Coalgebra HopfAlgebra TensorProduct WithConv

namespace Hopf

section Semiring

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]

/-- Let `Λ` be a left integral in a Hopf algebra `H`, with `Δ Λ = ∑ cⱼ ⊗ dⱼ`, and let `φ` be any
linear form on `H`. Then `∑ φ (x * dⱼ) • cⱼ = S x * ∑ φ dⱼ • cⱼ` for all `x`. -/
theorem sum_apply_mul_leftIntegral (φ : H →ₗ[k] k) {Λ : H}
    (hΛ : ∀ x : H, x * Λ = counit (R := k) x • Λ) {κ : Type*} (t : Finset κ) (c d : κ → H)
    (hc : ∑ j ∈ t, c j ⊗ₜ[k] d j = comul Λ) (x : H) :
    ∑ j ∈ t, φ (x * d j) • c j = antipode k x * ∑ j ∈ t, φ (d j) • c j := by
  set A : H →ₗ[k] H :=
    ∑ j ∈ t, LinearMap.toSpanSingleton k H (c j) ∘ₗ φ ∘ₗ LinearMap.mulRight k (d j) with hA
  set g : H := ∑ j ∈ t, φ (d j) • c j with hg
  set B : H →ₗ[k] H := LinearMap.toSpanSingleton k H g ∘ₗ counit with hB
  have h1 : toConv LinearMap.id * toConv A = toConv B := by
    ext z
    rw [id_convMul_apply A _ _ _ (ℛ k z).eq]
    have h := congrArg (fun T => TensorProduct.rid k H (φ.lTensor H T))
      (congrArg (comul (R := k)) (hΛ z))
    simp only [Bialgebra.comul_mul, map_smul] at h
    rw [← hc, ← (ℛ k z).eq] at h
    simp only [Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, map_sum,
      LinearMap.lTensor_tmul, TensorProduct.rid_tmul] at h
    simp only [hA, hB, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.mulRight_apply, LinearMap.toSpanSingleton_apply,
      Finset.mul_sum, mul_smul_comm]
    rw [Finset.sum_comm]
    exact h
  have h2 : toConv A = toConv (antipode k) * toConv B := by
    rw [← h1, ← mul_assoc, LinearMap.antipode_mul_id, one_mul]
  have h3 : A x = (toConv (antipode k) * toConv B : WithConv (H →ₗ[k] H)) x := by
    rw [← h2]
  rw [antipode_convMul_apply B _ _ _ (ℛ k x).eq] at h3
  have h4 : ∑ i ∈ (ℛ k x).index, antipode k ((ℛ k x).left i) * B ((ℛ k x).right i) =
      antipode k x * g := by
    have h := congrArg (TensorProduct.rid k H) (sum_tmul_counit_eq (ℛ k x))
    simp only [map_sum, TensorProduct.rid_tmul, one_smul] at h
    conv_rhs => rw [← h]
    simp only [hB, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, map_sum, map_smul,
      Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  rw [h4] at h3
  rw [← h3]
  simp [hA]

end Semiring

section Ring

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- Let `Λ` be a left integral in a Hopf algebra `H` and `φ` a linear form on `H`. For every
two-tensor `X = ∑ α ⊗ β`, `(id ⊗ φ) (X Δ(Λ)) = (∑ α S(β)) (id ⊗ φ) (Δ Λ)`. -/
theorem rid_lTensor_mul_comul_leftIntegral (φ : H →ₗ[k] k) {Λ : H}
    (hΛ : ∀ x : H, x * Λ = counit (R := k) x • Λ) (X : H ⊗[k] H) :
    TensorProduct.rid k H (φ.lTensor H (X * comul (R := k) Λ)) =
      mulAntipode k X * TensorProduct.rid k H (φ.lTensor H (comul (R := k) Λ)) := by
  have hg : TensorProduct.rid k H (φ.lTensor H (comul (R := k) Λ)) =
      ∑ j ∈ (ℛ k Λ).index, φ ((ℛ k Λ).right j) • (ℛ k Λ).left j := by
    conv_lhs => rw [← (ℛ k Λ).eq]
    simp
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [hg, mulAntipode_tmul, mul_assoc, ← sum_apply_mul_leftIntegral φ hΛ _ _ _ (ℛ k Λ).eq b]
    conv_lhs => rw [← (ℛ k Λ).eq]
    simp [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => simp only [add_mul, map_add, hx, hy]

/-- Let `φ` be a right integral on a Hopf algebra `H` and `e` a right integral in `H`. For every
two-tensor `X = ∑ α ⊗ β`, `(id ⊗ φ) (Δᵒᵖ(e) X) = φ e • ∑ S(β) α`. -/
theorem rid_lTensor_comm_comul_mul_rightIntegral {φ : H →ₗ[k] k}
    (hφ : ∀ z : H, TensorProduct.lid k H (φ.rTensor H (comul z)) = φ z • (1 : H)) {e : H}
    (he : ∀ y : H, e * y = counit (R := k) y • e) (X : H ⊗[k] H) :
    TensorProduct.rid k H (φ.lTensor H
      (TensorProduct.comm k H H (comul (R := k) e) * X)) = φ e • drinfeldMap k X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [drinfeldMap_tmul, ← smul_mul_assoc,
      ← sum_rightIntegralOn_rightIntegral_mul hφ he _ _ _ (ℛ k e).eq b]
    conv_lhs => rw [← (ℛ k e).eq]
    simp [Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => simp only [mul_add, map_add, hx, hy, smul_add]

end Ring

section Field

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- **Radford's formula for the antipode under a right integral**, in a finite-dimensional
unimodular ribbon Hopf algebra: a right integral `φ` on `H` satisfies `φ (S x) = φ (g² x)`, where
`g = u v⁻¹` is the balancing element. (The element `g²` is the distinguished group-like element
`u S(u)⁻¹` of a unimodular quasitriangular Hopf algebra.) -/
theorem IsRibbonElement.rightIntegralOn_antipode {R : H ⊗[k] H} {v : H}
    (hv : IsRibbonElement k R v) (hU : IsUnimodular k H) {φ : H →ₗ[k] k}
    (hφ : IsRightIntegralOn k φ) (x : H) :
    φ (antipode k x) = φ (balancingElement k R v * balancingElement k R v * x) := by
  by_cases hφ0 : φ = 0
  · simp [hφ0]
  obtain ⟨Λ, hΛ0, hΛ⟩ := exists_isLeftIntegral_ne_zero k H
  have hΛr : IsRightIntegral k Λ := (hU Λ).1 hΛ
  have hc : φ Λ ≠ 0 := rightIntegralOn_apply_leftIntegral_ne_zero hφ0 hφ hΛ0 hΛ
  set g : H := TensorProduct.rid k H (φ.lTensor H (comul (R := k) Λ)) with hg
  have hgs : g = ∑ j ∈ (ℛ k Λ).index, φ ((ℛ k Λ).right j) • (ℛ k Λ).left j := by
    rw [hg]
    conv_lhs => rw [← (ℛ k Λ).eq]
    simp
  -- `φ Λ • φ (S x) = φ (g x)`
  have h1 : φ Λ * φ (antipode k x) = φ (g * x) := by
    have h := congrArg φ (sum_rightIntegralOn_rightIntegral_mul hφ hΛr _ _ _ (ℛ k Λ).eq x)
    simp only [map_sum, map_smul, smul_eq_mul] at h
    rw [← h, hgs, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_comm]
  -- `S(u) g = φ Λ • u`
  have h2 : antipode k (drinfeldElement k R) * g = φ Λ • drinfeldElement k R := by
    have h := congrArg (fun T => TensorProduct.rid k H (φ.lTensor H T))
      (hv.toIsUniversalRMatrix.mul_comul Λ)
    rw [rid_lTensor_mul_comul_leftIntegral φ hΛ, rid_lTensor_comm_comul_mul_rightIntegral hφ hΛr,
      ← hv.toIsUniversalRMatrix.antipode_drinfeldElement, ← drinfeldElement_eq] at h
    exact h
  -- `g = φ Λ • G²`
  have h3 : g = φ Λ • (balancingElement k R v * balancingElement k R v) := by
    have hu : IsUnit (antipode k (drinfeldElement k R)) :=
      isUnit_antipode hv.toIsUniversalRMatrix.isUnit_drinfeldElement
    apply hu.mul_left_cancel
    rw [h2, mul_smul_comm]
    congr 1
    apply hu.mul_right_cancel
    rw [mul_assoc, hv.balancingElement_mul_self_mul_antipode,
      hv.toIsUniversalRMatrix.antipode_drinfeldElement_mul]
  rw [h3, smul_mul_assoc, map_smul, smul_eq_mul] at h1
  exact mul_left_cancel₀ hc h1

end Field

end Hopf
