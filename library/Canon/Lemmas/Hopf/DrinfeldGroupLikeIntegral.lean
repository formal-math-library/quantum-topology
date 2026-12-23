/-
Drinfeld's group-like element of a factorizable Hopf algebra as the distinguished group-like
element of its integrals.
-/
import Canon.Hopf.Modulus
import Canon.Lemmas.Hopf.IntegralField
import Canon.Lemmas.Hopf.Ribbon
import Canon.Lemmas.Hopf.TwistElement

/-!
# The group-like element `u S(u)⁻¹` and the integrals

Let `R` be a universal R-matrix of a finite-dimensional Hopf algebra `A` over a field, with
Drinfeld element `u`. Let `Λ` be a nonzero left integral in `A`, with `Λ a = χ(a) Λ`, and `φ` a
nonzero right integral on `A`, with `∑ x₁ φ(x₂) = φ(x) g`. Moving elements through the coproduct
of `Λ` in `R Δ(Λ) = Δᵒᵖ(Λ) R` and applying `φ` gives `u (id ⊗ χ)(R) = S(u) g`. The same for the
R-matrix `(R₂₁)⁻¹` gives `(id ⊗ χ)(R₂₁ R) = 1`. So, when `R` is factorizable, `χ` is the counit
and `g = u S(u)⁻¹`.

## Main results

* `Hopf.IsUniversalRMatrix.drinfeldElement_mul_rid_lTensor_eq`: `u (id ⊗ χ)(R) = S(u) g`.
* `Hopf.IsUniversalRMatrix.rid_lTensor_comm_mul_eq_one`: `(id ⊗ χ)(R₂₁ R) = 1`.
* `Hopf.IsFactorizable.algHom_eq_counit`: `χ = ε` for a factorizable `R`.
* `Hopf.IsFactorizable.drinfeldElement_mul_inverse_antipode_eq`: `u S(u)⁻¹ = g`.
-/

open Coalgebra HopfAlgebra TensorProduct

noncomputable section

namespace Hopf

section Ring

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- `∑ (S(b₁) ⊗ 1) Δ(b₂) = 1 ⊗ b`. -/
private theorem sum_antipode_tmul_one_mul_comul (b : A) :
    ∑ i ∈ (ℛ k b).index,
        (antipode k ((ℛ k b).left i) ⊗ₜ[k] (1 : A)) * comul (R := k) ((ℛ k b).right i) =
      (1 : A) ⊗ₜ[k] b := by
  let Φ : A ⊗[k] (A ⊗[k] A) →ₗ[k] A ⊗[k] A :=
    (LinearMap.mul' k A ∘ₗ (antipode k).rTensor A).rTensor A ∘ₗ
      (TensorProduct.assoc k A A A).symm.toLinearMap
  have h1 : ∀ (a : A) (Z : A ⊗[k] A), Φ (a ⊗ₜ[k] Z) = (antipode k a ⊗ₜ[k] (1 : A)) * Z := by
    intro a Z
    induction Z using TensorProduct.induction_on with
    | zero => simp
    | tmul c d => simp [Φ]
    | add x y hx hy => simp only [tmul_add, map_add, mul_add, hx, hy]
  calc ∑ i ∈ (ℛ k b).index,
        (antipode k ((ℛ k b).left i) ⊗ₜ[k] (1 : A)) * comul (R := k) ((ℛ k b).right i)
      = Φ ((comul (R := k) (A := A)).lTensor A (comul b)) := by
        rw [← (ℛ k b).eq]; simp [h1]
    _ = (LinearMap.mul' k A ∘ₗ (antipode k).rTensor A).rTensor A
          ((comul (R := k) (A := A)).rTensor A (comul b)) := by
        simp only [Φ, LinearMap.comp_apply, LinearEquiv.coe_coe, coassoc_symm_apply]
    _ = (1 : A) ⊗ₜ[k] b := by
        rw [← LinearMap.rTensor_comp_apply, LinearMap.comp_assoc, mul_antipode_rTensor_comul,
          LinearMap.rTensor_comp_apply, rTensor_counit_comul, LinearMap.rTensor_tmul,
          Algebra.linearMap_apply, map_one]

/-- `∑ Δ(a₁) (1 ⊗ S(a₂)) = a ⊗ 1`. -/
private theorem sum_comul_mul_one_tmul_antipode (a : A) :
    ∑ i ∈ (ℛ k a).index,
        comul (R := k) ((ℛ k a).left i) * ((1 : A) ⊗ₜ[k] antipode k ((ℛ k a).right i)) =
      a ⊗ₜ[k] (1 : A) := by
  let Φ : (A ⊗[k] A) ⊗[k] A →ₗ[k] A ⊗[k] A :=
    (LinearMap.mul' k A ∘ₗ (antipode k).lTensor A).lTensor A ∘ₗ
      (TensorProduct.assoc k A A A).toLinearMap
  have h1 : ∀ (Z : A ⊗[k] A) (b : A), Φ (Z ⊗ₜ[k] b) = Z * ((1 : A) ⊗ₜ[k] antipode k b) := by
    intro Z b
    induction Z using TensorProduct.induction_on with
    | zero => simp
    | tmul c d => simp [Φ]
    | add x y hx hy => simp only [add_tmul, map_add, add_mul, hx, hy]
  calc ∑ i ∈ (ℛ k a).index,
        comul (R := k) ((ℛ k a).left i) * ((1 : A) ⊗ₜ[k] antipode k ((ℛ k a).right i))
      = Φ ((comul (R := k) (A := A)).rTensor A (comul a)) := by
        rw [← (ℛ k a).eq]; simp [h1]
    _ = (LinearMap.mul' k A ∘ₗ (antipode k).lTensor A).lTensor A
          ((comul (R := k) (A := A)).lTensor A (comul a)) := by
        simp only [Φ, LinearMap.comp_apply, LinearEquiv.coe_coe, coassoc_apply]
    _ = a ⊗ₜ[k] (1 : A) := by
        rw [← LinearMap.lTensor_comp_apply, LinearMap.comp_assoc, mul_antipode_lTensor_comul,
          LinearMap.lTensor_comp_apply, lTensor_counit_comul, LinearMap.lTensor_tmul,
          Algebra.linearMap_apply, map_one]

variable {Λ : A}

/-- `(1 ⊗ b) Δ(Λ) = (S(b) ⊗ 1) Δ(Λ)` for a left integral `Λ`. -/
theorem IsLeftIntegral.one_tmul_mul_comul (hΛ : IsLeftIntegral k Λ) (b : A) :
    ((1 : A) ⊗ₜ[k] b) * comul (R := k) Λ = (HopfAlgebra.antipode k b ⊗ₜ[k] (1 : A)) * comul Λ := by
  have hb : ∑ i ∈ (ℛ k b).index, counit (R := k) ((ℛ k b).right i) • (ℛ k b).left i = b := by
    simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using
      congrArg (TensorProduct.rid k A) (sum_tmul_counit_eq (ℛ k b))
  conv_lhs => rw [← sum_antipode_tmul_one_mul_comul b]
  conv_rhs => rw [← hb]
  simp only [Finset.sum_mul, map_sum, map_smul, sum_tmul, mul_assoc,
    ← Bialgebra.comul_mul, hΛ _, mul_smul_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [← smul_mul_assoc, smul_tmul']

/-- `Δ(Λ) (a ⊗ 1) = Δ(Λ) (1 ⊗ S(a ↼ χ))` when `Λ a = χ(a) Λ`. -/
theorem comul_mul_tmul_one {χ : A →ₗ[k] k} (hχ : ∀ a : A, Λ * a = χ a • Λ) (a : A) :
    comul (R := k) Λ * (a ⊗ₜ[k] (1 : A)) =
      comul Λ * ((1 : A) ⊗ₜ[k] antipode k (hitRight k χ a)) := by
  conv_lhs => rw [← sum_comul_mul_one_tmul_antipode a]
  simp only [hitRight, LinearMap.comp_apply, LinearEquiv.coe_coe]
  conv_rhs => rw [← (ℛ k a).eq]
  simp only [Finset.mul_sum, map_sum, map_smul, tmul_sum, tmul_smul, LinearMap.rTensor_tmul,
    TensorProduct.lid_tmul, ← mul_assoc, ← Bialgebra.comul_mul, hχ, mul_smul_comm, smul_mul_assoc]

/-- `X Δ(Λ) = (∑ X₁ S(X₂) ⊗ 1) Δ(Λ)` for a left integral `Λ` and a two-tensor `X`. -/
theorem IsLeftIntegral.mul_comul (hΛ : IsLeftIntegral k Λ) (X : A ⊗[k] A) :
    X * comul (R := k) Λ = (mulAntipode k X ⊗ₜ[k] (1 : A)) * comul Λ := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul s t =>
    calc (s ⊗ₜ[k] t) * comul (R := k) Λ
        = (s ⊗ₜ[k] (1 : A)) * (((1 : A) ⊗ₜ[k] t) * comul Λ) := by simp [← mul_assoc]
      _ = (mulAntipode k (s ⊗ₜ[k] t) ⊗ₜ[k] (1 : A)) * comul Λ := by
        rw [hΛ.one_tmul_mul_comul, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          mulAntipode_tmul]
  | add x y hx hy => simp only [add_mul, map_add, add_tmul, hx, hy]

/-- `Δᵒᵖ(Λ) X = Δᵒᵖ(Λ) (∑ S(X₂ ↼ χ) X₁ ⊗ 1)` when `Λ a = χ(a) Λ`, for a two-tensor `X`. -/
theorem comm_comul_mul {χ : A →ₗ[k] k} (hχ : ∀ a : A, Λ * a = χ a • Λ) (X : A ⊗[k] A) :
    TensorProduct.comm k A A (comul (R := k) Λ) * X = TensorProduct.comm k A A (comul Λ) *
      (drinfeldMap k ((hitRight k χ).lTensor A X) ⊗ₜ[k] (1 : A)) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul s t =>
    calc TensorProduct.comm k A A (comul (R := k) Λ) * (s ⊗ₜ[k] t)
        = TensorProduct.comm k A A (comul (R := k) Λ * (t ⊗ₜ[k] (1 : A))) *
            (s ⊗ₜ[k] (1 : A)) := by
          rw [comm_mul, TensorProduct.comm_tmul, mul_assoc]; simp
      _ = _ := by
        rw [comul_mul_tmul_one hχ, comm_mul, TensorProduct.comm_tmul, mul_assoc,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearMap.lTensor_tmul, drinfeldMap_tmul]
  | add x y hx hy => simp only [mul_add, map_add, add_tmul, hx, hy]

/-- `∑ S(R₂ ↼ χ) R₁ = u (id ⊗ χ)(R)` for a universal R-matrix `R`. -/
theorem IsUniversalRMatrix.drinfeldMap_lTensor_hitRight {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) (χ : A →ₗ[k] k) :
    drinfeldMap k ((hitRight k χ).lTensor A R) =
      drinfeldElement k R * TensorProduct.rid k A (χ.lTensor A R) := by
  let Ψ : A ⊗[k] (A ⊗[k] A) →ₗ[k] A :=
    drinfeldMap k ∘ₗ ((TensorProduct.lid k A).toLinearMap ∘ₗ χ.rTensor A).lTensor A
  have hΨ : ∀ X Y : A ⊗[k] A, Ψ (TensorProduct.assoc k A A A (leg13 k X * leg12 k Y)) =
      drinfeldMap k X * TensorProduct.rid k A (χ.lTensor A Y) := by
    intro X Y
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, add_mul, hx, hy]
    | tmul a b =>
      induction Y using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, mul_add, hx, hy]
      | tmul c d => simp [Ψ, mul_assoc]
  have h2 : (comul (R := k) (A := A)).lTensor A R =
      TensorProduct.assoc k A A A (leg13 k R * leg12 k R) := by
    rw [← hR.comul_snd, LinearEquiv.apply_symm_apply]
  rw [drinfeldElement_eq, ← hΨ R R, ← h2]
  simp only [Ψ, LinearMap.comp_apply, ← LinearMap.lTensor_comp_apply]
  rfl

/-- The Drinfeld element of `(R₂₁)⁻¹` is `S(u⁻¹)`. -/
theorem IsUniversalRMatrix.drinfeldElement_comm_antipode_rTensor {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) :
    drinfeldElement k (TensorProduct.comm k A A ((antipode k).rTensor A R)) =
      antipode k (Ring.inverse (drinfeldElement k R)) := by
  have h1 : ∀ X : A ⊗[k] A,
      drinfeldElement k (TensorProduct.comm k A A
        ((antipode k).rTensor A (TensorProduct.map (antipode k) (antipode k) X))) =
      antipode k (drinfeldInvMap k X) := by
    intro X
    simp only [drinfeldElement_eq]
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [antipode_mul_antidistrib]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [hR.inverse_drinfeldElement, ← h1, hR.map_antipode]

end Ring

section Field

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  {R : A ⊗[k] A} {Λ g : A} {χ : A →ₐ[k] k} {φ : A →ₗ[k] k}

omit [FiniteDimensional k A] in
/-- `u (id ⊗ χ)(R) = S(u) g` for a left integral `Λ` with `Λ a = χ(a) Λ` and a right integral `φ`
with `∑ x₁ φ(x₂) = φ(x) g` and `φ(Λ) ≠ 0`. -/
theorem IsUniversalRMatrix.drinfeldElement_mul_rid_lTensor_eq (hR : IsUniversalRMatrix k R)
    (hΛ : IsLeftIntegral k Λ) (hχ : ∀ a : A, Λ * a = χ a • Λ) (hφ : IsRightIntegralOn k φ)
    (hφΛ : φ Λ ≠ 0) (hg : hitLeft k φ Λ = φ Λ • g) :
    drinfeldElement k R * TensorProduct.rid k A (χ.toLinearMap.lTensor A R) =
      antipode k (drinfeldElement k R) * g := by
  let Θ : A ⊗[k] A →ₗ[k] A := (TensorProduct.rid k A).toLinearMap ∘ₗ φ.lTensor A
  have hr : ∀ (Z : A ⊗[k] A) (w : A), Θ (Z * (w ⊗ₜ[k] (1 : A))) = Θ Z * w := by
    intro Z w
    induction Z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [Θ]
    | add x y hx hy => simp only [add_mul, map_add, hx, hy]
  have hl : ∀ (Z : A ⊗[k] A) (w : A), Θ ((w ⊗ₜ[k] (1 : A)) * Z) = w * Θ Z := by
    intro Z w
    induction Z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [Θ]
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]
  have hc : Θ (TensorProduct.comm k A A (comul Λ)) = φ Λ • (1 : A) := by
    rw [← hφ Λ, ← (ℛ k Λ).eq]
    simp [Θ]
  have h := congrArg Θ (hR.mul_comul Λ)
  rw [hΛ.mul_comul, comm_comul_mul (χ := χ.toLinearMap) hχ, hl, hr, hc,
    show Θ (comul Λ) = φ Λ • g from hg, ← hR.antipode_drinfeldElement,
    hR.drinfeldMap_lTensor_hitRight, mul_smul_comm, smul_one_mul] at h
  exact (smul_right_injective A hφΛ h).symm

omit [FiniteDimensional k A] in
/-- `(id ⊗ χ)(R₂₁ R) = 1` for the character `χ` of a left integral `Λ` and a right integral that
does not vanish at `Λ`. -/
theorem IsUniversalRMatrix.rid_lTensor_comm_mul_eq_one (hR : IsUniversalRMatrix k R)
    (hΛ : IsLeftIntegral k Λ) (hχ : ∀ a : A, Λ * a = χ a • Λ) (hφ : IsRightIntegralOn k φ)
    (hφΛ : φ Λ ≠ 0) (hg : hitLeft k φ Λ = φ Λ • g) :
    TensorProduct.rid k A (χ.toLinearMap.lTensor A (TensorProduct.comm k A A R * R)) = 1 := by
  let P : A ⊗[k] A →ₐ[k] A := (Algebra.TensorProduct.lid k A).toAlgHom.comp
    (Algebra.TensorProduct.map χ (AlgHom.id k A))
  have hP : ∀ X : A ⊗[k] A,
      P X = TensorProduct.rid k A (χ.toLinearMap.lTensor A (TensorProduct.comm k A A X)) := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [P]
    | add x y hx hy => simp only [map_add, hx, hy]
  have e1 := hR.drinfeldElement_mul_rid_lTensor_eq hΛ hχ hφ hφΛ hg
  have e2 := hR.comm_antipode_rTensor.drinfeldElement_mul_rid_lTensor_eq hΛ hχ hφ hφΛ hg
  rw [hR.drinfeldElement_comm_antipode_rTensor, ← hP] at e2
  have hu := hR.isUnit_drinfeldElement
  have hi : antipode k (drinfeldElement k R) *
      antipode k (Ring.inverse (drinfeldElement k R)) = 1 := by
    rw [← antipode_mul_antidistrib, Ring.inverse_mul_cancel _ hu, antipode_one]
  have hii : antipode k (antipode k (Ring.inverse (drinfeldElement k R))) =
      Ring.inverse (drinfeldElement k R) := by
    rw [antipode_ringInverse hu, antipode_ringInverse (isUnit_antipode hu),
      hR.antipode_antipode_drinfeldElement]
  have hc : P ((antipode k).rTensor A R) =
      TensorProduct.rid k A (χ.toLinearMap.lTensor A R) := by
    refine hu.mul_left_cancel ?_
    rw [e1]
    calc drinfeldElement k R * P ((antipode k).rTensor A R)
        = drinfeldElement k R * (antipode k (drinfeldElement k R) *
            (antipode k (Ring.inverse (drinfeldElement k R)) *
              P ((antipode k).rTensor A R))) := by
          rw [← mul_assoc (antipode k _), hi, one_mul]
      _ = antipode k (drinfeldElement k R) * (drinfeldElement k R *
            (Ring.inverse (drinfeldElement k R) * g)) := by
          rw [e2, hii, ← mul_assoc, ← hR.antipode_drinfeldElement_mul, mul_assoc]
      _ = antipode k (drinfeldElement k R) * g := by
          rw [← mul_assoc (drinfeldElement k R), Ring.mul_inverse_cancel _ hu, one_mul]
  calc TensorProduct.rid k A (χ.toLinearMap.lTensor A (TensorProduct.comm k A A R * R))
      = P R * P (TensorProduct.comm k A A R) := by
        rw [← map_mul, hP, comm_mul, TensorProduct.comm_comm]
    _ = 1 := by
        rw [hP (TensorProduct.comm k A A R), TensorProduct.comm_comm, ← hc, ← map_mul,
          hR.mul_antipode_rTensor, map_one]

/-- The left integrals of a factorizable Hopf algebra are two-sided: their character is the
counit. -/
theorem IsFactorizable.algHom_eq_counit (hF : IsFactorizable k R) (hΛ0 : Λ ≠ 0)
    (hΛ : IsLeftIntegral k Λ) (hχ : ∀ a : A, Λ * a = χ a • Λ) (hφ0 : φ ≠ 0)
    (hφ : IsRightIntegralOn k φ) (hg : hitLeft k φ Λ = φ Λ • g) :
    χ.toLinearMap = counit := by
  refine hF.bijective.1 ?_
  change TensorProduct.rid k A (χ.toLinearMap.lTensor A (TensorProduct.comm k A A R * R)) =
    TensorProduct.rid k A
      ((counit (R := k) (A := A)).lTensor A (TensorProduct.comm k A A R * R))
  rw [hF.toIsUniversalRMatrix.rid_lTensor_comm_mul_eq_one hΛ hχ hφ
      (hφ.apply_isLeftIntegral_ne_zero hφ0 hΛ hΛ0) hg, ← counitRight_apply, map_mul,
    ← counitLeft_comm, TensorProduct.comm_comm, hF.toIsUniversalRMatrix.counitLeft_eq_one,
    hF.toIsUniversalRMatrix.counitRight_eq_one, one_mul]

/-- **`u S(u)⁻¹` is the distinguished group-like element of a factorizable Hopf algebra**: it is
the `g` with `∑ x₁ φ(x₂) = φ(x) g` for a nonzero right integral `φ`. -/
theorem IsFactorizable.drinfeldElement_mul_inverse_antipode_eq (hF : IsFactorizable k R)
    (hφ0 : φ ≠ 0) (hφ : IsRightIntegralOn k φ) (hg : ∀ x : A, hitLeft k φ x = φ x • g) :
    drinfeldElement k R * Ring.inverse (antipode k (drinfeldElement k R)) = g := by
  obtain ⟨Λ, hΛ0, hΛ⟩ := exists_isLeftIntegral_ne_zero k A
  obtain ⟨χ, hχ⟩ := hΛ.exists_algHom_mul hΛ0
  have hR := hF.toIsUniversalRMatrix
  have h := hR.drinfeldElement_mul_rid_lTensor_eq hΛ hχ hφ
    (hφ.apply_isLeftIntegral_ne_zero hφ0 hΛ hΛ0) (hg Λ)
  rw [hF.algHom_eq_counit hΛ0 hΛ hχ hφ0 hφ (hg Λ), hR.rid_counit_lTensor, mul_one] at h
  have hs := isUnit_antipode (k := k) hR.isUnit_drinfeldElement
  refine hs.mul_left_cancel ?_
  rw [← mul_assoc, hR.antipode_drinfeldElement_mul, mul_assoc, Ring.mul_inverse_cancel _ hs,
    mul_one]
  exact h

end Field

end Hopf

end
