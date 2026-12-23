/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushPull.Verlinde.Orthogonality
import Canon.Lemmas.Verlinde.AlcoveComplex.Ring
import Canon.Lemmas.RootSystem.WeylDenominatorEval

/-!
# Orthogonality of the classes of the Verlinde ring

Let `C` be the Cartan datum of a simple Lie algebra, `k` a level and `ℓ = k + h^∨`.  The class of
a weight `x` is the function `σ ↦ A_{x + ρ} (σ + ρ) / A_ρ (σ + ρ)` of the weights of level `k`,
and the projector of `σ` has the value `|A_ρ (σ + ρ)|² / |P / ℓ Q|`, with `Q` the lattice of the
long roots.  So the classes of the weights of level `k` are orthonormal for the form
`∑ σ, θ_σ u(σ) conj (v(σ))`.

* `Verlinde.simpleClass_mul_alternant`: the class of a weight as a quotient of alternants.
* `Verlinde.ofReal_projectorTrace_eq`: the values of the projectors.
* `Verlinde.sum_projectorTrace_mul_conj`: the orthogonality relations.
-/

noncomputable section

namespace Verlinde

open QuantumGroup QuantumGroup.CartanDatum AlcoveComplex

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} (hC : C.IsSimple)

include hC

/-- The alternant of `ρ` is a power of `2i` times a product of sines. -/
theorem alternant_rho_eq_sinWeylProduct {ℓ : ℕ} (hℓ : 0 < ℓ) (y : I → ℤ) :
    alternant C ℓ C.rho y = (2 * Complex.I) ^ hC.1.finite_positiveRoots.toFinset.card *
      (C.sinWeylProduct (C.lacingNumber * ℓ) y : ℂ) := by
  let ζ : ℂˣ := Units.mk0 (Complex.exp (Real.pi * Complex.I / (C.lacingNumber * ℓ : ℕ)))
    (Complex.exp_ne_zero _)
  rw [← C.qWeylProduct_eq_sinWeylProduct hC.1 (ζ := ζ) rfl,
    ← C.finsum_weylGroup_zpow_weight_twoRho ζ hC.1 y, alternant_comm]
  refine finsum_congr fun w => congrArg _ ?_
  set z := (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) y
  have hm : (C.lacingNumber : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hC.2.1.lacingNumber_pos.ne'
  have hℓ' : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne'
  have hidx : (C.index : ℂ) ≠ 0 := Int.cast_ne_zero.2 (C.index_pos hC.1).ne'
  have h1 : C.weight z C.twoRho = C.form C.twoRho z := by
    rw [CartanDatum.weight_apply, Finsupp.sum_fintype _ _ (fun i => by rw [zero_mul])]
    rfl
  have h2 : 2 * C.scaledWeightForm z C.rho = C.index * C.form C.twoRho z := by
    rw [← scaledWeightForm_toWeight_left, hC.1.toWeight_twoRho, scaledWeightForm_comm,
      ← ofNat_zsmul, scaledWeightForm_smul_left]
  rw [h1, Units.val_zpow_eq_zpow_val, Units.val_mk0, ← Complex.exp_int_mul,
    AlcoveComplex.character, hC.rootNorm_highestRoot]
  refine congrArg Complex.exp ?_
  have h3 : 2 * (C.scaledWeightForm z C.rho : ℂ) = C.index * C.form C.twoRho z := by
    exact_mod_cast h2
  rw [h3]
  push_cast
  field_simp

/-- The conjugate of the alternant of `ρ` is the alternant up to a sign. -/
theorem conj_alternant_rho {ℓ : ℕ} (hℓ : 0 < ℓ) (y : I → ℤ) :
    (starRingEnd ℂ) (alternant C ℓ C.rho y) =
      (-1) ^ hC.1.finite_positiveRoots.toFinset.card * alternant C ℓ C.rho y := by
  rw [alternant_rho_eq_sinWeylProduct hC hℓ, map_mul, map_pow, map_mul, map_ofNat, Complex.conj_I,
    Complex.conj_ofReal, ← mul_assoc, ← mul_pow]
  ring

/-- The class of a weight is a quotient of alternants. -/
theorem simpleClass_mul_alternant {k : ℕ} (x : I → ℤ) (σ : {σ // σ ∈ levelWeights C k}) :
    simpleClass C k x σ * alternant C (k + C.dualCoxeterNumber) C.rho (σ + C.rho) =
      alternant C (k + C.dualCoxeterNumber) (x + C.rho) (σ + C.rho) := by
  rw [← lift_weylAlternant hC, ← lift_weylAlternant hC,
    ← hC.1.weylAlternant_rho_mul_weylCharacter, map_mul, mul_comm]
  refine congrArg (_ * ·) ?_
  rw [AddMonoidAlgebra.lift_apply, simpleClass]
  refine Finsupp.sum_congr fun μ _ => ?_
  rw [torusCharacter_eq_character, zsmul_eq_mul]
  rfl

omit [DecidableEq I] in
/-- The weights of level `k` are those of the Weyl alcove. -/
theorem mem_levelWeights_iff_mem_alcove {k : ℕ} (x : I → ℤ) :
    x ∈ levelWeights C k ↔ x ∈ C.alcove (C.lacingNumber * (k + C.dualCoxeterNumber)) := by
  classical
  have h := mem_levelWeights_iff_forall_wallValue_pos (J := Unit) (C := fun _ => C)
    (k := fun _ => k) (fun _ => hC) () x
  rw [mem_alcove_iff_forall_wallValue_pos hC]
  exact h

/-- The number of the classes of the weights modulo the translations at the level `k + h^∨`. -/
def classNumber (C : CartanDatum I) (k : ℕ) : ℂ :=
  (C.cartan.det : ℂ) *
    ∏ i, ((C.lacingNumber * (k + C.dualCoxeterNumber) / C.d i : ℕ) : ℂ)

/-- The number of the classes of the weights is not zero. -/
theorem classNumber_ne_zero (k : ℕ) : classNumber C k ≠ 0 := by
  refine mul_ne_zero (Int.cast_ne_zero.2 hC.1.det_cartan_pos.ne')
    (Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 ?_)
  exact (Nat.div_pos (Nat.le_of_dvd
    (Nat.mul_pos hC.2.1.lacingNumber_pos (Nat.add_pos_right k (Nat.succ_pos _)))
    (d_dvd_lacingNumber_mul hC i)) (C.d_pos i)).ne'

/-- The value of the projector of `σ` is the square norm of the alternant of `ρ` at `σ + ρ` over
the number of the classes of the weights. -/
theorem ofReal_projectorTrace_eq (k : ℕ) (σ : I → ℤ) :
    (projectorTrace C k σ : ℂ) =
      alternant C (k + C.dualCoxeterNumber) C.rho (σ + C.rho) *
        (starRingEnd ℂ) (alternant C (k + C.dualCoxeterNumber) C.rho (σ + C.rho)) /
        classNumber C k := by
  have h0 : 0 < k + C.dualCoxeterNumber := Nat.add_pos_right k (Nat.succ_pos _)
  have hN : (C.rootNorm C.highestRoot : ℝ) = 2 * (C.lacingNumber : ℝ) := by
    rw [hC.rootNorm_highestRoot, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  have hden : ((k : ℝ) + C.dualCoxeterNumber) ^ Fintype.card I * (C.cartan.det : ℝ) *
      ∏ i, (C.rootNorm C.highestRoot : ℝ) / (2 * (C.d i : ℝ)) = (C.cartan.det : ℝ) *
        ∏ i, ((C.lacingNumber * (k + C.dualCoxeterNumber) / C.d i : ℕ) : ℝ) := by
    rw [mul_comm _ (C.cartan.det : ℝ), mul_assoc, ← Finset.card_univ, ← Finset.prod_const,
      ← Finset.prod_mul_distrib]
    refine congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => ?_)
    rw [Nat.cast_div (d_dvd_lacingNumber_mul hC i) (Nat.cast_ne_zero.2 (C.d_pos i).ne'),
      Nat.cast_mul, Nat.cast_add, hN, mul_div_mul_left _ _ two_ne_zero]
    ring
  have hnum : ∏ᶠ β ∈ C.positiveRoots,
      (2 * Real.sin (Real.pi * (2 * (C.form β (σ + C.rho) : ℝ)) /
        ((C.rootNorm C.highestRoot : ℝ) * ((k : ℝ) + (C.dualCoxeterNumber : ℝ))))) ^ 2 =
      (2 ^ hC.1.finite_positiveRoots.toFinset.card *
        C.sinWeylProduct (C.lacingNumber * (k + C.dualCoxeterNumber)) (σ + C.rho)) ^ 2 := by
    rw [finprod_mem_eq_finite_toFinset_prod _ hC.1.finite_positiveRoots,
      C.sinWeylProduct_eq_prod hC.1, ← Finset.prod_const, ← Finset.prod_mul_distrib,
      ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun β _ => ?_
    rw [hN, mul_assoc (2 : ℝ), Nat.cast_mul, Nat.cast_add, mul_left_comm Real.pi 2,
      mul_div_mul_left _ _ two_ne_zero]
  rw [projectorTrace, hden, hnum, Complex.ofReal_div, classNumber]
  refine congrArg₂ (· / ·) ?_ ?_
  · rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, alternant_rho_eq_sinWeylProduct hC h0]
    refine congrArg Complex.ofReal ?_
    simp [mul_pow, sq_abs]
  · simp only [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_prod,
      Complex.ofReal_natCast]

/-- **The classes of the weights of level `k` are orthonormal.** -/
theorem sum_projectorTrace_mul_conj {k : ℕ} (x y : {σ // σ ∈ levelWeights C k}) :
    ∑ σ : {σ // σ ∈ levelWeights C k}, (projectorTrace C k σ : ℂ) *
        (simpleClass C k x σ * (starRingEnd ℂ) (simpleClass C k y σ)) = if x = y then 1 else 0 := by
  have h := sum_alternant_mul_conj hC (Nat.le_add_left C.dualCoxeterNumber k)
    (mem_levelWeights_iff_mem_alcove hC) x.2 y.2
  have hD := classNumber_ne_zero hC k
  rw [← Finset.sum_coe_sort] at h
  have hterm : ∀ σ : {σ // σ ∈ levelWeights C k}, (projectorTrace C k σ : ℂ) *
      (simpleClass C k x σ * (starRingEnd ℂ) (simpleClass C k y σ)) =
      alternant C (k + C.dualCoxeterNumber) (x + C.rho) (σ + C.rho) *
        (starRingEnd ℂ) (alternant C (k + C.dualCoxeterNumber) (y + C.rho) (σ + C.rho)) /
          classNumber C k := by
    intro σ
    rw [ofReal_projectorTrace_eq hC, ← simpleClass_mul_alternant hC x.1,
      ← simpleClass_mul_alternant hC y.1, map_mul]
    ring
  rw [Finset.sum_congr rfl fun σ _ => hterm σ, ← Finset.sum_div, h]
  by_cases hxy : x = y
  · rw [if_pos hxy, if_pos (congrArg Subtype.val hxy)]
    exact div_self hD
  · rw [if_neg hxy, if_neg fun h => hxy (Subtype.ext h), zero_div]

end Verlinde
