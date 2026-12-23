/-
Morphisms from a product of two modules `V_α` at the sixth root of unity, on the basis.
-/
import Canon.Lemmas.FurtherTheory.ModifiedSixJ.SlTwo.Weights

/-!
# Joins of the modules `V_α` at `r = 3`

A morphism `V_a ⊗ V_b ⟶ V_c` with `c = a + b` or `c = a + b + 2` is determined by its value at a
highest weight vector. This file has its values at the products of basis vectors that occur in the
recoupling of three factors.
-/

open CategoryTheory MonoidalCategory TensorProduct CGP

namespace QuantumGroup.SemiRestricted.WeightRep

variable {a b c : ℂ} (g : typical 3 a ⊗ typical 3 b ⟶ typical 3 c)

/-- A morphism to `V_(a+b)` kills the highest vector. -/
theorem join_zero_zero (hc : c = a + b) (h1 : qBrace 3 (c + 1) ≠ 0) :
    g.hom.1 (vec a 0 ⊗ₜ vec b 0) = 0 := by
  have hq : qPow 3 c = qPow 3 a * qPow 3 b := by rw [hc, qPow_mul_qPow]
  refine eq_zero_of_E h1 ?_ ?_
  · rw [← map_rho, E_tmul, E_vec_zero, E_vec_zero, tmul_zero, zero_tmul, add_zero, map_zero]
  · rw [← map_rho, K_tmul, K_vec, K_vec, smul_tmul_smul, map_smul, qPow_weight_zero,
      qPow_weight_zero, hq]
    congr 1
    linear_combination (qPow 3 a * qPow 3 b) * qPow_three_one_sq

/-- The values of a morphism to `V_(a+b)` at the products of `v₀` and `v₁`. -/
theorem join_zero_one (hc : c = a + b) (h1 : qBrace 3 (c + 1) ≠ 0)
    (hg : g.hom.1 ((qBrace 3 (a + 2) * qPow 3 (b + 2)) • (vec a 0 ⊗ₜ[ℂ] vec b 1) -
      qBrace 3 (b + 2) • (vec a 1 ⊗ₜ[ℂ] vec b 0)) =
        (qBrace 3 (c + 1) * qBrace 3 (c + 2)) • vec c 0) :
    g.hom.1 (vec a 0 ⊗ₜ vec b 1) = -qBrace 3 (c + 2) • vec c 0 ∧
      g.hom.1 (vec a 1 ⊗ₜ vec b 0) = (-qPow 3 1 * (qPow 3 a)⁻¹ * qBrace 3 (c + 2)) • vec c 0 := by
  have hF := (map_rho g (QuantumSlTwo.F _) (vec a 0 ⊗ₜ vec b 0)).symm
  rw [join_zero_zero g hc h1, map_zero, F_tmul, F_vec_zero, F_vec_zero, Kinv_apply (K_vec a 0),
    map_add, ← smul_tmul', map_smul, qPow_neg_weight_zero] at hF
  have hA : qPow 3 a ≠ 0 := QPow.ne_zero 3 a
  have hB : qPow 3 b ≠ 0 := QPow.ne_zero 3 b
  have hq : qPow 3 c = qPow 3 a * qPow 3 b := by rw [hc, qPow_mul_qPow]
  have hY : g.hom.1 (vec a 1 ⊗ₜ vec b 0) =
      ((qPow 3 a)⁻¹ * qPow 3 1) • g.hom.1 (vec a 0 ⊗ₜ vec b 1) := by
    rw [eq_comm, ← sub_eq_zero, ← neg_eq_zero, hF]
    module
  have hX : g.hom.1 (vec a 0 ⊗ₜ vec b 1) = -qBrace 3 (c + 2) • vec c 0 := by
    rw [map_sub, map_smul, map_smul, hY, smul_smul, ← sub_smul] at hg
    have hs : qBrace 3 (a + 2) * qPow 3 (b + 2) - qBrace 3 (b + 2) * ((qPow 3 a)⁻¹ * qPow 3 1) =
        -qBrace 3 (c + 1) := by
      rw [qBrace_add_two, qBrace_add_two, qBrace_add_one, hq, ← qPow_mul_qPow, qPow_three_two]
      field_simp
      linear_combination (qPow 3 a ^ 2 * qPow 3 b ^ 2 - 1) * qPow_three_one_sq
    rw [hs, neg_smul, mul_smul, ← smul_neg] at hg
    have := smul_right_injective _ h1 hg
    rw [neg_smul, ← this, neg_neg]
  refine ⟨hX, ?_⟩
  rw [hY, hX, smul_smul]
  congr 1
  ring

/-- The values of a morphism to `V_(a+b)` at the products of the weight of `v₁`. -/
theorem join_one_one (hc : c = a + b) (h2 : qBrace 3 (c + 2) ≠ 0)
    (h01 : g.hom.1 (vec a 0 ⊗ₜ vec b 1) = -qBrace 3 (c + 2) • vec c 0)
    (h10 : g.hom.1 (vec a 1 ⊗ₜ vec b 0) =
      (-qPow 3 1 * (qPow 3 a)⁻¹ * qBrace 3 (c + 2)) • vec c 0) :
    g.hom.1 (vec a 1 ⊗ₜ vec b 1) =
        (-qBrace 3 (b + 2) * qPow 3 1 * (qPow 3 a)⁻¹ - qBrace 3 (a + 2) * qPow 3 b) • vec c 1 ∧
      g.hom.1 (vec a 2 ⊗ₜ vec b 0) =
        (qBrace 3 (a + 1) * qPow 3 b * (qPow 3 a)⁻¹) • vec c 1 := by
  have hq : qPow 3 c = qPow 3 a * qPow 3 b := by rw [hc, qPow_mul_qPow]
  constructor
  · obtain ⟨y, hy⟩ := eq_smul_vec_one (u := g.hom.1 (vec a 1 ⊗ₜ vec b 1)) (by
      rw [← map_rho, K_tmul, K_vec, K_vec, smul_tmul_smul, map_smul, qPow_weight_one,
        qPow_weight_one, hq])
    rw [hy]
    congr 1
    refine eq_of_E_smul_vec_one h2 ?_
    rw [← hy, ← map_rho, E_tmul, E_vec_one, E_vec_one, K_vec, qPow_weight_one, tmul_smul,
      smul_tmul_smul, map_add, map_smul, map_smul, h01, h10, smul_smul, smul_smul, ← add_smul]
    congr 1
    ring
  · obtain ⟨y, hy⟩ := eq_smul_vec_one (u := g.hom.1 (vec a 2 ⊗ₜ vec b 0)) (by
      rw [← map_rho, K_tmul, K_vec, K_vec, smul_tmul_smul, map_smul, qPow_weight_two,
        qPow_weight_zero, hq]
      congr 1
      linear_combination -(qPow 3 a * qPow 3 b) * qPow_three_one_sq)
    rw [hy]
    congr 1
    refine eq_of_E_smul_vec_one h2 ?_
    rw [← hy, ← map_rho, E_tmul, E_vec_zero, E_vec_two, K_vec, qPow_weight_zero, tmul_zero,
      zero_add, smul_tmul_smul, map_smul, h10, smul_smul]
    congr 1
    linear_combination (-qBrace 3 (a + 1) / qBrace 3 1 * qPow 3 b * (qPow 3 a)⁻¹ *
      qBrace 3 (c + 2)) * qPow_three_one_sq

/-- The value of a morphism to `V_(a+b+2)` at `v₁ ⊗ v₀`. -/
theorem join_one_zero (hc : c = a + b + 2) (h2 : qBrace 3 (c + 2) ≠ 0)
    (h00 : g.hom.1 (vec a 0 ⊗ₜ vec b 0) = (qBrace 3 (c + 1) * qBrace 3 (c + 2)) • vec c 0) :
    g.hom.1 (vec a 1 ⊗ₜ vec b 0) =
      (qBrace 3 (a + 2) * qPow 3 (b + 2) * qBrace 3 (c + 1)) • vec c 1 := by
  have hq : qPow 3 c = qPow 3 a * (qPow 3 b * (qPow 3 1 - 1)) := by
    rw [hc, ← qPow_mul_qPow, ← qPow_mul_qPow, qPow_three_two, mul_assoc]
  obtain ⟨y, hy⟩ := eq_smul_vec_one (u := g.hom.1 (vec a 1 ⊗ₜ vec b 0)) (by
    rw [← map_rho, K_tmul, K_vec, K_vec, smul_tmul_smul, map_smul, qPow_weight_one,
      qPow_weight_zero, hq])
  rw [hy]
  congr 1
  refine eq_of_E_smul_vec_one h2 ?_
  rw [← hy, ← map_rho, E_tmul, E_vec_zero, E_vec_one, K_vec, qPow_weight_zero, tmul_zero, zero_add,
    smul_tmul_smul, map_smul, h00, smul_smul, ← qPow_mul_qPow, qPow_three_two]
  congr 1
  ring

end QuantumGroup.SemiRestricted.WeightRep
