/-
Recoupling three modules `V_α` at the sixth root of unity.
-/
import Canon.Lemmas.FurtherTheory.ModifiedSixJ.SlTwo.Joins

/-!
# Recoupling the modules `V_α` at `r = 3`

Embeddings `s₁ : V_m ⟶ V_k ⊗ V_l` and `s₂ : V_k ⟶ V_i ⊗ V_j` and a morphism
`g : V_j ⊗ V_l ⟶ V_n` make a morphism `V_m ⟶ V_i ⊗ V_n`, which is a multiple of the standard
embedding `s₄`. This file computes the factor for standard embeddings in the four cases

* `k = i + j + 2`, `n = j + l + 2`: the factor is `{n+1} {n+2}`
  (`QuantumGroup.SemiRestricted.WeightRep.recouple_top`);
* `k = i + j`, `n = j + l + 2`, `m = i + n`: the factor is `{j+2} {n+1}`
  (`QuantumGroup.SemiRestricted.WeightRep.recouple_mid_top`);
* `k = i + j`, `n = j + l`, `m = i + n + 2`: the factor is `{i+2} {n+2}`
  (`QuantumGroup.SemiRestricted.WeightRep.recouple_top_mid`);
* `k = i + j`, `n = j + l`, `m = i + n`: the factor is a sum of six powers of `q`
  (`QuantumGroup.SemiRestricted.WeightRep.recouple_mid`).
-/

open CategoryTheory MonoidalCategory TensorProduct CGP

namespace QuantumGroup.SemiRestricted.WeightRep

/-- Morphisms from `V_c` agree when they do at the highest vector. -/
theorem hom_ext_vec {c : ℂ} {W : WeightRep 3} {f g : typical 3 c ⟶ W}
    (h : f.hom.1 (vec c 0) = g.hom.1 (vec c 0)) : f = g := by
  have h1 : f.hom.1 (vec c 1) = g.hom.1 (vec c 1) := by
    rw [← F_vec_zero, map_rho, map_rho, h]
  have h2 : f.hom.1 (vec c 2) = g.hom.1 (vec c 2) := by
    rw [← F_vec_one, map_rho, map_rho, h1]
  refine ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext (LinearMap.ext fun u => ?_))
  obtain ⟨x, y, z, rfl⟩ := eq_sum_vec u
  simp only [map_add, map_smul, h, h1, h2]

variable {i j k l m n : ℂ}

/-- The factor when every embedding is at the highest vector. -/
theorem recouple_top (s₁ : typical 3 m ⟶ typical 3 k ⊗ typical 3 l)
    (s₂ : typical 3 k ⟶ typical 3 i ⊗ typical 3 j) (g : typical 3 j ⊗ typical 3 l ⟶ typical 3 n)
    (s₄ : typical 3 m ⟶ typical 3 i ⊗ typical 3 n)
    (h₁ : s₁.hom.1 (vec m 0) = vec k 0 ⊗ₜ[ℂ] vec l 0)
    (h₂ : s₂.hom.1 (vec k 0) = vec i 0 ⊗ₜ[ℂ] vec j 0)
    (hg : g.hom.1 (vec j 0 ⊗ₜ[ℂ] vec l 0) = (qBrace 3 (n + 1) * qBrace 3 (n + 2)) • vec n 0)
    (h₄ : s₄.hom.1 (vec m 0) = vec i 0 ⊗ₜ[ℂ] vec n 0) :
    s₁ ≫ s₂ ▷ typical 3 l ≫ (α_ _ _ _).hom ≫ typical 3 i ◁ g =
      (qBrace 3 (n + 1) * qBrace 3 (n + 2)) • s₄ := by
  refine hom_ext_vec ?_
  change TensorProduct.map .id g.hom.1 (TensorProduct.assoc ℂ _ _ _
    (TensorProduct.map s₂.hom.1 .id (s₁.hom.1 (vec m 0)))) =
      (qBrace 3 (n + 1) * qBrace 3 (n + 2)) • s₄.hom.1 (vec m 0)
  rw [h₁, map_tmul, h₂, LinearMap.id_apply, assoc_tmul, map_tmul, hg, h₄, LinearMap.id_apply,
    tmul_smul]

/-- The factor when `V_k` and the second copy of `V_m` are middle components. -/
theorem recouple_mid_top (hn : n = j + l + 2) (h2 : qBrace 3 (n + 2) ≠ 0)
    (s₁ : typical 3 m ⟶ typical 3 k ⊗ typical 3 l)
    (s₂ : typical 3 k ⟶ typical 3 i ⊗ typical 3 j) (g : typical 3 j ⊗ typical 3 l ⟶ typical 3 n)
    (s₄ : typical 3 m ⟶ typical 3 i ⊗ typical 3 n)
    (h₁ : s₁.hom.1 (vec m 0) = vec k 0 ⊗ₜ[ℂ] vec l 0)
    (h₂ : s₂.hom.1 (vec k 0) = (qBrace 3 (i + 2) * qPow 3 (j + 2)) • (vec i 0 ⊗ₜ[ℂ] vec j 1) -
      qBrace 3 (j + 2) • (vec i 1 ⊗ₜ[ℂ] vec j 0))
    (hg : g.hom.1 (vec j 0 ⊗ₜ[ℂ] vec l 0) = (qBrace 3 (n + 1) * qBrace 3 (n + 2)) • vec n 0)
    (h₄ : s₄.hom.1 (vec m 0) = (qBrace 3 (i + 2) * qPow 3 (n + 2)) • (vec i 0 ⊗ₜ[ℂ] vec n 1) -
      qBrace 3 (n + 2) • (vec i 1 ⊗ₜ[ℂ] vec n 0)) :
    s₁ ≫ s₂ ▷ typical 3 l ≫ (α_ _ _ _).hom ≫ typical 3 i ◁ g =
      (qBrace 3 (j + 2) * qBrace 3 (n + 1)) • s₄ := by
  refine hom_ext_vec ?_
  change TensorProduct.map .id g.hom.1 (TensorProduct.assoc ℂ _ _ _
    (TensorProduct.map s₂.hom.1 .id (s₁.hom.1 (vec m 0)))) =
      (qBrace 3 (j + 2) * qBrace 3 (n + 1)) • s₄.hom.1 (vec m 0)
  have hq : qPow 3 (n + 2) = qPow 3 (j + 2) * qPow 3 (l + 2) := by
    rw [qPow_mul_qPow, hn]
    congr 1
    ring
  rw [h₁, map_tmul, h₂, LinearMap.id_apply, sub_tmul, map_sub, map_sub, ← smul_tmul', ← smul_tmul',
    map_smul, map_smul, map_smul, map_smul, assoc_tmul, assoc_tmul, map_tmul, map_tmul, hg,
    join_one_zero g hn h2 hg, h₄, LinearMap.id_apply, LinearMap.id_apply, tmul_smul, tmul_smul, hq]
  module

/-- The factor when `V_k` and `V_n` are middle components. -/
theorem recouple_top_mid (hn : n = j + l) (h1 : qBrace 3 (n + 1) ≠ 0)
    (s₁ : typical 3 m ⟶ typical 3 k ⊗ typical 3 l)
    (s₂ : typical 3 k ⟶ typical 3 i ⊗ typical 3 j) (g : typical 3 j ⊗ typical 3 l ⟶ typical 3 n)
    (s₄ : typical 3 m ⟶ typical 3 i ⊗ typical 3 n)
    (h₁ : s₁.hom.1 (vec m 0) = vec k 0 ⊗ₜ[ℂ] vec l 0)
    (h₂ : s₂.hom.1 (vec k 0) = (qBrace 3 (i + 2) * qPow 3 (j + 2)) • (vec i 0 ⊗ₜ[ℂ] vec j 1) -
      qBrace 3 (j + 2) • (vec i 1 ⊗ₜ[ℂ] vec j 0))
    (hg : g.hom.1 ((qBrace 3 (j + 2) * qPow 3 (l + 2)) • (vec j 0 ⊗ₜ[ℂ] vec l 1) -
      qBrace 3 (l + 2) • (vec j 1 ⊗ₜ[ℂ] vec l 0)) =
        (qBrace 3 (n + 1) * qBrace 3 (n + 2)) • vec n 0)
    (h₄ : s₄.hom.1 (vec m 0) = vec i 0 ⊗ₜ[ℂ] vec n 0) :
    s₁ ≫ s₂ ▷ typical 3 l ≫ (α_ _ _ _).hom ≫ typical 3 i ◁ g =
      (qBrace 3 (i + 2) * qBrace 3 (n + 2)) • s₄ := by
  refine hom_ext_vec ?_
  change TensorProduct.map .id g.hom.1 (TensorProduct.assoc ℂ _ _ _
    (TensorProduct.map s₂.hom.1 .id (s₁.hom.1 (vec m 0)))) =
      (qBrace 3 (i + 2) * qBrace 3 (n + 2)) • s₄.hom.1 (vec m 0)
  rw [h₁, map_tmul, h₂, LinearMap.id_apply, sub_tmul, map_sub, map_sub, ← smul_tmul', ← smul_tmul',
    map_smul, map_smul, map_smul, map_smul, assoc_tmul, assoc_tmul, map_tmul, map_tmul,
    join_zero_zero g hn h1, (join_zero_one g hn h1 hg).2, tmul_zero, smul_zero, sub_zero, h₄,
    LinearMap.id_apply, tmul_smul, smul_smul, ← qPow_mul_qPow, qPow_three_two]
  congr 1
  have hB : qPow 3 j ≠ 0 := QPow.ne_zero 3 j
  field_simp
  linear_combination -(qBrace 3 (i + 2) * qBrace 3 (n + 2)) * qPow_three_one_sq

/-- The factor when every embedding is of a middle component. -/
theorem recouple_mid (hk : k = i + j) (hn : n = j + l) (h1 : qBrace 3 (n + 1) ≠ 0)
    (h2 : qBrace 3 (n + 2) ≠ 0)
    (s₁ : typical 3 m ⟶ typical 3 k ⊗ typical 3 l)
    (s₂ : typical 3 k ⟶ typical 3 i ⊗ typical 3 j) (g : typical 3 j ⊗ typical 3 l ⟶ typical 3 n)
    (s₄ : typical 3 m ⟶ typical 3 i ⊗ typical 3 n)
    (h₁ : s₁.hom.1 (vec m 0) = (qBrace 3 (k + 2) * qPow 3 (l + 2)) • (vec k 0 ⊗ₜ[ℂ] vec l 1) -
      qBrace 3 (l + 2) • (vec k 1 ⊗ₜ[ℂ] vec l 0))
    (h₂ : s₂.hom.1 (vec k 0) = (qBrace 3 (i + 2) * qPow 3 (j + 2)) • (vec i 0 ⊗ₜ[ℂ] vec j 1) -
      qBrace 3 (j + 2) • (vec i 1 ⊗ₜ[ℂ] vec j 0))
    (hg : g.hom.1 ((qBrace 3 (j + 2) * qPow 3 (l + 2)) • (vec j 0 ⊗ₜ[ℂ] vec l 1) -
      qBrace 3 (l + 2) • (vec j 1 ⊗ₜ[ℂ] vec l 0)) =
        (qBrace 3 (n + 1) * qBrace 3 (n + 2)) • vec n 0)
    (h₄ : s₄.hom.1 (vec m 0) = (qBrace 3 (i + 2) * qPow 3 (n + 2)) • (vec i 0 ⊗ₜ[ℂ] vec n 1) -
      qBrace 3 (n + 2) • (vec i 1 ⊗ₜ[ℂ] vec n 0)) :
    s₁ ≫ s₂ ▷ typical 3 l ≫ (α_ _ _ _).hom ≫ typical 3 i ◁ g =
      (-(qPow 3 (i + j - n) + qPow 3 (i - j + n) + qPow 3 (i + j + n) + qPow 3 (-(i + j - n)) +
        qPow 3 (-(i - j + n)) + qPow 3 (-(i + j + n)))) • s₄ := by
  obtain ⟨T, hT⟩ : ∃ T, T = -(qPow 3 (i + j - n) + qPow 3 (i - j + n) + qPow 3 (i + j + n) +
    qPow 3 (-(i + j - n)) + qPow 3 (-(i - j + n)) + qPow 3 (-(i + j + n))) := ⟨_, rfl⟩
  rw [← hT]
  obtain ⟨R, hR, hR'⟩ : ∃ R : ((typical 3 i ⊗ typical 3 j : WeightRep 3).obj.V ⊗[ℂ]
      (typical 3 l).obj.V) →ₗ[ℂ] (typical 3 i ⊗ typical 3 n : WeightRep 3).obj.V,
      (s₁ ≫ s₂ ▷ typical 3 l ≫ (α_ _ _ _).hom ≫ typical 3 i ◁ g).hom.1 (vec m 0) =
        R (TensorProduct.map s₂.hom.1 .id (s₁.hom.1 (vec m 0))) ∧
      ∀ a b c, R ((vec i a ⊗ₜ vec j b) ⊗ₜ vec l c) =
        vec i a ⊗ₜ[ℂ] g.hom.1 (vec j b ⊗ₜ vec l c) :=
    ⟨TensorProduct.map .id g.hom.1 ∘ₗ (TensorProduct.assoc ℂ _ _ _).toLinearMap, rfl,
      fun _ _ _ => rfl⟩
  refine hom_ext_vec (hR.trans ?_)
  change _ = T • s₄.hom.1 (vec m 0)
  obtain ⟨g01, g10⟩ := join_zero_one g hn h1 hg
  obtain ⟨g11, g20⟩ := join_one_one g hn h2 g01 g10
  have g00 := join_zero_zero g hn h1
  have h₂' : s₂.hom.1 (vec k 1) = (qBrace 3 (i + 2) * qPow 3 (j + 2)) •
      ((-(qPow 3 i)⁻¹ * qPow 3 1) • (vec i 0 ⊗ₜ[ℂ] vec j 2) + vec i 1 ⊗ₜ[ℂ] vec j 1) -
      qBrace 3 (j + 2) • ((qPow 3 i)⁻¹ • (vec i 1 ⊗ₜ[ℂ] vec j 1) + vec i 2 ⊗ₜ[ℂ] vec j 0) := by
    rw [← F_vec_zero, map_rho, h₂, map_sub, map_smul, map_smul, F_tmul, F_tmul, F_vec_zero,
      F_vec_one, F_vec_zero, F_vec_one, Kinv_apply (K_vec i 0), Kinv_apply (K_vec i 1),
      qPow_neg_weight_zero, qPow_neg_weight_one, ← smul_tmul', ← smul_tmul']
    module
  rw [h₁, h₄]
  simp only [map_sub, map_smul, map_tmul, h₂, h₂', LinearMap.id_apply, sub_tmul, add_tmul, map_add,
    ← smul_tmul', hR', g00, g01, g10, g11, g20, tmul_smul, tmul_zero]
  have hA : qPow 3 i ≠ 0 := QPow.ne_zero 3 i
  have hB : qPow 3 j ≠ 0 := QPow.ne_zero 3 j
  have hC : qPow 3 l ≠ 0 := QPow.ne_zero 3 l
  have hT' : T = -(qPow 3 i * (qPow 3 l)⁻¹ + qPow 3 i * qPow 3 l +
      qPow 3 i * (qPow 3 j * (qPow 3 j * qPow 3 l)) + (qPow 3 i)⁻¹ * qPow 3 l +
      (qPow 3 i)⁻¹ * (qPow 3 l)⁻¹ +
      (qPow 3 i)⁻¹ * ((qPow 3 j)⁻¹ * ((qPow 3 j)⁻¹ * (qPow 3 l)⁻¹))) := by
    simp only [← qPow_neg_eq_inv, qPow_mul_qPow]
    rw [hT, hn]
    congr 2 <;> ring_nf
  have qn : qPow 3 n = qPow 3 j * qPow 3 l := by rw [hn, qPow_mul_qPow]
  have qk : qPow 3 k = qPow 3 i * qPow 3 j := by rw [hk, qPow_mul_qPow]
  simp only [qBrace_add_two, qBrace_add_one, ← qPow_mul_qPow, qPow_three_two, qn, qk, hT']
  generalize vec i 0 ⊗ₜ[ℂ] vec n 1 = P
  generalize vec i 1 ⊗ₜ[ℂ] vec n 0 = Q
  generalize qPow 3 i = A at *
  generalize qPow 3 j = B at *
  generalize qPow 3 l = C at *
  have w2 := qPow_three_one_sq
  generalize qPow 3 1 = w at *
  match_scalars
  · field_simp
    linear_combination ((w - 1) * (A ^ 2 * (w - 1) + w) * (1 + A ^ 2 * B ^ 2 +
      A ^ 2 * B ^ 2 * C ^ 2 + A ^ 2 * B ^ 2 * C ^ 2 * w - A ^ 2 * B ^ 2 * C ^ 2 * w ^ 2 +
      A ^ 2 * B ^ 2 * w - A ^ 2 * B ^ 2 * w ^ 2 + 2 * A ^ 2 * B ^ 4 * C ^ 2 -
      A ^ 2 * B ^ 4 * C ^ 2 * w + B ^ 2 + B ^ 2 * C ^ 2 + B ^ 2 * w + C ^ 2 * w - C ^ 2 * w ^ 2 +
      w - w ^ 2)) * w2
  · field_simp
    linear_combination ((B ^ 2 * (w - 1) * C ^ 2 + w) * (-1 - A ^ 2 * B ^ 2 -
      A ^ 2 * B ^ 2 * C ^ 2 - A ^ 2 * B ^ 2 * C ^ 2 * w + A ^ 2 * B ^ 2 * C ^ 2 * w ^ 2 -
      A ^ 2 * B ^ 2 * w + A ^ 2 * B ^ 2 * w ^ 2 - 2 * A ^ 2 * B ^ 4 * C ^ 2 +
      A ^ 2 * B ^ 4 * C ^ 2 * w - B ^ 2 - B ^ 2 * C ^ 2 - B ^ 2 * C ^ 2 * w +
      B ^ 2 * C ^ 2 * w ^ 2 - B ^ 2 * w + B ^ 2 * w ^ 2 - w)) * w2

end QuantumGroup.SemiRestricted.WeightRep
