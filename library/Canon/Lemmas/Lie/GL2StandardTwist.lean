import Canon.Algebra.Lie.Bialgebra.Defs

/-!
# The standard classical `r`-matrix of `𝔤𝔩₂`

On `𝔤𝔩₂(ℚ)`, the `2 × 2` matrices with the commutator, write `Eᵢⱼ` for the elementary matrices.
Half the Casimir element of the trace form, `c = ½ Σᵢⱼ Eᵢⱼ ⊗ Eⱼᵢ`, and the antisymmetric tensor
`t = ½ (E₁₀ ⊗ E₀₁ - E₀₁ ⊗ E₁₀)` add up to the standard classical `r`-matrix
`r = ½ (E₀₀ ⊗ E₀₀ + E₁₁ ⊗ E₁₁) + E₁₀ ⊗ E₀₁`.

* `LieAlgebra.GL2.classicalYangBaxter_twist`: the classical Yang–Baxter expression of `t` is
  `-[c₁₂, c₁₃]`.
* `LieAlgebra.GL2.bracketOneTwoOneThree_casimir_ne_zero`: the trivector `[c₁₂, c₁₃]` is not zero.
-/

noncomputable section

open TensorProduct

namespace LieAlgebra.GL2

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `𝔤𝔩₂(ℚ)`: the `2 × 2` rational matrices, with the commutator as Lie bracket. -/
abbrev 𝔤 : Type := Matrix (Fin 2) (Fin 2) ℚ

/-- `⁅Eᵢⱼ, Eₖₗ⁆ = δⱼₖ Eᵢₗ - δₗᵢ Eₖⱼ`. -/
theorem lie_single (i j k l : Fin 2) :
    (⁅Matrix.single i j (1 : ℚ), Matrix.single k l (1 : ℚ)⁆ : 𝔤) =
      (if j = k then Matrix.single i l 1 else 0) - (if l = i then Matrix.single k j 1 else 0) := by
  rw [Ring.lie_def]
  split_ifs with h1 h2 h2 <;>
    simp [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne, h1, h2]

/-- Half the Casimir element of the trace form of `𝔤𝔩₂`: `c = ½ Σᵢⱼ Eᵢⱼ ⊗ Eⱼᵢ`. -/
def casimir : 𝔤 ⊗[ℚ] 𝔤 :=
  (1 / 2 : ℚ) • (Matrix.single 0 0 1 ⊗ₜ Matrix.single 0 0 1 +
    Matrix.single 1 1 1 ⊗ₜ Matrix.single 1 1 1 + Matrix.single 0 1 1 ⊗ₜ Matrix.single 1 0 1 +
    Matrix.single 1 0 1 ⊗ₜ Matrix.single 0 1 1)

/-- The antisymmetric part of the standard `r`-matrix of `𝔤𝔩₂`: `t = ½ (E₁₀ ⊗ E₀₁ - E₀₁ ⊗ E₁₀)`. -/
def twist : 𝔤 ⊗[ℚ] 𝔤 :=
  (1 / 2 : ℚ) • (Matrix.single 1 0 1 ⊗ₜ Matrix.single 0 1 1 -
    Matrix.single 0 1 1 ⊗ₜ Matrix.single 1 0 1)

/-- The linear map `u ⊗ v ↦ [u₁₂, v₁₃]`: `(a ⊗ b) ⊗ (e ⊗ f) ↦ ⁅a, e⁆ ⊗ b ⊗ f`. -/
def bracketOneTwoOneThree : (𝔤 ⊗[ℚ] 𝔤) ⊗[ℚ] (𝔤 ⊗[ℚ] 𝔤) →ₗ[ℚ] 𝔤 ⊗[ℚ] (𝔤 ⊗[ℚ] 𝔤) :=
  (LieModule.toModuleHom ℚ 𝔤 𝔤 : 𝔤 ⊗[ℚ] 𝔤 →ₗ[ℚ] 𝔤).rTensor (𝔤 ⊗[ℚ] 𝔤) ∘ₗ
    (TensorProduct.tensorTensorTensorComm ℚ 𝔤 𝔤 𝔤 𝔤).toLinearMap

/-- The map `bracketOneTwoOneThree` sends `(a ⊗ b) ⊗ (e ⊗ f)` to `⁅a, e⁆ ⊗ b ⊗ f`. -/
theorem bracketOneTwoOneThree_tmul (a b e f : 𝔤) :
    bracketOneTwoOneThree ((a ⊗ₜ b) ⊗ₜ (e ⊗ₜ f)) = ⁅a, e⁆ ⊗ₜ (b ⊗ₜ f) := by
  simp [bracketOneTwoOneThree]

/-- The linear map behind the classical Yang–Baxter expression:
`(a ⊗ b) ⊗ (e ⊗ f) ↦ ⁅a, e⁆ ⊗ b ⊗ f + a ⊗ ⁅b, e⁆ ⊗ f + a ⊗ e ⊗ ⁅b, f⁆`. -/
def yangBaxterMap : (𝔤 ⊗[ℚ] 𝔤) ⊗[ℚ] (𝔤 ⊗[ℚ] 𝔤) →ₗ[ℚ] 𝔤 ⊗[ℚ] (𝔤 ⊗[ℚ] 𝔤) :=
  let μ : 𝔤 ⊗[ℚ] 𝔤 →ₗ[ℚ] 𝔤 := (LieModule.toModuleHom ℚ 𝔤 𝔤 : 𝔤 ⊗[ℚ] 𝔤 →ₗ[ℚ] 𝔤)
  let t := (TensorProduct.tensorTensorTensorComm ℚ 𝔤 𝔤 𝔤 𝔤).toLinearMap
  μ.rTensor (𝔤 ⊗[ℚ] 𝔤) ∘ₗ t +
    (μ.rTensor 𝔤).lTensor 𝔤 ∘ₗ (TensorProduct.assoc ℚ 𝔤 𝔤 𝔤).symm.toLinearMap.lTensor 𝔤 ∘ₗ
      (TensorProduct.assoc ℚ 𝔤 𝔤 (𝔤 ⊗[ℚ] 𝔤)).toLinearMap +
    (TensorProduct.assoc ℚ 𝔤 𝔤 𝔤).toLinearMap ∘ₗ μ.lTensor (𝔤 ⊗[ℚ] 𝔤) ∘ₗ t

/-- The classical Yang–Baxter expression of a tensor `r` of `𝔤𝔩₂ ⊗ 𝔤𝔩₂` is the value of
`yangBaxterMap` at `r ⊗ r`. -/
theorem classicalYangBaxter_eq (r : 𝔤 ⊗[ℚ] 𝔤) :
    classicalYangBaxter ℚ r = yangBaxterMap (r ⊗ₜ r) := rfl

/-- The map `yangBaxterMap` sends `(a ⊗ b) ⊗ (e ⊗ f)` to `⁅a, e⁆ ⊗ b ⊗ f + a ⊗ ⁅b, e⁆ ⊗ f + a ⊗ e ⊗
⁅b, f⁆`. -/
theorem yangBaxterMap_tmul (a b e f : 𝔤) : yangBaxterMap ((a ⊗ₜ b) ⊗ₜ (e ⊗ₜ f)) =
    ⁅a, e⁆ ⊗ₜ (b ⊗ₜ f) + a ⊗ₜ (⁅b, e⁆ ⊗ₜ f) + a ⊗ₜ (e ⊗ₜ ⁅b, f⁆) := by
  simp [yangBaxterMap]

/-- On `𝔤𝔩₂` the classical Yang–Baxter expression of `t = ½ (E₁₀ ⊗ E₀₁ - E₀₁ ⊗ E₁₀)` is
`-[c₁₂, c₁₃]`, for `c` half the Casimir element of the trace form. -/
theorem classicalYangBaxter_twist :
    classicalYangBaxter ℚ twist = -bracketOneTwoOneThree (casimir ⊗ₜ casimir) := by
  rw [classicalYangBaxter_eq]
  simp only [twist, casimir, tmul_add, add_tmul, tmul_sub, sub_tmul, ← smul_tmul', tmul_smul,
    map_add, map_sub, map_smul, yangBaxterMap_tmul, bracketOneTwoOneThree_tmul, lie_single]
  simp only [Fin.isValue, Fin.reduceEq, if_true, if_false, sub_zero, zero_sub, tmul_zero,
    zero_tmul]
  module

/-- The coefficient of `Eᵢⱼ ⊗ Eₖₗ ⊗ Eₘₙ` in a tensor of `𝔤𝔩₂ ⊗ 𝔤𝔩₂ ⊗ 𝔤𝔩₂`. -/
def coeff (i j k l m n : Fin 2) : 𝔤 ⊗[ℚ] (𝔤 ⊗[ℚ] 𝔤) →ₗ[ℚ] ℚ :=
  LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (Matrix.entryLinearMap ℚ ℚ i j)
    (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (Matrix.entryLinearMap ℚ ℚ k l)
      (Matrix.entryLinearMap ℚ ℚ m n))

/-- The coefficient of `Eᵢⱼ ⊗ Eₖₗ ⊗ Eₘₙ` in the tensor `x ⊗ y ⊗ z` is the product of the entries `x
i j`, `y k l` and `z m n`. -/
theorem coeff_tmul (i j k l m n : Fin 2) (x y z : 𝔤) :
    coeff i j k l m n (x ⊗ₜ (y ⊗ₜ z)) = x i j * (y k l * z m n) := by
  simp [coeff]

/-- In `[c₁₂, c₁₃]`, for `c` half the Casimir element, the coefficient of `E₀₁ ⊗ E₁₀ ⊗ E₀₀` is
`-¼`. -/
theorem coeff_bracketOneTwoOneThree_casimir :
    coeff 0 1 1 0 0 0 (bracketOneTwoOneThree (casimir ⊗ₜ casimir)) = -(1 / 4) := by
  simp only [casimir, tmul_add, add_tmul, ← smul_tmul', tmul_smul, map_add, map_smul,
    bracketOneTwoOneThree_tmul, lie_single]
  simp [coeff_tmul]
  norm_num

/-- The trivector `[c₁₂, c₁₃]` of half the Casimir element of `𝔤𝔩₂` is not zero. -/
theorem bracketOneTwoOneThree_casimir_ne_zero :
    bracketOneTwoOneThree (casimir ⊗ₜ casimir) ≠ 0 := by
  intro h
  have h2 := coeff_bracketOneTwoOneThree_casimir
  rw [h, map_zero] at h2
  norm_num at h2

end LieAlgebra.GL2
