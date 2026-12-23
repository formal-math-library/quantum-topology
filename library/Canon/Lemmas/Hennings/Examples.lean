/-
Ribbon Hopf algebras with an integral on which the Hennings invariant is computed.
-/
import Canon.Hopf.Ribbon
import Canon.Hopf.Integral
import Canon.Lemmas.Hopf.Ribbon
import Canon.Lemmas.Hopf.RMatrix
import Canon.Lemmas.Hopf.Integral
import Canon.Lemmas.Hopf.KleinFour
import Canon.Lemmas.Hopf.RMatrixExamples
import Canon.Lemmas.Hopf.GroupSum
import Canon.Lemmas.Hopf.CyclicThree
import Canon.Lemmas.Hopf.CyclicThreeFactorizable

/-!
# Data for the Hennings invariant

The Hennings invariant needs a finite-dimensional ribbon Hopf algebra `H` with universal R-matrix
`∑ j, s j ⊗ t j`, ribbon element `v`, balancing element `G` and a right integral `λ` with
`λ(v) λ(v⁻¹) ≠ 0`.  This file checks these conditions for the smallest example.

* The ground field `k`, as a Hopf algebra over itself, with `R = 1 ⊗ 1`, `v = 1`, `G = 1` and
  the right integral `c · id`.
* The double of the group of order two: the group algebra of `ℤ/2 × ℤ/2` with generators `a`,
  `b`, the R-matrix `½ (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)`, the ribbon element
  `v = ½ (1 + b + a - b a)`, `G = 1` and the right integral that reads the coefficient of the
  unit.  It is factorizable, `v⁻¹ = v`, `λ(1) = 1` and `λ(v) = ½`.
* The group algebra of `ℤ/3` with generator `g`, the R-matrix `⅓ ∑ ζ^(-a b) g^a ⊗ g^b` of a
  primitive cube root of unity `ζ`, the ribbon element `v = ⅓ ((1 + 2 ζ²) + (2 + ζ) (g + g²))`,
  `G = 1` and the right integral that reads the coefficient of the unit.  Here
  `λ(v) = ⅓ (1 + 2 ζ²)` and `λ(v⁻¹) = ⅓ (1 + 2 ζ)` are different when `2 ≠ 0`.
-/

namespace Hennings

open TensorProduct HopfAlgebra

section Field

variable (k : Type*) [Field k]

/-- A sum with one term `1 ⊗ 1` is the unit of the tensor square. -/
theorem sum_fin_one_one_tmul_one : (∑ _j : Fin 1, (1 : k) ⊗ₜ[k] (1 : k)) = 1 := by
  simp [Algebra.TensorProduct.one_def]

/-- The ground field, as a Hopf algebra over itself, is a ribbon Hopf algebra with the universal
R-matrix `1 ⊗ 1` and the ribbon element `1`. -/
theorem isRibbonElement_field :
    Hopf.IsRibbonElement k (∑ _j : Fin 1, (1 : k) ⊗ₜ[k] (1 : k)) 1 := by
  rw [sum_fin_one_one_tmul_one]
  refine Hopf.isRibbonElement_one_iff.2 ⟨Hopf.isUniversalRMatrix_one_iff.2 fun x => ?_, ?_⟩
  · have h : x ⊗ₜ[k] (1 : k) = (1 : k) ⊗ₜ[k] x := by
      simpa using TensorProduct.smul_tmul x (1 : k) (1 : k)
    simp [CommSemiring.comul_apply, h]
  · simp [Hopf.comm_one]

/-- The balancing element of the ground field with `R = 1 ⊗ 1` and `v = 1` is `1`. -/
theorem balancingElement_field :
    Hopf.balancingElement k (∑ _j : Fin 1, (1 : k) ⊗ₜ[k] (1 : k)) 1 = 1 := by
  rw [sum_fin_one_one_tmul_one, Hopf.balancingElement, Ring.inverse_one, mul_one,
    Hopf.drinfeldElement, Algebra.TensorProduct.one_def]
  simp

/-- Every multiple of the identity is a right integral on the ground field. -/
theorem isRightIntegralOn_smul_id (c : k) :
    Hopf.IsRightIntegralOn k (c • (LinearMap.id : k →ₗ[k] k)) := by
  intro x
  simp [CommSemiring.comul_apply]

end Field

/-! ### The double of the group of order two -/

section Toric

open Hopf.KleinFour

variable (𝕜 : Type*) [Field 𝕜] [Invertible (2 : 𝕜)]

/-- The first legs of the R-matrix `½ (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)` of the double of the
group of order two, written with four terms: `½`, `½`, `½ a`, `-½ a`. -/
noncomputable def toricLeft : Fin 4 → MonoidAlgebra 𝕜 (ℤˣ × ℤˣ) :=
  ![(⅟2 : 𝕜) • 1, (⅟2 : 𝕜) • 1, (⅟2 : 𝕜) • genA 𝕜, -((⅟2 : 𝕜) • genA 𝕜)]

/-- The second legs of the R-matrix `½ (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)` of the double of the
group of order two, written with four terms: `1`, `b`, `1`, `b`. -/
noncomputable def toricRight : Fin 4 → MonoidAlgebra 𝕜 (ℤˣ × ℤˣ) :=
  ![1, genB 𝕜, 1, genB 𝕜]

/-- The ribbon element `½ (1 + b + a - b a)` of the double of the group of order two. -/
noncomputable def toricRibbon : MonoidAlgebra 𝕜 (ℤˣ × ℤˣ) :=
  (⅟2 : 𝕜) • (1 + genB 𝕜 + genA 𝕜 - genB 𝕜 * genA 𝕜)

/-- The four pairs of legs add up to the R-matrix `½ (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)`. -/
theorem sum_toricLeft_tmul_toricRight :
    ∑ j, toricLeft 𝕜 j ⊗ₜ[𝕜] toricRight 𝕜 j =
      Hopf.Bicharacter.rMatrix 𝕜 (genA 𝕜) (genB 𝕜) := by
  simp [toricLeft, toricRight, Hopf.Bicharacter.rMatrix, Hopf.Bicharacter.tensor,
    Fin.sum_univ_four, smul_add, TensorProduct.smul_tmul', TensorProduct.neg_tmul,
    sub_eq_add_neg]

/-- The ribbon element is the Drinfeld element of the R-matrix. -/
theorem toricRibbon_eq_drinfeldElement :
    toricRibbon 𝕜 = Hopf.drinfeldElement 𝕜 (∑ j, toricLeft 𝕜 j ⊗ₜ[𝕜] toricRight 𝕜 j) := by
  rw [sum_toricLeft_tmul_toricRight, Hopf.Bicharacter.drinfeldElement_rMatrix (genA 𝕜)
    (isGroupLikeElem_genB 𝕜) (genB_mul_self 𝕜), toricRibbon]

/-- The double of the group of order two is a ribbon Hopf algebra with the ribbon element
`½ (1 + b + a - b a)`. -/
theorem isRibbonElement_toric :
    Hopf.IsRibbonElement 𝕜 (∑ j, toricLeft 𝕜 j ⊗ₜ[𝕜] toricRight 𝕜 j) (toricRibbon 𝕜) := by
  rw [toricRibbon_eq_drinfeldElement, sum_toricLeft_tmul_toricRight]
  exact (Hopf.Bicharacter.isUniversalRMatrix_rMatrix (isGroupLikeElem_genA 𝕜)
    (isGroupLikeElem_genB 𝕜) (genA_mul_self 𝕜)
    (genB_mul_self 𝕜)).isRibbonElement_drinfeldElement (fun _ => mul_comm _ _)
    (Hopf.Bicharacter.antipode_drinfeldElement_rMatrix (isGroupLikeElem_genA 𝕜)
      (genA_mul_self 𝕜) (isGroupLikeElem_genB 𝕜) (genB_mul_self 𝕜))

/-- The ribbon element squares to `1`. -/
theorem toricRibbon_mul_self : toricRibbon 𝕜 * toricRibbon 𝕜 = 1 :=
  Hopf.Bicharacter.invOf_two_smul_mul_self (genA_mul_self 𝕜) (genB_mul_self 𝕜)

/-- The ribbon element is its own inverse. -/
theorem inverse_toricRibbon : Ring.inverse (toricRibbon 𝕜) = toricRibbon 𝕜 := by
  conv_lhs => rw [← mul_one (Ring.inverse _), ← toricRibbon_mul_self, ← mul_assoc,
    Ring.inverse_mul_cancel _ (isRibbonElement_toric 𝕜).isUnit_ribbon, one_mul]

/-- The balancing element of the double of the group of order two is `1`. -/
theorem balancingElement_toric :
    Hopf.balancingElement 𝕜 (∑ j, toricLeft 𝕜 j ⊗ₜ[𝕜] toricRight 𝕜 j) (toricRibbon 𝕜) = 1 := by
  rw [Hopf.balancingElement, ← toricRibbon_eq_drinfeldElement,
    Ring.mul_inverse_cancel _ (isRibbonElement_toric 𝕜).isUnit_ribbon]

/-- The double of the group of order two is factorizable. -/
theorem isFactorizable_toric :
    Hopf.IsFactorizable 𝕜 (∑ j, toricLeft 𝕜 j ⊗ₜ[𝕜] toricRight 𝕜 j) := by
  rw [sum_toricLeft_tmul_toricRight]
  exact ⟨Hopf.Bicharacter.isUniversalRMatrix_rMatrix (isGroupLikeElem_genA 𝕜)
    (isGroupLikeElem_genB 𝕜) (genA_mul_self 𝕜) (genB_mul_self 𝕜),
    bijective_contractSnd_comm_rMatrix_mul_rMatrix 𝕜⟩

omit [Invertible (2 : 𝕜)] in
/-- The coefficient of the unit in the unit is `1`. -/
theorem coeffOne_toric_one : Hopf.coeffOne 𝕜 (ℤˣ × ℤˣ) 1 = 1 := by
  rw [MonoidAlgebra.one_def, Hopf.coeffOne_single, if_pos rfl]

/-- The coefficient of the unit in the ribbon element `½ (1 + b + a - b a)` is `½`. -/
theorem coeffOne_toricRibbon : Hopf.coeffOne 𝕜 (ℤˣ × ℤˣ) (toricRibbon 𝕜) = ⅟2 := by
  rw [toricRibbon, ← of_one_one, genA, genB, ← map_mul]
  simp only [map_smul, map_sub, map_add, MonoidAlgebra.of_apply, Hopf.coeffOne_single]
  simp

end Toric

/-! ### The group algebra of `ℤ/3` -/

section CyclicThree

open Hopf.CyclicThree

variable (K : Type*) [Field K] [Invertible (3 : K)] (ζ : K)

/-- The first legs of the R-matrix `⅓ ∑ ζ^(-a b) g^a ⊗ g^b` of the group algebra of `ℤ/3`,
written with nine terms. -/
noncomputable def cyclicLeft : Fin 9 → MonoidAlgebra K (Multiplicative (ZMod 3)) :=
  ![(⅟3 : K) • 1, (⅟3 : K) • 1, (⅟3 : K) • 1,
    (⅟3 : K) • gen K, (⅟3 * ζ ^ 2 : K) • gen K, (⅟3 * ζ : K) • gen K,
    (⅟3 : K) • gen K ^ 2, (⅟3 * ζ : K) • gen K ^ 2, (⅟3 * ζ ^ 2 : K) • gen K ^ 2]

/-- The second legs of the R-matrix `⅓ ∑ ζ^(-a b) g^a ⊗ g^b` of the group algebra of `ℤ/3`,
written with nine terms. -/
noncomputable def cyclicRight : Fin 9 → MonoidAlgebra K (Multiplicative (ZMod 3)) :=
  ![1, gen K, gen K ^ 2, 1, gen K, gen K ^ 2, 1, gen K, gen K ^ 2]

/-- The ribbon element `⅓ ((1 + 2 ζ²) + (2 + ζ) (g + g²))` of the group algebra of `ℤ/3`. -/
noncomputable def cyclicRibbon : MonoidAlgebra K (Multiplicative (ZMod 3)) :=
  (⅟3 : K) • ((1 + 2 * ζ ^ 2) • (1 : MonoidAlgebra K (Multiplicative (ZMod 3))) +
    (2 + ζ) • (gen K + gen K ^ 2))

/-- The nine pairs of legs add up to the R-matrix `⅓ ∑ ζ^(-a b) g^a ⊗ g^b`. -/
theorem sum_cyclicLeft_tmul_cyclicRight :
    ∑ j, cyclicLeft K ζ j ⊗ₜ[K] cyclicRight K j = rMatrix K ζ (gen K) := by
  simp only [cyclicLeft, cyclicRight, rMatrix, tensor, poly, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_pow, smul_add,
    TensorProduct.smul_tmul', smul_smul, add_assoc, Algebra.TensorProduct.one_def]

variable {K ζ}

/-- The ribbon element is the Drinfeld element of the R-matrix. -/
theorem cyclicRibbon_eq_drinfeldElement :
    cyclicRibbon K ζ = Hopf.drinfeldElement K (∑ j, cyclicLeft K ζ j ⊗ₜ[K] cyclicRight K j) := by
  rw [sum_cyclicLeft_tmul_cyclicRight, drinfeldElement_rMatrix ζ (isGroupLikeElem_gen K)
    (gen_pow_three K), cyclicRibbon]

/-- The group algebra of `ℤ/3` with the R-matrix of a primitive cube root of unity `ζ` is a
ribbon Hopf algebra with the ribbon element `⅓ ((1 + 2 ζ²) + (2 + ζ) (g + g²))`. -/
theorem isRibbonElement_cyclic (hζ : ζ ^ 2 + ζ + 1 = 0) :
    Hopf.IsRibbonElement K (∑ j, cyclicLeft K ζ j ⊗ₜ[K] cyclicRight K j) (cyclicRibbon K ζ) := by
  rw [cyclicRibbon_eq_drinfeldElement, sum_cyclicLeft_tmul_cyclicRight]
  exact (isUniversalRMatrix_rMatrix hζ (isGroupLikeElem_gen K)
    (gen_pow_three K)).isRibbonElement_drinfeldElement (fun _ => mul_comm _ _)
    (antipode_drinfeldElement_rMatrix ζ (isGroupLikeElem_gen K) (gen_pow_three K))

/-- The inverse of the ribbon element is `⅓ ((1 + 2 ζ) + (2 + ζ²) (g + g²))`. -/
theorem inverse_cyclicRibbon (hζ : ζ ^ 2 + ζ + 1 = 0) :
    Ring.inverse (cyclicRibbon K ζ) =
      (⅟3 : K) • ((1 + 2 * ζ) • (1 : MonoidAlgebra K (Multiplicative (ZMod 3))) +
        (2 + ζ ^ 2) • (gen K + gen K ^ 2)) := by
  rw [cyclicRibbon_eq_drinfeldElement, sum_cyclicLeft_tmul_cyclicRight,
    inverse_drinfeldElement_rMatrix hζ (isGroupLikeElem_gen K) (gen_pow_three K)]

/-- The balancing element of the group algebra of `ℤ/3` with this ribbon element is `1`. -/
theorem balancingElement_cyclic (hζ : ζ ^ 2 + ζ + 1 = 0) :
    Hopf.balancingElement K (∑ j, cyclicLeft K ζ j ⊗ₜ[K] cyclicRight K j) (cyclicRibbon K ζ) =
      1 := by
  rw [Hopf.balancingElement, ← cyclicRibbon_eq_drinfeldElement,
    Ring.mul_inverse_cancel _ (isRibbonElement_cyclic hζ).isUnit_ribbon]

omit [Invertible (3 : K)] in
/-- The coefficient of the unit in `x + y (g + g²)` is `x`. -/
theorem coeffOne_cyclic (x y : K) :
    Hopf.coeffOne K (Multiplicative (ZMod 3))
      (x • (1 : MonoidAlgebra K (Multiplicative (ZMod 3))) + y • (gen K + gen K ^ 2)) = x := by
  rw [← basis_ofAdd_two, ← basis_ofAdd_one, ← basis_one_eq_one]
  have h1 : Multiplicative.ofAdd (1 : ZMod 3) ≠ 1 := by decide
  have h2 : Multiplicative.ofAdd (2 : ZMod 3) ≠ 1 := by decide
  simp only [map_add, map_smul, MonoidAlgebra.basis_apply, Hopf.coeffOne_single, if_neg h1,
    if_neg h2, if_true, smul_eq_mul, mul_one, mul_zero, add_zero]

/-- The coefficient of the unit in the ribbon element is `⅓ (1 + 2 ζ²)`. -/
theorem coeffOne_cyclicRibbon :
    Hopf.coeffOne K (Multiplicative (ZMod 3)) (cyclicRibbon K ζ) = ⅟3 * (1 + 2 * ζ ^ 2) := by
  rw [cyclicRibbon, map_smul, coeffOne_cyclic, smul_eq_mul]

/-- The coefficient of the unit in the inverse of the ribbon element is `⅓ (1 + 2 ζ)`. -/
theorem coeffOne_inverse_cyclicRibbon (hζ : ζ ^ 2 + ζ + 1 = 0) :
    Hopf.coeffOne K (Multiplicative (ZMod 3)) (Ring.inverse (cyclicRibbon K ζ)) =
      ⅟3 * (1 + 2 * ζ) := by
  rw [inverse_cyclicRibbon hζ, map_smul, coeffOne_cyclic, smul_eq_mul]

/-- The integral does not vanish on the ribbon element and on its inverse: the product of the
two values is `⅓`. -/
theorem coeffOne_cyclicRibbon_mul_ne_zero (hζ : ζ ^ 2 + ζ + 1 = 0) :
    Hopf.coeffOne K (Multiplicative (ZMod 3)) (cyclicRibbon K ζ) *
      Hopf.coeffOne K (Multiplicative (ZMod 3)) (Ring.inverse (cyclicRibbon K ζ)) ≠ 0 := by
  rw [coeffOne_cyclicRibbon, coeffOne_inverse_cyclicRibbon hζ]
  have h3 : (⅟3 : K) ≠ 0 := (isUnit_of_invertible (⅟3 : K)).ne_zero
  have h : (⅟3 : K) * (1 + 2 * ζ ^ 2) * (⅟3 * (1 + 2 * ζ)) = ⅟3 := by
    have e : (3 : K) * ⅟3 = 1 := mul_invOf_self 3
    linear_combination (⅟3 : K) ^ 2 * (4 * ζ - 2) * hζ + (⅟3 : K) * e
  rw [h]
  exact h3

/-- The integral takes different values on the ribbon element and on its inverse, when `2` is
not zero. -/
theorem coeffOne_cyclicRibbon_ne (hζ : ζ ^ 2 + ζ + 1 = 0) (h2 : (2 : K) ≠ 0) :
    Hopf.coeffOne K (Multiplicative (ZMod 3)) (cyclicRibbon K ζ) ≠
      Hopf.coeffOne K (Multiplicative (ZMod 3)) (Ring.inverse (cyclicRibbon K ζ)) := by
  rw [coeffOne_cyclicRibbon, coeffOne_inverse_cyclicRibbon hζ]
  intro h
  have h3 : (⅟3 : K) ≠ 0 := (isUnit_of_invertible (⅟3 : K)).ne_zero
  have h4 : ζ ^ 2 = ζ := by
    have := mul_left_cancel₀ h3 h
    exact mul_left_cancel₀ h2 (by linear_combination this)
  have h5 : (3 : K) * ζ = 0 := by
    have h6 : ζ * (ζ - 1) = 0 := by linear_combination h4
    rcases mul_eq_zero.1 h6 with h7 | h7
    · rw [h7, mul_zero]
    · have h8 : ζ = 1 := by linear_combination h7
      rw [h8] at hζ
      exfalso
      have h9 : (3 : K) = 0 := by linear_combination hζ
      exact (isUnit_of_invertible (3 : K)).ne_zero h9
  have h10 : ζ = 0 := by
    rcases mul_eq_zero.1 h5 with h | h
    · exact absurd h (isUnit_of_invertible (3 : K)).ne_zero
    · exact h
  rw [h10] at hζ
  norm_num at hζ

end CyclicThree

end Hennings
