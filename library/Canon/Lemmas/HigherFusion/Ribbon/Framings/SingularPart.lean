import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Topology.Order.Compact

/-!
# The singular part of a matrix

The least value of a quadratic form on the unit sphere is subtracted from its matrix.  The result is
singular, it depends continuously on the matrix, and singular matrices that are positive
semidefinite do not change.

## Main definitions

* `HigherFusion.singularPart S`: the singular part of the symmetric part of `S`.
-/

open Matrix Set

noncomputable section

namespace HigherFusion

variable {n : Type*} [Fintype n]

/-- The unit vectors. -/
def unitVectors (n : Type*) [Fintype n] : Set (n → ℝ) := {v | v ⬝ᵥ v = 1}

theorem isCompact_unitVectors : IsCompact (unitVectors n) := by
  refine (isCompact_univ_pi fun _ : n => isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_eq (by fun_prop) continuous_const) fun v hv i _ => ?_
  have h1 : v i * v i ≤ 1 := hv ▸ Finset.single_le_sum (f := fun i => v i * v i)
    (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)
  exact ⟨by nlinarith, by nlinarith⟩

/-- The least value of the quadratic form of a matrix on the unit vectors. -/
def leastValue (S : Matrix n n ℝ) : ℝ := sInf ((fun v => v ⬝ᵥ (S *ᵥ v)) '' unitVectors n)

theorem continuous_leastValue : Continuous (leastValue (n := n)) :=
  isCompact_unitVectors.continuous_sInf (f := fun S v => v ⬝ᵥ (S *ᵥ v)) (by
    have h : Continuous fun p : Matrix n n ℝ × (n → ℝ) => p.2 ⬝ᵥ (p.1 *ᵥ p.2) :=
      continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd)
    exact h)

variable [DecidableEq n]

/-- The singular part of a matrix: the least value of its quadratic form on the unit vectors is
subtracted from its symmetric part. -/
def singularPart (S : Matrix n n ℝ) : Matrix n n ℝ :=
  (2⁻¹ : ℝ) • (S + Sᵀ) - leastValue S • (1 : Matrix n n ℝ)

theorem continuous_singularPart : Continuous (singularPart (n := n)) :=
  ((continuous_id.add continuous_id.matrix_transpose).const_smul (2⁻¹ : ℝ)).sub
    (continuous_leastValue.smul (continuous_const (y := (1 : Matrix n n ℝ))))

theorem dotProduct_singularPart (S : Matrix n n ℝ) (v : n → ℝ) :
    v ⬝ᵥ (singularPart S *ᵥ v) = v ⬝ᵥ (S *ᵥ v) - leastValue S * (v ⬝ᵥ v) := by
  have h : v ⬝ᵥ (Sᵀ *ᵥ v) = v ⬝ᵥ (S *ᵥ v) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  rw [singularPart, sub_mulVec, smul_mulVec, smul_mulVec, add_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, dotProduct_add, h]
  simp only [smul_eq_mul]
  ring

omit [DecidableEq n] in
/-- The least value for vectors of any length. -/
theorem leastValue_mul_le (S : Matrix n n ℝ) (v : n → ℝ) :
    leastValue S * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S *ᵥ v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have h0 : 0 < v ⬝ᵥ v := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))
    fun h => hv (dotProduct_self_eq_zero.1 h.symm)
  have h1 : (√(v ⬝ᵥ v))⁻¹ * (√(v ⬝ᵥ v))⁻¹ = (v ⬝ᵥ v)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt h0.le]
  have h2 : leastValue S ≤ _ := csInf_le (isCompact_unitVectors.image (by fun_prop)).bddBelow
    ⟨(√(v ⬝ᵥ v))⁻¹ • v, by
      simp [unitVectors, ← mul_assoc, h1, h0.ne'], rfl⟩
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, ← mul_assoc, h1] at h2
  rwa [inv_mul_eq_div, le_div_iff₀ h0] at h2

/-- The singular part is positive semidefinite. -/
theorem posSemidef_singularPart (S : Matrix n n ℝ) : (singularPart S).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · simp [singularPart, IsHermitian, add_comm]
  · rw [star_trivial, dotProduct_singularPart]
    exact sub_nonneg.2 (leastValue_mul_le S v)

/-- **The singular part is singular.** -/
theorem det_singularPart [Nonempty n] (S : Matrix n n ℝ) : (singularPart S).det = 0 := by
  have hne : (unitVectors n).Nonempty :=
    ⟨Pi.single (Classical.arbitrary n) 1, by simp [unitVectors]⟩
  obtain ⟨v, hv, h⟩ := (isCompact_unitVectors (n := n)).exists_sInf_image_eq hne
    (f := fun v => v ⬝ᵥ (S *ᵥ v)) (by fun_prop)
  refine exists_mulVec_eq_zero_iff.1 ⟨v, fun h0 => by simp [unitVectors, h0] at hv, ?_⟩
  refine ((posSemidef_singularPart S).dotProduct_mulVec_zero_iff v).1 ?_
  rw [star_trivial, dotProduct_singularPart, hv, mul_one, leastValue, h, sub_self]

/-- Singular matrices that are positive semidefinite do not change. -/
theorem singularPart_of_det_eq_zero {S : Matrix n n ℝ} (hS : S.PosSemidef) (h0 : S.det = 0) :
    singularPart S = S := by
  have hl : leastValue S = 0 := by
    obtain ⟨v, hv, h⟩ := exists_mulVec_eq_zero_iff.2 h0
    obtain ⟨i, -⟩ := Function.ne_iff.1 hv
    refine le_antisymm ?_ (le_csInf ⟨_, Pi.single i 1, by simp [unitVectors], rfl⟩ ?_)
    · refine nonpos_of_mul_nonpos_left (b := v ⬝ᵥ v) ?_ ?_
      · simpa [h] using leastValue_mul_le S v
      · exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))
          fun h => hv (dotProduct_self_eq_zero.1 h.symm)
    · rintro _ ⟨w, -, rfl⟩
      simpa using hS.dotProduct_mulVec_nonneg w
  have hT : Sᵀ = S := by simpa [IsHermitian] using hS.1
  rw [singularPart, hl, hT, zero_smul, sub_zero, ← two_smul ℝ S, smul_smul]
  simp

end HigherFusion
