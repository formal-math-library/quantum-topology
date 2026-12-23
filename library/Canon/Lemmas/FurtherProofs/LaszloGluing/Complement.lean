/-
The column that completes independent columns to a matrix of determinant one.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.Average
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The complementary column

If the columns of a matrix other than the column `i₀` are independent, there is a vector orthogonal to
them that completes them to a matrix of determinant one.  It depends smoothly on the matrix.

## Main definitions

* `LaszloRoute.gram`, `LaszloRoute.complete`
-/

noncomputable section

open Set Filter Topology FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge ComplexConjugate Matrix
open scoped ContDiff Matrix.Norms.L2Operator

namespace LaszloRoute

variable {N : ℕ} {i₀ : Fin N} {X U : Matrix (Fin N) (Fin N) ℂ} {c : ℂ}

/-- The square of the length of the row `i₀` of the adjugate: the Gram determinant of the columns
other than `i₀`. -/
def gram (i₀ : Fin N) (X : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  (X.adjugate * X.adjugateᴴ) i₀ i₀

/-- The column `i₀` is replaced by a vector orthogonal to the others. -/
def complete (i₀ : Fin N) (X : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  X * (1 - single i₀ i₀ 1) + (gram i₀ X)⁻¹ • (X.adjugateᴴ * single i₀ i₀ 1)

/-- The new matrix has another column. -/
theorem complete_eq_updateCol (i₀ : Fin N) (X : Matrix (Fin N) (Fin N) ℂ) :
    complete i₀ X = X.updateCol i₀ fun a => (gram i₀ X)⁻¹ * conj (X.adjugate i₀ a) := by
  ext a k
  rw [updateCol_apply]
  split_ifs with h
  · subst h
    simp [complete, mul_sub]
  · simp [complete, mul_sub, mul_single_apply_of_ne _ _ _ _ _ h]

/-- The determinant is one. -/
theorem det_complete (h : gram i₀ X ≠ 0) : (complete i₀ X).det = 1 := by
  rw [complete_eq_updateCol, ← cramer_apply, cramer_eq_adjugate_mulVec, mulVec, dotProduct]
  simp only [mul_left_comm _ (gram i₀ X)⁻¹, ← Finset.mul_sum]
  exact inv_mul_cancel₀ h

/-- The other columns remain. -/
theorem complete_mul_one_sub (i₀ : Fin N) (X : Matrix (Fin N) (Fin N) ℂ) :
    complete i₀ X * (1 - single i₀ i₀ 1) = X * (1 - single i₀ i₀ 1) := by
  have h1 : single i₀ i₀ (1 : ℂ) * (1 - single i₀ i₀ 1) = 0 := by simp [mul_sub]
  rw [complete, add_mul, mul_assoc, smul_mul_assoc, mul_assoc, h1, mul_zero, smul_zero, add_zero,
    mul_sub, mul_one, sub_mul, one_mul, single_mul_single_same, mul_one, sub_self, sub_zero]

/-- The new column. -/
theorem complete_mul_single (i₀ : Fin N) (X : Matrix (Fin N) (Fin N) ℂ) :
    complete i₀ X * single i₀ i₀ 1 = (gram i₀ X)⁻¹ • (X.adjugateᴴ * single i₀ i₀ 1) := by
  rw [complete, add_mul, mul_assoc, smul_mul_assoc, mul_assoc]
  simp [sub_mul]

/-- The row `i₀` of the adjugate does not depend on the column `i₀`. -/
theorem single_mul_adjugate_complete (i₀ : Fin N) (X : Matrix (Fin N) (Fin N) ℂ) :
    single i₀ i₀ 1 * (complete i₀ X).adjugate = single i₀ i₀ 1 * X.adjugate := by
  have h1 : ∀ v, ((complete i₀ X).adjugate *ᵥ v) i₀ = (X.adjugate *ᵥ v) i₀ := fun v => by
    rw [← cramer_eq_adjugate_mulVec, ← cramer_eq_adjugate_mulVec, cramer_apply, cramer_apply,
      complete_eq_updateCol, updateCol_idem]
  ext a k
  have h2 := h1 (Pi.single k 1)
  rw [mulVec_single_one, mulVec_single_one] at h2
  rcases eq_or_ne a i₀ with rfl | h
  · simpa using h2
  · simp [h]

/-- The adjugate of a special unitary matrix. -/
theorem adjugate_of_mem (hU : U ∈ specialUnitaryGroup (Fin N) ℂ) : U.adjugate = Uᴴ := by
  have h1 := mem_specialUnitaryGroup_iff.1 hU
  have h2 := adjugate_mul U
  rw [h1.2, one_smul] at h2
  calc U.adjugate = U.adjugate * (U * star U) := by rw [mem_unitaryGroup_iff.1 h1.1, mul_one]
    _ = Uᴴ := by rw [← mul_assoc, h2, one_mul, star_eq_conjTranspose]

/-- The complementary column of a multiple of the matrix in other coordinates. -/
theorem complete_smul_mul (i₀ : Fin N) (X : Matrix (Fin N) (Fin N) ℂ)
    (hU : U ∈ specialUnitaryGroup (Fin N) ℂ) (hc : c ≠ 0) :
    (gram i₀ (c • (U * X)) ≠ 0 ↔ gram i₀ X ≠ 0) ∧ complete i₀ (c • (U * X)) =
      U * complete i₀ X * (c • (1 - single i₀ i₀ 1) + (c ^ (N - 1))⁻¹ • single i₀ i₀ 1) := by
  have h1 : (c • (U * X)).adjugate = c ^ (N - 1) • (X.adjugate * Uᴴ) := by
    rw [adjugate_smul, adjugate_mul_distrib, adjugate_of_mem hU, Fintype.card_fin]
  have h2 : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 hU).1
  have h3 : gram i₀ (c • (U * X)) = c ^ (N - 1) * conj (c ^ (N - 1)) * gram i₀ X := by
    rw [gram, h1, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, smul_mul_smul,
      mul_assoc, ← mul_assoc Uᴴ, h2, one_mul]
    rfl
  have h4 : c ^ (N - 1) ≠ 0 := pow_ne_zero _ hc
  have h5 : conj (c ^ (N - 1)) ≠ 0 := (map_ne_zero _).2 h4
  refine ⟨by rw [h3, mul_ne_zero_iff, and_iff_right (mul_ne_zero h4 h5)], ?_⟩
  rw [mul_assoc, mul_add, mul_smul_comm, mul_smul_comm, complete_mul_one_sub, complete_mul_single,
    complete, h3, h1, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, mul_add,
    mul_smul_comm, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_smul, smul_smul,
    mul_assoc, mul_assoc U]
  congr 2
  rw [mul_inv, mul_inv]
  change _ * conj (c ^ (N - 1)) = _
  field_simp

/-- An entry of a matrix, as a continuous linear map. -/
def entryCLM (i k : Fin N) : Matrix (Fin N) (Fin N) ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap (entryLinearMap ℂ ℂ i k)

/-- The adjugate is a polynomial in the entries. -/
theorem contDiff_adjugate : ContDiff ℂ ∞ fun X : Matrix (Fin N) (Fin N) ℂ => X.adjugate := by
  have h : ∀ i k, ContDiff ℂ ∞ fun X : Matrix (Fin N) (Fin N) ℂ => X.adjugate i k := fun i k => by
    simp only [adjugate_apply, det_apply]
    refine ContDiff.sum fun σ _ => ContDiff.const_smul _ (contDiff_prod fun l _ => ?_)
    simp only [updateRow_apply]
    split_ifs
    · exact contDiff_const
    · exact (entryCLM (σ l) l).contDiff
  have e : (fun X : Matrix (Fin N) (Fin N) ℂ => X.adjugate) =
      fun X => ∑ i, ∑ k, X.adjugate i k • single i k 1 := funext fun X => by
    conv_lhs => rw [matrix_eq_sum_single X.adjugate]
    simp
  rw [e]
  exact ContDiff.sum fun i _ => ContDiff.sum fun k _ => (h i k).smul contDiff_const

/-- The Gram determinant is smooth. -/
theorem contDiff_gram (i₀ : Fin N) : ContDiff ℝ ∞ (gram i₀) := by
  have h1 : ContDiff ℝ ∞ fun X : Matrix (Fin N) (Fin N) ℂ => X.adjugate :=
    contDiff_adjugate.restrict_scalars ℝ
  exact ((entryCLM i₀ i₀).contDiff.restrict_scalars ℝ).comp
    (h1.mul ((starL' ℝ : Matrix (Fin N) (Fin N) ℂ ≃L[ℝ] _).contDiff.comp h1))

/-- The complementary column is smooth. -/
theorem contDiffOn_complete (i₀ : Fin N) : ContDiffOn ℝ ∞ (complete i₀) {X | gram i₀ X ≠ 0} := by
  have h1 : ContDiff ℝ ∞ fun X : Matrix (Fin N) (Fin N) ℂ => X.adjugate :=
    contDiff_adjugate.restrict_scalars ℝ
  exact (contDiff_id.mul contDiff_const).contDiffOn.add
    (((contDiff_gram i₀).contDiffOn.inv fun X hX => hX).smul
      (((starL' ℝ : Matrix (Fin N) (Fin N) ℂ ≃L[ℝ] _).contDiff.comp h1).mul
        contDiff_const).contDiffOn)

/-- The condition is open. -/
theorem isOpen_gram_ne_zero (i₀ : Fin N) : IsOpen {X | gram i₀ X ≠ 0} :=
  isOpen_ne_fun (contDiff_gram i₀).continuous continuous_const

variable {F F' : ℂ → Matrix (Fin N) (Fin N) ℂ} {z : ℂ}

/-- The failure of the complementary column to be holomorphic, as a combination of the others. -/
def columnBar (i₀ : Fin N) (F : ℂ → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (complete i₀ (F z)).adjugate * dzbar (fun w => complete i₀ (F w) * single i₀ i₀ 1) z

/-- The complementary column of a differentiable function is differentiable. -/
theorem differentiableAt_complete (hF : DifferentiableAt ℝ F z) (h : gram i₀ (F z) ≠ 0) :
    DifferentiableAt ℝ (fun w => complete i₀ (F w)) z :=
  (((contDiffOn_complete i₀).contDiffAt ((isOpen_gram_ne_zero i₀).mem_nhds h)).differentiableAt
    (by simp)).comp z hF

/-- The combination of the columns. -/
theorem complete_mul_columnBar (h : gram i₀ (F z) ≠ 0) : complete i₀ (F z) * columnBar i₀ F z =
    dzbar (fun w => complete i₀ (F w) * single i₀ i₀ 1) z := by
  rw [columnBar, ← mul_assoc, mul_adjugate, det_complete h, one_smul, one_mul]

/-- `∂̄` of the product with a constant matrix. -/
theorem dzbar_mul_const (hF : DifferentiableAt ℝ F z) (B : Matrix (Fin N) (Fin N) ℂ) :
    dzbar (fun w => F w * B) z = dzbar F z * B :=
  (dz_clm ((ContinuousLinearMap.mul ℂ (Matrix (Fin N) (Fin N) ℂ)).flip B) hF).2

/-- It has one column. -/
theorem columnBar_mul_single (hF : DifferentiableAt ℝ F z) (h : gram i₀ (F z) ≠ 0) :
    columnBar i₀ F z * single i₀ i₀ 1 = columnBar i₀ F z := by
  rw [columnBar, dzbar_mul_const (differentiableAt_complete hF h), mul_assoc, mul_assoc,
    single_mul_single_same, mul_one]

/-- Only the other columns occur. -/
theorem single_mul_columnBar (hF : DifferentiableAt ℂ F z) (h : gram i₀ (F z) ≠ 0) :
    single i₀ i₀ 1 * columnBar i₀ F z = 0 := by
  have h1 := (differentiableAt_complete (hF.restrictScalars ℝ) h).mul_const (single i₀ i₀ (1 : ℂ))
  have h2 : DifferentiableAt ℂ (fun w => single i₀ i₀ 1 * (F w).adjugate) z :=
    ((contDiff_adjugate.differentiable (by simp) (F z)).comp z hF).const_mul _
  have h3 := dzbar_mul h2 h1
  rw [columnBar, ← mul_assoc, single_mul_adjugate_complete, ← h3]
  have h4 : (fun w => single i₀ i₀ 1 * (F w).adjugate * (complete i₀ (F w) * single i₀ i₀ 1))
      =ᶠ[𝓝 z] fun _ => single i₀ i₀ (1 : ℂ) := by
    filter_upwards [hF.continuousAt.eventually ((isOpen_gram_ne_zero i₀).mem_nhds h)] with w hw
    rw [← single_mul_adjugate_complete, mul_assoc, ← mul_assoc (adjugate _), adjugate_mul,
      det_complete hw, one_smul, one_mul, single_mul_single_same, mul_one]
  rw [(dz_congr h4).2]
  simp [dzbar]

/-- **The transformation** under a change of coordinates, a multiple and a change of the point. -/
theorem columnBar_smul_mul (hU : U ∈ specialUnitaryGroup (Fin N) ℂ) {c m : ℂ → ℂ}
    (hF' : F' =ᶠ[𝓝 z] fun w => c w • (U * F (m w))) (hc : DifferentiableAt ℂ c z) (hc0 : c z ≠ 0)
    (hm : DifferentiableAt ℂ m z) (hF : DifferentiableAt ℂ F (m z)) (h : gram i₀ (F (m z)) ≠ 0) :
    columnBar i₀ F' z = (c z ^ N)⁻¹ • conj (deriv m z) • columnBar i₀ F (m z) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := Nat.exists_eq_succ_of_ne_zero i₀.pos.ne'
  have h1 := (differentiableAt_complete (hF.restrictScalars ℝ) h).mul_const (single i₀ i₀ (1 : ℂ))
  have h2 : (fun w => complete i₀ (F' w) * single i₀ i₀ 1) =ᶠ[𝓝 z] fun w =>
      ((c w ^ n)⁻¹ • U) * (complete i₀ (F (m w)) * single i₀ i₀ 1) := by
    filter_upwards [hF', hc.continuousAt.eventually_ne hc0] with w hw hcw
    rw [hw, (complete_smul_mul i₀ _ hU hcw).2, mul_assoc, add_mul, smul_mul_assoc, sub_mul, one_mul,
      smul_mul_assoc, single_mul_single_same, mul_one, sub_self, smul_zero, zero_add, mul_smul_comm,
      smul_mul_assoc, mul_assoc, Nat.add_sub_cancel]
  have h3 := dzbar_mul (((hc.pow n).inv (pow_ne_zero n hc0)).smul_const U)
    (h1.comp z (hm.restrictScalars ℝ))
  have h4 := (dz_comp h1 hm).2
  have h0 : F' z = c z • (U * F (m z)) := hF'.self_of_nhds
  have h5 : complete i₀ (F' z) * ((c z ^ (n + 1))⁻¹ • conj (deriv m z) • columnBar i₀ F (m z)) =
      dzbar (fun w => complete i₀ (F' w) * single i₀ i₀ 1) z := by
    rw [(dz_congr h2).2]
    refine Eq.trans ?_ h3.symm
    have h6 := single_mul_columnBar hF h
    rw [h4, ← complete_mul_columnBar h, h0, (complete_smul_mul i₀ (F (m z)) hU hc0).2]
    simp only [Pi.inv_apply, Pi.pow_apply, mul_assoc, add_mul, sub_mul, smul_mul_assoc, mul_smul_comm,
      smul_smul, one_mul, h6, sub_zero, smul_zero, add_zero, Nat.add_sub_cancel]
    congr 1
    rw [pow_succ]
    field_simp
  have h6 : gram i₀ (F' z) ≠ 0 := by
    rw [h0]
    exact (complete_smul_mul i₀ _ hU hc0).1.2 h
  rw [columnBar, ← h5, ← mul_assoc, adjugate_mul, det_complete h6, one_smul, one_mul]

end LaszloRoute

end
