import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.ClusterSphere
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.ClusterStage
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.RoundStage

/-!
# The beginning and the end of the motion of a third point to the pair

## Main results

* `SeidelSmith.IsCollision.image_zero`: in the beginning the spheres are round.
* `SeidelSmith.IsCollision.image_one`: in the end they are those for three close points.
-/

open Function Matrix Metric FurtherProofs.SeidelSmith Set SymplecticKhovanov
open scoped ComplexOrder

noncomputable section

namespace SeidelSmith

variable {P S : Matrix (Fin 2) (Fin 2) ℂ}

/-- The blocks of the matrices of the cubic chart for round spheres. -/
theorem blockMatrix_of_linear (htr : P.trace = 1) (hdet : P.det = 0) (hS : S.trace = 0)
    (hS' : S.det = -1) {α : ℝ} (hα : ((1 - P) * S).trace = α) (w η : ℝ) :
    (1 - P + P * (η • S) * (1 - P)) * ((w : ℂ) • 1 - η • S) - (w : ℂ) • (1 - P) =
      blockMatrix P S (-(η * α)) ((η * α) ^ 2 - η ^ 2) (η * (w - η * α)) (-η) := by
  have hP := mul_self_of_trace_eq_one htr hdet
  have h1 : (1 - P).det = 0 := by
    have h := det_smul_add_smul_add htr hdet 1 0 0
    simpa using h
  have h2 := mul_mul_of_det_eq_zero h1 S
  have h3 := mul_mul_of_det_eq_zero hdet S
  have h4 : (P * S).trace = -α := by
    rw [← hα, sub_mul, one_mul, Matrix.trace_sub, hS, zero_sub, neg_neg]
  have h5 : S * S = 1 := by rw [mul_self_fin_two, hS, hS', zero_smul, zero_sub, neg_smul, neg_neg,
    one_smul]
  rw [hα, Complex.coe_smul] at h2
  rw [h4, neg_smul, Complex.coe_smul] at h3
  have h6 : (1 - P) * S = α • (1 - P) + (1 - P) * S * P := by
    rw [← h2, ← Matrix.mul_add, sub_add_cancel, Matrix.mul_one]
  have h7 : P * S * (1 - P) * S = α • (P * S * (1 - P)) + (1 - α ^ 2) • P := by
    have h8 : P * S * (1 - P) * S * P = (1 - α ^ 2) • P := by
      have h8 : P * S * (1 - P) * S * P = P * (S * S) * P - P * S * P * (S * P) := by noncomm_ring
      rw [h8, h5, Matrix.mul_one, hP, h3, Matrix.neg_mul, Matrix.smul_mul, ← Matrix.mul_assoc, h3]
      module
    have h9 : P * S * (1 - P) * S * (1 - P) = α • (P * S * (1 - P)) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - P), h2, Matrix.mul_smul]
    rw [← h8, ← h9, ← Matrix.mul_add, sub_add_cancel, Matrix.mul_one]
  rw [blockMatrix, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Complex.coe_smul]
  generalize (1 - P) * S * P = Y at h6 ⊢
  rw [h6, h7]
  module

variable {ε δ η : ℝ}

section Blocks

variable (hε : ε = 1 ∨ ε = -1) (hη : 0 < η)
include hε hη

/-- The blocks in the beginning. -/
theorem collision_zero (hδ : δ ∈ Icc (1 / 2 : ℝ) 1) (hη' : η ≤ 1 / 4) {α : ℝ} (hα : |α| ≤ 1) :
    ε * collisionEntry ε η (0, α) = -(η * α) ∧
      collisionCorner ε δ η (0, α) = (η * α) ^ 2 - η ^ 2 ∧
      collisionBlock ε δ η (0, α) = η * (-(ε * δ) - η * α) ∧
      ε * (collisionWeight δ (0, collisionEntry ε η (0, α)) * collisionBlock ε δ η (0, α)) =
        -η := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have h1 : collisionEntry ε η (0, α) = -(ε * (η * α)) := by
    simp only [collisionEntry]
    ring
  have h2 := abs_le.1 (abs_collisionEntry_le hε hη (x := (0, α)) h0 hα)
  have h3 := (collisionWeight_eq hε hδ.1 hη hη' (x := (0, α)) h0 hα hδ.2).1
  have h4 := le_collisionGap hε hδ.1 hη hη' (x := (0, α)) h0 hα
  have h5 : 0 < δ - collisionEntry ε η (0, α) := by linarith [hδ.1]
  have h6 : collisionWeight δ (0, collisionEntry ε η (0, α)) =
      (δ - collisionEntry ε η (0, α))⁻¹ := by
    simp only [collisionWeight, Real.smoothTransition.zero, h3]
    ring
  have h7 : collisionGap ε δ η (0, α) = δ - collisionEntry ε η (0, α) := by
    simp only [collisionGap]
    ring
  have h8 : collisionBlock ε δ η (0, α) = -(ε * (η * (δ - collisionEntry ε η (0, α)))) := by
    rw [collisionBlock, truncation_of_le hη h4, h7, h6, div_inv_eq_mul, Real.sqrt_mul_self h5.le]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]
    linear_combination -(η * α) * hε2
  · simp only [collisionCorner, h1]
    linear_combination (η * α) ^ 2 * hε2
  · rw [h8, h1]
    linear_combination -(η * (η * α)) * hε2
  · rw [h8, h6]
    field_simp
    linear_combination -hε2

/-- The blocks in the end. -/
theorem collision_one (hδ : 1 / 2 ≤ δ) (hη' : η ≤ 1 / 4) {α : ℝ} (hα : |α| ≤ 1) :
    ε * collisionEntry ε η (1, α) = -(η / 2 * (ε + α)) ∧
      collisionCorner ε δ η (1, α) = (-(η / 2 * (ε + α))) ^ 2 - η ^ 2 ∧
      collisionBlock ε δ η (1, α) = -(ε * (η / 2 * √(η - ε * -(η / 2 * (ε + α))))) ∧
      ε * (collisionWeight δ (1, collisionEntry ε η (1, α)) * collisionBlock ε δ η (1, α)) =
        -(η / 2 * √(η - ε * -(η / 2 * (ε + α)))) := by
  have h0 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have h1 : collisionEntry ε η (1, α) = ε * -(η / 2 * (ε + α)) := by
    simp only [collisionEntry]
    linear_combination η / 2 * hε2
  have h4 := le_collisionGap hε hδ hη hη' (x := (1, α)) h0 hα
  have h6 : ∀ a, collisionWeight δ (1, a) = 1 := fun a => by
    simp only [collisionWeight, Real.smoothTransition.one]
    ring
  have h7 : collisionGap ε δ η (1, α) = η - collisionEntry ε η (1, α) := by
    simp only [collisionGap]
    ring
  have h8 : collisionBlock ε δ η (1, α) =
      -(ε * (η / 2 * √(η - ε * -(η / 2 * (ε + α))))) := by
    rw [collisionBlock, truncation_of_le hη h4, h7, h6, div_one, h1]
    ring
  refine ⟨?_, ?_, h8, ?_⟩
  · rw [h1]
    linear_combination -(η / 2 * (ε + α)) * hε2
  · simp only [collisionCorner, h1]
    linear_combination (η / 2 * (ε + α)) ^ 2 * hε2
  · rw [h8, h6]
    linear_combination -(η / 2 * √(η - ε * -(η / 2 * (ε + α)))) * hε2

end Blocks

variable {n : ℕ} (hn : 1 ≤ n) (hη : 0 < η) (hη' : η ≤ 1 / 4) {c : ℝ → Fin (2 * n) → ℂ}
  {k₀ : Fin (2 * n)} {κ : ℝ → ℂ} (h : IsCollision ε δ c k₀ κ)
include hn hη hη' h

/-- **In the beginning the spheres are round.** -/
theorem IsCollision.collisionPoint_zero {z : Slice n × EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ fibre n (c 0) ×ˢ sphere 0 1) : collisionPoint ε δ η c k₀ κ 0 z =
      linearChart (place (c 0)) (c 0 k₀) (rootWeight (c 0) k₀) 1 (z.1, η •
        splitPauli (rootProjection (place (c 0)) (c 0 k₀) (rootWeight (c 0) k₀) z.1) z.2) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨h1, h2⟩ := h.movingProjection_spec hn h0 hz.1
  have hP := h.movingProjection_eq h0 z.1
  obtain ⟨h3, h4, -⟩ :=
    splitPauli_spec (movingProjection c k₀ κ (0, z.1)) (mem_sphere_zero_iff_norm.1 hz.2)
  obtain ⟨h5, h6⟩ := splitEntry_spec h1 h2 (mem_sphere_zero_iff_norm.1 hz.2)
  obtain ⟨h7, h8, h9, h10⟩ := collision_zero h.sign hη h.mem_Icc hη' h6
  have hk : c 0 k₀ = ((-(ε * δ) : ℝ) : ℂ) := by rw [h.apply_eq, sub_zero, mul_one]
  rw [← hP, linearChart_eq_cubicChart hn (h.injective 0 h0) hz.1
    (by rw [Matrix.trace_smul, h3, smul_zero]) hP, hk, blockMatrix_of_linear h1 h2 h3 h4 h5, ← hk,
    collisionPoint, signedChart, h.weight_eq 0 h0, ← hP, collisionSphere, entrySphere]
  dsimp only
  rw [mul_blockMatrix (mul_self_of_trace_eq_one h1 h2), h7, h8, h10, h9]

theorem IsCollision.image_zero {A : Set (Slice n)} (hA : A ⊆ fibre n (c 0)) :
    collisionPoint ε δ η c k₀ κ 0 '' A ×ˢ sphere 0 1 = splitSphere (c 0) k₀ η A :=
  image_congr fun _ hz => h.collisionPoint_zero hn hη hη' ⟨hA hz.1, hz.2⟩

omit hn hη hη' in
/-- In the end the moving point is zero. -/
theorem IsCollision.movingProjection_end (Q : Slice n) : movingProjection c k₀ κ (1, Q) =
    rootProjection (place (c 1)) 0 (rootWeight (c 1) k₀) Q := by
  have hk : c 1 k₀ = 0 := by simp [h.apply_eq]
  rw [h.movingProjection_eq (right_mem_Icc.2 zero_le_one), hk]

/-- **In the end they are the spheres for three close points.** -/
theorem IsCollision.collisionPoint_end {z : Slice n × EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ fibre n (c 1) ×ˢ sphere 0 1) : collisionPoint ε δ η c k₀ κ 1 z =
      cubicChart (place (c 1)) 0 (rootWeight (c 1) k₀) (z.1, clusterMatrix ε η
        (rootProjection (place (c 1)) 0 (rootWeight (c 1) k₀) z.1) z.2) := by
  have h0 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨h1, h2⟩ := h.movingProjection_spec hn h0 hz.1
  have hk : c 1 k₀ = 0 := by simp [h.apply_eq]
  obtain ⟨-, h6⟩ := splitEntry_spec h1 h2 (mem_sphere_zero_iff_norm.1 hz.2)
  obtain ⟨h7, h8, h9, h10⟩ := collision_one h.sign hη h.mem_Icc.1 hη' h6
  have h11 : rootProjection (place (c 1)) (c 1 k₀) (κ 1) z.1 = movingProjection c k₀ κ (1, z.1) :=
    rfl
  rw [collisionPoint, signedChart, h11, collisionSphere, entrySphere]
  dsimp only
  rw [mul_blockMatrix (mul_self_of_trace_eq_one h1 h2), h7, h8, h10, h9, h.movingProjection_end,
    h.weight_eq 1 h0, hk]
  rfl

variable {i : Fin n} (hi : k₀.val = i.val) (hc : c 1 = withPoint i 0)
include hi hc

omit hn hη hη' in
theorem IsCollision.movingProjection_one (Q : Slice n) :
    movingProjection c k₀ κ (1, Q) = coreProjection i Q := by
  rw [h.movingProjection_end, rootProjection, zero_add, hc,
    show k₀ = ⟨i.val, by omega⟩ from Fin.ext hi, coreProjection]

theorem IsCollision.collisionPoint_one {z : Slice n × EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ fibre n (c 1) ×ˢ sphere 0 1) : collisionPoint ε δ η c k₀ κ 1 z =
      coreChart i (z.1, clusterMatrix ε η (coreProjection i z.1) z.2) := by
  rw [h.collisionPoint_end hn hη hη' hz, ← h.movingProjection_end, h.movingProjection_one hi hc, hc,
    show k₀ = ⟨i.val, by omega⟩ from Fin.ext hi, coreChart]

theorem IsCollision.image_one {A : Set (Slice n)} (hA : A ⊆ fibre n (c 1)) :
    collisionPoint ε δ η c k₀ κ 1 '' A ×ˢ sphere 0 1 = clusterSphere i ε η A := by
  rw [clusterSphere_eq_image (hc ▸ h.injective 1 (right_mem_Icc.2 zero_le_one)) h.sign hη (hc ▸ hA)]
  exact image_congr fun _ hz => h.collisionPoint_one hn hη hη' hi hc ⟨hA hz.1, hz.2⟩

end SeidelSmith
