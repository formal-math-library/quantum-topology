import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.BlockSphere
import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.ChartFibres
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Spheres

/-!
# Bundles of spheres for three close points

The spheres over the two segments between the three points are given by the self-adjoint matrices of
trace zero and square one.

## Main definitions

* `SeidelSmith.clusterMatrix ε η P`: the matrices of these spheres.

## Main results

* `SeidelSmith.clusterSphere_eq_image`
-/

open Matrix Metric FurtherProofs.SeidelSmith Set SymplecticKhovanov
open scoped ComplexOrder

noncomputable section

namespace SeidelSmith

section Adjoint

variable {P N : Matrix (Fin 2) (Fin 2) ℂ}

/-- The adjoint matrix in terms of the metric. -/
theorem blockAdjoint_eq (P b : Matrix (Fin 2) (Fin 2) ℂ) :
    blockAdjoint P b = (splitMetric 1 P)⁻¹ * bᴴ * splitMetric 1 P := by
  rw [blockAdjoint, splitMetric, one_smul, add_comm]

/-- The metric is invertible. -/
theorem splitMetric_mul_inv (P : Matrix (Fin 2) (Fin 2) ℂ) :
    splitMetric 1 P * (splitMetric 1 P)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).1 (posDef_splitMetric one_pos P).isUnit)

/-- The adjoint of a product. -/
theorem blockAdjoint_mul (P b c : Matrix (Fin 2) (Fin 2) ℂ) :
    blockAdjoint P (b * c) = blockAdjoint P c * blockAdjoint P b := by
  have h := splitMetric_mul_inv P
  simp only [blockAdjoint_eq, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (splitMetric 1 P), h, Matrix.one_mul]

/-- A self-adjoint matrix is its own adjoint. -/
theorem blockAdjoint_of_isHermitian (h : (splitMetric 1 P * N).IsHermitian) :
    blockAdjoint P N = N :=
  (blockAdjoint_eq P N).trans (eq_adjoint (posDef_splitMetric one_pos P) h).symm

/-- The adjoint of a real multiple. -/
theorem blockAdjoint_smul (P b : Matrix (Fin 2) (Fin 2) ℂ) (r : ℝ) :
    blockAdjoint P (r • b) = r • blockAdjoint P b := by
  simp [blockAdjoint, Matrix.conjTranspose_smul]

/-- The sum of a matrix and its adjoint is self-adjoint. -/
theorem isHermitian_add_blockAdjoint (P b : Matrix (Fin 2) (Fin 2) ℂ) :
    (splitMetric 1 P * (b + blockAdjoint P b)).IsHermitian := by
  have h := splitMetric_mul_inv P
  rw [blockAdjoint_eq, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.one_mul,
    Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (posDef_splitMetric one_pos P).isHermitian.eq, add_comm]

/-- The projections are self-adjoint. -/
theorem blockAdjoint_projection (hP : P * P = P) :
    blockAdjoint P P = P ∧ blockAdjoint P (1 - P) = 1 - P := by
  have h1 := isHermitian_splitMetric_mul_one_sub hP
  refine ⟨blockAdjoint_of_isHermitian ?_, blockAdjoint_of_isHermitian h1⟩
  have h2 := (posDef_splitMetric one_pos P).isHermitian.sub h1
  rwa [← Matrix.mul_one (splitMetric 1 P), Matrix.mul_assoc, Matrix.one_mul, ← Matrix.mul_sub,
    sub_sub_cancel] at h2

/-- The mixed blocks of a self-adjoint matrix are adjoint to each other. -/
theorem blockAdjoint_mixed (hP : P * P = P) (hN : (splitMetric 1 P * N).IsHermitian) :
    blockAdjoint P (P * N * (1 - P)) = (1 - P) * N * P := by
  rw [blockAdjoint_mul, blockAdjoint_mul, (blockAdjoint_projection hP).1,
    (blockAdjoint_projection hP).2, blockAdjoint_of_isHermitian hN, Matrix.mul_assoc]

end Adjoint

/-- The matrices of the spheres for the points `-η`, `0`, `η`. -/
def clusterMatrix (ε η : ℝ) (P : Matrix (Fin 2) (Fin 2) ℂ) (v : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let a := -(η / 2 * (ε + splitEntry P v))
  let ρ := η / 2 * √(η - ε * a)
  blockMatrix P (splitPauli P v) a (a ^ 2 - η ^ 2) (-(ε * ρ)) (-ρ)

section RankOne

variable {P : Matrix (Fin 2) (Fin 2) ℂ} (htr : P.trace = 1) (hdet : P.det = 0)
include htr hdet

/-- The product of the mixed blocks of a matrix of trace zero. -/
theorem mixed_mul_mixed {N : Matrix (Fin 2) (Fin 2) ℂ} (hN : N.trace = 0) :
    (1 - P) * N * P * (P * N * (1 - P)) = (-N.det - ((1 - P) * N).trace ^ 2) • (1 - P) := by
  have hP := mul_self_of_trace_eq_one htr hdet
  have h1 := one_sub_mul_one_sub hP
  have h2 : (1 - P).det = 0 := by
    have h := det_smul_add_smul_add htr hdet 1 0 0
    simpa using h
  have h3 := mul_mul_of_det_eq_zero h2 N
  calc (1 - P) * N * P * (P * N * (1 - P)) = (1 - P) * N * (P * P) * N * (1 - P) := by
        simp only [Matrix.mul_assoc]
    _ = (1 - P) * (N * N) * (1 - P) - (1 - P) * N * ((1 - P) * N * (1 - P)) := by
        rw [hP]
        noncomm_ring
    _ = (-N.det - ((1 - P) * N).trace ^ 2) • (1 - P) := by
        rw [mul_self_fin_two, hN, zero_smul, zero_sub, ← neg_smul, Matrix.mul_smul, Matrix.mul_one,
          Matrix.smul_mul, h1, h3, Matrix.mul_smul, h3, smul_smul, sub_smul, sq]

variable {ε η : ℝ} (hε : ε = 1 ∨ ε = -1) (hη : 0 < η)
include hε hη

/-- The matrices of the spheres satisfy the equations. -/
theorem clusterMatrix_spec {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) :
    ∃ (a : ℝ) (b : Matrix (Fin 2) (Fin 2) ℂ), ε * a ∈ Icc (-η) 0 ∧ P * b * (1 - P) = b ∧
      ε • (blockAdjoint P b * b) = (a * (a ^ 2 - η ^ 2)) • (1 - P) ∧
      clusterMatrix ε η P v =
        a • (1 - P) + (a ^ 2 - η ^ 2) • P + b + ε • blockAdjoint P b := by
  have hP := mul_self_of_trace_eq_one htr hdet
  obtain ⟨h1, h2, h3⟩ := splitPauli_spec P hv
  obtain ⟨h4, h5⟩ := splitEntry_spec htr hdet hv
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have h6 : |ε * splitEntry P v| ≤ 1 := by
    rcases hε with rfl | rfl
    · rwa [one_mul]
    · rwa [neg_one_mul, abs_neg]
  have h7 := mixed_mul_mixed htr hdet h1
  obtain ⟨a, ha⟩ : ∃ a, a = -(η / 2 * (ε + splitEntry P v)) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = η / 2 * √(η - ε * a) := ⟨_, rfl⟩
  have hm : clusterMatrix ε η P v = blockMatrix P (splitPauli P v) a (a ^ 2 - η ^ 2)
      (-(ε * ρ)) (-ρ) := by
    rw [hρ, ha]
    rfl
  have ha' : ε * a ∈ Icc (-η) 0 := by
    have h10 := abs_le.1 h6
    rw [ha]
    constructor <;> nlinarith
  have hρ' : ρ ^ 2 = η ^ 2 / 4 * (η - ε * a) := by
    rw [hρ, mul_pow, Real.sq_sqrt (by linarith [ha'.2])]
    ring
  rw [h2, h4, neg_neg, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.coe_smul] at h7
  refine ⟨a, (-(ε * ρ)) • (P * splitPauli P v * (1 - P)), ha', ?_, ?_, ?_⟩
  · rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP,
      Matrix.mul_assoc _ (1 - P), one_sub_mul_one_sub hP]
  · rw [blockAdjoint_smul, blockAdjoint_mixed hP h3, Matrix.smul_mul, Matrix.mul_smul, h7,
      smul_smul, smul_smul, smul_smul]
    congr 1
    have h8 : ε * -(ε * ρ) * -(ε * ρ) * (1 - splitEntry P v ^ 2) =
        ε * ρ ^ 2 * (1 - splitEntry P v ^ 2) := by
      linear_combination ε * ρ ^ 2 * (1 - splitEntry P v ^ 2) * hε2
    rw [h8, hρ', ha]
    rcases hε with rfl | rfl <;> ring
  · rw [hm, blockAdjoint_smul, blockAdjoint_mixed hP h3, smul_smul, blockMatrix]
    congr 2
    linear_combination ρ * hε2

/-- The equations give points of the spheres. -/
theorem exists_clusterMatrix_eq {a : ℝ} {b : Matrix (Fin 2) (Fin 2) ℂ} (ha : ε * a ∈ Icc (-η) 0)
    (hb : P * b * (1 - P) = b)
    (hab : ε • (blockAdjoint P b * b) = (a * (a ^ 2 - η ^ 2)) • (1 - P)) :
    ∃ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      clusterMatrix ε η P v = a • (1 - P) + (a ^ 2 - η ^ 2) • P + b + ε • blockAdjoint P b := by
  have hP := mul_self_of_trace_eq_one htr hdet
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have h1 := mul_one_sub_self hP
  have h2 := one_sub_mul_self hP
  -- the adjoint matrix lies in the other block
  have hc : (1 - P) * blockAdjoint P b * P = blockAdjoint P b := by
    have h3 := congrArg (blockAdjoint P) hb
    rwa [blockAdjoint_mul, blockAdjoint_mul, (blockAdjoint_projection hP).1,
      (blockAdjoint_projection hP).2, ← Matrix.mul_assoc] at h3
  have hK : (splitMetric 1 P * (b + blockAdjoint P b)).IsHermitian :=
    isHermitian_add_blockAdjoint P b
  generalize blockAdjoint P b = c at hab hc hK ⊢
  have hK1 : P * (b + c) * (1 - P) = b := by
    rw [Matrix.mul_add, Matrix.add_mul, hb, ← hc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1]
    simp
  have hK2 : (1 - P) * (b + c) * P = c := by
    rw [Matrix.mul_add, Matrix.add_mul, hc, ← hb, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2]
    simp
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = η / 2 * √(η - ε * a) := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α, α = -(2 * a / η) - ε := ⟨_, rfl⟩
  have hρ' : ρ ^ 2 = η ^ 2 / 4 * (η - ε * a) := by
    rw [hρ, mul_pow, Real.sq_sqrt (by linarith [ha.2])]
    ring
  have hρ0 : ρ ≠ 0 := by
    have h3 : 0 < η - ε * a := by linarith [ha.2]
    rw [hρ]
    positivity
  have hβ : -(ε * ρ) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (left_ne_zero_of_mul_eq_one hε2) hρ0)
  obtain ⟨N, hN⟩ : ∃ N, N = blockMatrix P (b + c) α (-α) (-(ε * ρ))⁻¹ (1 * (-(ε * ρ))⁻¹) := ⟨_, rfl⟩
  obtain ⟨h3, h4⟩ := trace_mul_blockMatrix (N := b + c) (a := α) (e := -α) (β := (-(ε * ρ))⁻¹)
    (γ := 1 * (-(ε * ρ))⁻¹) htr hdet
  obtain ⟨-, -, h5, h6⟩ := blockMatrix_blocks (N := b + c) (a := α) (e := -α) (β := (-(ε * ρ))⁻¹)
    (γ := 1 * (-(ε * ρ))⁻¹) hP
  rw [← hN] at h3 h4 h5 h6
  rw [hK1] at h5
  rw [hK2, one_mul] at h6
  have hN0 : N.trace = 0 := by
    rw [← Matrix.one_mul N, ← sub_add_cancel 1 P, Matrix.add_mul, Matrix.trace_add, h3, h4]
    simp
  have hN1 : N.det = -1 := by
    have h7 := mixed_mul_mixed htr hdet hN0
    have h8 : c * b = (ε * (a * (a ^ 2 - η ^ 2))) • (1 - P) := by
      rw [← smul_smul, ← hab, smul_smul, hε2, one_smul]
    rw [h6, h5, h3, Matrix.smul_mul, Matrix.mul_smul, h8, smul_smul, smul_smul] at h7
    have h9 := congrArg Matrix.trace h7
    rw [Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, htr] at h9
    have h10 : (-(ε * ρ))⁻¹ * (-(ε * ρ))⁻¹ * (ε * (a * (a ^ 2 - η ^ 2))) = 1 - α ^ 2 := by
      have h11 : -(ε * ρ) * -(ε * ρ) = η ^ 2 / 4 * (η - ε * a) := by
        linear_combination ρ ^ 2 * hε2 + hρ'
      have h12 : 0 < η - ε * a := by linarith [ha.2]
      rw [← mul_inv, h11, inv_mul_eq_iff_eq_mul₀ (by positivity), hα]
      field_simp
      rcases hε with rfl | rfl <;> ring
    rw [h10] at h9
    norm_num at h9
    exact (neg_eq_iff_eq_neg.1 h9.symm)
  obtain ⟨v, hv⟩ := exists_metricPauli_eq (posDef_splitMetric one_pos P) (m := N)
    (hN ▸ isHermitian_splitMetric_mul hP hK) hN0
  have hv1 : ‖v‖ = 1 := by
    have h7 := det_metricPauli (posDef_splitMetric one_pos P) v
    rw [hv, hN1, neg_inj] at h7
    have h8 : ‖v‖ ^ 2 = 1 := by exact_mod_cast h7.symm
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg v) two_ne_zero).1 h8
  have hva : splitEntry P v = α := by
    rw [splitEntry, splitPauli, hv, h3, Complex.ofReal_re]
  refine ⟨v, mem_sphere_zero_iff_norm.2 hv1, ?_⟩
  have hva' : -(η / 2 * (ε + splitEntry P v)) = a := by
    rw [hva, hα]
    field_simp
    ring
  have h7 : -ρ * (-(ε * ρ))⁻¹ = ε := by
    rw [← div_eq_mul_inv, div_eq_iff hβ]
    linear_combination ρ * hε2
  rw [clusterMatrix, hva', ← hρ, blockMatrix, splitPauli, hv, h5, h6, smul_smul, smul_smul, h7,
    mul_inv_cancel₀ hβ, one_smul]

end RankOne

variable {n : ℕ}

/-- **The bundles of spheres for three close points.** -/
theorem clusterSphere_eq_image {i : Fin n} (hi : Function.Injective (withPoint i 0)) {ε η : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hη : 0 < η) {A : Set (Slice n)} (hA : A ⊆ fibre n (withPoint i 0)) :
    clusterSphere i ε η A = (fun z : Slice n × EuclideanSpace ℝ (Fin 3) =>
      coreChart i (z.1, clusterMatrix ε η (coreProjection i z.1) z.2)) '' A ×ˢ sphere 0 1 := by
  have hP : ∀ Q ∈ A, (coreProjection i Q).trace = 1 ∧ (coreProjection i Q).det = 0 := fun Q hQ => by
    have h1 := det_shifted_eq_mul (by have := i.2; omega) (hA hQ) ⟨i.val, by omega⟩
    have h2 := rootWeight_mul_eval hi (k₀ := ⟨i.val, by omega⟩)
    have h3 : withPoint i 0 ⟨i.val, by omega⟩ = 0 := Function.update_self ..
    rw [h3, zero_add] at h1 h2
    exact ⟨trace_kernelProjection h1 h2, det_kernelProjection h1⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨Q, hQ, a, b, ha, hb, hab, rfl⟩
    obtain ⟨v, hv, h⟩ := exists_clusterMatrix_eq (hP Q hQ).1 (hP Q hQ).2 hε hη ha hb hab
    exact ⟨(Q, v), ⟨hQ, hv⟩, congrArg (fun m => coreChart i (Q, m)) h⟩
  · rintro _ ⟨⟨Q, v⟩, ⟨hQ, hv⟩, rfl⟩
    obtain ⟨a, b, ha, hb, hab, h⟩ := clusterMatrix_spec (hP Q hQ).1 (hP Q hQ).2 hε hη
      (mem_sphere_zero_iff_norm.1 hv)
    exact ⟨Q, hQ, a, b, ha, hb, hab, congrArg (fun m => coreChart i (Q, m)) h⟩

end SeidelSmith
