import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.ClusterSphere
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.CoreRegion

/-!
# The matrices of the sphere bundles over three close points

## Main results

* `SeidelSmith.IsClusterMatrix.exists_real`: a function that is real on the spheres, and zero only
  at one pole.
* `SeidelSmith.clusterCore_mem`: the core lies in the sphere bundles.
* `SeidelSmith.IsClusterMatrix.blocks`: the blocks of the matrices.
* `SeidelSmith.exists_isClusterMatrix_curve`: curves in the spheres with a given velocity at the
  core.
-/

open Matrix FurtherProofs.SeidelSmith Set SymplecticKhovanov
open scoped ComplexOrder ContDiff Matrix.Norms.Frobenius

namespace SeidelSmith

variable {ε η : ℝ} {P b m : Matrix (Fin 2) (Fin 2) ℂ}

/-- The adjoint of an upper mixed block is a lower one. -/
theorem blockAdjoint_upper (hP : P * P = P) (hb : P * b * (1 - P) = b) :
    (1 - P) * blockAdjoint P b * P = blockAdjoint P b := by
  nth_rewrite 2 [← hb]
  rw [blockAdjoint_mul, blockAdjoint_mul, (blockAdjoint_projection hP).1,
    (blockAdjoint_projection hP).2, Matrix.mul_assoc]

/-- The adjoint determines a matrix. -/
theorem eq_zero_of_blockAdjoint_mul_self (h : blockAdjoint P b * b = 0) : b = 0 := by
  have h1 : bᴴ * splitMetric 1 P * b = 0 := by
    have h2 := congrArg (splitMetric 1 P * ·) h
    simpa only [blockAdjoint_eq, ← Matrix.mul_assoc, splitMetric_mul_inv, Matrix.one_mul,
      Matrix.mul_zero] using h2
  have h2 := (posDef_splitMetric one_pos P)
  by_contra hb
  obtain ⟨v, hv⟩ : ∃ v, b *ᵥ v ≠ 0 := by
    by_contra! h3
    exact hb (Matrix.ext_of_mulVec_single fun j => by rw [h3, Matrix.zero_mulVec])
  have h3 := h2.dotProduct_mulVec_pos hv
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    h1, Matrix.zero_mulVec, dotProduct_zero] at h3
  exact lt_irrefl _ h3

/-- The matrix over the core. -/
theorem isClusterMatrix_core (ε : ℝ) (hη : 0 ≤ η) (P : Matrix (Fin 2) (Fin 2) ℂ) :
    IsClusterMatrix ε η P (-η ^ 2 • P) :=
  ⟨0, 0, by simpa using hη, by simp, by simp [blockAdjoint], by simp [blockAdjoint]⟩

/-- The trace of the second diagonal block is real, and zero only over the core. -/
theorem IsClusterMatrix.exists_real (hε : ε ≠ 0) (hP : P * P = P) (htr : P.trace = 1)
    (h : IsClusterMatrix ε η P m) : ∃ a : ℝ, ε * a ∈ Icc (-η) 0 ∧ ((1 - P) * m).trace = a ∧
      (a = 0 → m = -η ^ 2 • P) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  have h1 := one_sub_mul_self hP
  have h2 := one_sub_mul_one_sub hP
  refine ⟨a, ha, ?_, ?_⟩
  · have h3 : ((1 - P) * b).trace = 0 := by
      rw [← hb, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1]
      simp
    have h4 : ((1 - P) * blockAdjoint P b).trace = 0 := by
      rw [← blockAdjoint_upper hP hb, Matrix.trace_mul_comm, Matrix.mul_assoc _ P,
        mul_one_sub_self hP]
      simp
    simp only [Matrix.mul_add, Matrix.mul_smul, h1, h2, Matrix.trace_add, Matrix.trace_smul, h3, h4,
      Matrix.trace_sub, htr, Matrix.trace_one, Fintype.card_fin]
    simp
    norm_num
  · rintro rfl
    rw [zero_mul, zero_smul, smul_eq_zero_iff_right hε] at hab
    rw [eq_zero_of_blockAdjoint_mul_self hab]
    simp [blockAdjoint]

/-- The core lies in the sphere bundles. -/
theorem clusterCore_mem {n : ℕ} {i : Fin n} {S : Set (Slice n)} (ε : ℝ) (hη : 0 ≤ η) {Q : Slice n}
    (hQ : Q ∈ S) :
    clusterCore i η Q ∈ clusterSphere i ε η S :=
  mem_clusterSphere_iff.2 ⟨Q, hQ, _, isClusterMatrix_core ε hη _, rfl⟩

/-- The adjoint of zero. -/
theorem blockAdjoint_zero (P : Matrix (Fin 2) (Fin 2) ℂ) : blockAdjoint P 0 = 0 := by
  rw [blockAdjoint, Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- A matrix is zero if its adjoint is its own negative. -/
theorem eq_zero_of_blockAdjoint (h : blockAdjoint P b = -blockAdjoint P b) : b = 0 := by
  replace h : blockAdjoint P b = 0 := by
    ext i j
    exact self_eq_neg.1 (congrFun (congrFun h i) j)
  have h1 : IsUnit (splitMetric 1 P).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (posDef_splitMetric one_pos P).isUnit
  rw [blockAdjoint_eq] at h
  have h2 := congrArg (fun m => splitMetric 1 P * (m * (splitMetric 1 P)⁻¹)) h
  simp only [Matrix.zero_mul, Matrix.mul_zero] at h2
  rw [Matrix.mul_nonsing_inv_cancel_right _ _ h1, ← Matrix.mul_assoc, splitMetric_mul_inv,
    Matrix.one_mul] at h2
  exact Matrix.conjTranspose_eq_zero.1 h2

/-- The trace of a mixed block. -/
theorem trace_eq_zero_of_mul_mul {Q : Matrix (Fin 2) (Fin 2) ℂ} (h : Q * P = 0)
    (hb : P * b * Q = b) : b.trace = 0 := by
  rw [← hb, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.zero_mul, Matrix.trace_zero]

/-- The square of the norm of an upper mixed block. -/
theorem exists_blockAdjoint_mul_self (htr : P.trace = 1) (hdet : P.det = 0)
    (hb : P * b * (1 - P) = b) : ∃ r : ℝ, 0 ≤ r ∧ blockAdjoint P b * b = r • (1 - P) := by
  have hP := mul_self_of_trace_eq_one htr hdet
  have h1 := mul_one_sub_self hP
  have h2 := one_sub_mul_self hP
  have hc := blockAdjoint_upper hP hb
  have hK : (splitMetric 1 P * (b + blockAdjoint P b)).IsHermitian :=
    isHermitian_add_blockAdjoint P b
  generalize blockAdjoint P b = c at hc hK ⊢
  have k1 : P * (b + c) * (1 - P) = b := by
    rw [Matrix.mul_add, Matrix.add_mul, hb, ← hc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1]
    simp
  have k2 : (1 - P) * (b + c) * P = c := by
    rw [Matrix.mul_add, Matrix.add_mul, hc, ← hb, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2]
    simp
  have k3 : c.trace = 0 := trace_eq_zero_of_mul_mul h1 hc
  have k4 : (b + c).trace = 0 := by
    rw [Matrix.trace_add, k3, trace_eq_zero_of_mul_mul h2 hb, add_zero]
  have k5 : ((1 - P) * (b + c)).trace = 0 := by
    rw [Matrix.mul_add, ← hb, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.zero_mul,
      Matrix.zero_mul, zero_add, ← hc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      one_sub_mul_one_sub hP, hc, k3]
  have k6 := mixed_mul_mixed htr hdet k4
  obtain ⟨v, hv⟩ := exists_metricPauli_eq (posDef_splitMetric one_pos P) hK k4
  have k7 := det_metricPauli (posDef_splitMetric one_pos P) v
  rw [hv] at k7
  rw [k1, k2, k5, k7, neg_neg, zero_pow two_ne_zero, sub_zero, Complex.coe_smul] at k6
  exact ⟨_, sq_nonneg _, k6⟩

/-- The blocks of the matrices of the spheres. -/
theorem IsClusterMatrix.blocks (htr : P.trace = 1) (hdet : P.det = 0)
    (h : IsClusterMatrix ε η P m) : ∃ a : ℝ, ε * a ∈ Icc (-η) 0 ∧ ((1 - P) * m).trace = a ∧
      (P * m).trace = a ^ 2 - η ^ 2 ∧
      (1 - P) * m * P = ε • blockAdjoint P (P * m * (1 - P)) ∧
      (1 - P) * m * P * (P * m * (1 - P)) = (a * (a ^ 2 - η ^ 2)) • (1 - P) := by
  have hP := mul_self_of_trace_eq_one htr hdet
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  have h1 := mul_one_sub_self hP
  have h2 := one_sub_mul_self hP
  have h3 := one_sub_mul_one_sub hP
  have hc := blockAdjoint_upper hP hb
  obtain ⟨c, hc'⟩ : ∃ c, c = blockAdjoint P b := ⟨_, rfl⟩
  have h4 : (1 - P).trace = 1 := by
    rw [Matrix.trace_sub, Matrix.trace_one, htr]
    norm_num
  have e1 : (1 - P) * (a • (1 - P) + (a ^ 2 - η ^ 2) • P + b + ε • c) = a • (1 - P) + ε • c := by
    rw [← hb, hc', ← hc]
    simp only [Matrix.mul_add, Matrix.mul_smul, h2, h3, ← Matrix.mul_assoc, Matrix.zero_mul,
      smul_zero, add_zero]
  have e2 : P * (a • (1 - P) + (a ^ 2 - η ^ 2) • P + b + ε • c) = (a ^ 2 - η ^ 2) • P + b := by
    rw [← hb, hc', ← hc]
    simp only [Matrix.mul_add, Matrix.mul_smul, h1, hP, ← Matrix.mul_assoc, Matrix.zero_mul,
      smul_zero, add_zero, zero_add]
  rw [← hc'] at hab hc ⊢
  have e3 : (1 - P) * (a • (1 - P) + (a ^ 2 - η ^ 2) • P + b + ε • c) * P = ε • c := by
    rw [e1, Matrix.add_mul, Matrix.smul_mul, h2, smul_zero, zero_add, Matrix.smul_mul, ← hc,
      Matrix.mul_assoc, hP]
  have e4 : P * (a • (1 - P) + (a ^ 2 - η ^ 2) • P + b + ε • c) * (1 - P) = b := by
    rw [e2, Matrix.add_mul, Matrix.smul_mul, h1, smul_zero, zero_add, ← hb,
      Matrix.mul_assoc, h3]
  refine ⟨a, ha, ?_, ?_, ?_, ?_⟩
  · rw [e1, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, h4,
      trace_eq_zero_of_mul_mul h1 hc]
    simp
  · rw [e2, Matrix.trace_add, Matrix.trace_smul, htr, trace_eq_zero_of_mul_mul h2 hb]
    simp
  · rw [e3, e4, hc']
  · rw [e3, e4, Matrix.smul_mul, hab]

/-- A smooth curve of matrices of the spheres with a given velocity at the core. -/
theorem exists_isClusterMatrix_curve (htr : P.trace = 1) (hdet : P.det = 0) (hη : 0 < η)
    (hε : ε = 1 ∨ ε = -1) (hb : P * b * (1 - P) = b) :
    ∃ m : ℝ → Matrix (Fin 2) (Fin 2) ℂ, ContDiff ℝ ∞ m ∧ m 0 = -η ^ 2 • P ∧
      (∀ t, IsClusterMatrix ε η P (m t)) ∧ HasDerivAt m (b + ε • blockAdjoint P b) 0 := by
  obtain ⟨r, hr, hrb⟩ := exists_blockAdjoint_mul_self htr hdet hb
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  -- a bounded parameter
  have hd : ∀ t : ℝ, 0 < 1 + r / η ^ 3 * t ^ 2 := fun t => by positivity
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ → ℝ, ∀ t, τ t = t / (1 + r / η ^ 3 * t ^ 2) := ⟨_, fun _ => rfl⟩
  have hτs : ContDiff ℝ ∞ τ := by
    rw [funext hτ]
    exact contDiff_id.div (by fun_prop) fun t => (hd t).ne'
  have hτ0 : τ 0 = 0 := by simp [hτ]
  have hτ' : HasDerivAt τ 1 0 := by
    have h1 : HasDerivAt (fun t : ℝ => 1 + r / η ^ 3 * t ^ 2) 0 0 :=
      (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (r / η ^ 3)).const_add 1).congr_deriv (by simp)
    rw [funext hτ]
    refine ((hasDerivAt_id (0 : ℝ)).div h1 (hd 0).ne').congr_deriv ?_
    simp
  obtain ⟨α, hα⟩ : ∃ α : ℝ → ℝ, ∀ t, α t = r / η ^ 2 * τ t ^ 2 := ⟨_, fun _ => rfl⟩
  have hα0 : ∀ t, 0 ≤ α t := fun t => by
    rw [hα]
    positivity
  have hαη : ∀ t, α t < η := fun t => by
    have h1 : α t = η * (r / η ^ 3 * t ^ 2 / (1 + r / η ^ 3 * t ^ 2) ^ 2) := by
      have := (hd t).ne'
      rw [hα, hτ]
      field_simp
    have h2 : 0 ≤ r / η ^ 3 * t ^ 2 := by positivity
    rw [h1]
    refine mul_lt_of_lt_one_right hη ((div_lt_one (pow_pos (hd t) 2)).2 ?_)
    nlinarith
  have hαs : ContDiff ℝ ∞ α := by
    rw [funext hα]
    exact contDiff_const.mul (hτs.pow 2)
  have hα00 : α 0 = 0 := by rw [hα, hτ0]; simp
  have hα' : HasDerivAt α 0 0 := by
    rw [funext hα]
    exact ((hτ'.pow 2).const_mul (r / η ^ 2)).congr_deriv (by simp [hτ0])
  have hsq : ∀ t, 0 < η ^ 2 - α t ^ 2 := fun t => by nlinarith [hα0 t, hαη t]
  obtain ⟨β, hβ⟩ : ∃ β : ℝ → ℝ, ∀ t, β t = τ t * (√(η ^ 2 - α t ^ 2) / η) := ⟨_, fun _ => rfl⟩
  have hβs : ContDiff ℝ ∞ β := by
    rw [funext hβ]
    exact hτs.mul (((contDiff_const.sub (hαs.pow 2)).sqrt fun t => (hsq t).ne').div_const η)
  have hβ0 : β 0 = 0 := by rw [hβ, hτ0, zero_mul]
  have hβ' : HasDerivAt β 1 0 := by
    have h1 := ((((hα'.pow 2).const_sub (η ^ 2)).sqrt (hsq 0).ne').div_const η)
    rw [funext hβ]
    refine (hτ'.mul h1).congr_deriv ?_
    simp [hα00, hτ0, hη.ne', Real.sqrt_sq hη.le]
  refine ⟨fun t => (-ε * α t) • (1 - P) + ((-ε * α t) ^ 2 - η ^ 2) • P + β t • b +
    ε • blockAdjoint P (β t • b), ?_, ?_, fun t => ?_, ?_⟩
  · have h1 := contDiff_const.mul hαs (f := fun _ => -ε)
    simp only [blockAdjoint_smul]
    exact (((h1.smul contDiff_const).add (((h1.pow 2).sub contDiff_const).smul contDiff_const)).add
      (hβs.smul contDiff_const)).add ((hβs.smul contDiff_const).const_smul ε)
  · simp only [hα00, hβ0, zero_smul, blockAdjoint_zero, smul_zero, add_zero, mul_zero, zero_add]
    simp
  · have h3 : (-ε * α t) ^ 2 = α t ^ 2 := by linear_combination α t ^ 2 * hε2
    have h4 : ε * (-ε * α t) = -α t := by linear_combination -α t * hε2
    refine ⟨-ε * α t, β t • b, ?_, ?_, ?_, rfl⟩
    · rw [h4]
      exact ⟨neg_le_neg (hαη t).le, neg_nonpos.2 (hα0 t)⟩
    · rw [Matrix.mul_smul, Matrix.smul_mul, hb]
    · have h5 : β t ^ 2 = τ t ^ 2 * (η ^ 2 - α t ^ 2) / η ^ 2 := by
        rw [hβ, mul_pow, div_pow, Real.sq_sqrt (hsq t).le]
        ring
      rw [blockAdjoint_smul, Matrix.smul_mul, Matrix.mul_smul, hrb, smul_smul, smul_smul, smul_smul]
      congr 1
      rw [h3]
      have h6 : β t ^ 2 * r = α t * (η ^ 2 - α t ^ 2) := by
        rw [h5]
        linear_combination -(η ^ 2 - α t ^ 2) * hα t
      linear_combination ε * h6
  · have h1 := hα'.const_mul (-ε)
    have h2 := (((h1.smul_const (1 - P)).add (((h1.pow 2).sub_const (η ^ 2)).smul_const P)).add
      (hβ'.smul_const b)).add ((hβ'.smul_const (blockAdjoint P b)).const_smul ε)
    simp only [blockAdjoint_smul]
    refine h2.congr_deriv ?_
    simp [hα00]

end SeidelSmith
