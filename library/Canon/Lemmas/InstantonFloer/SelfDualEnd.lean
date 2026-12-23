/-
Self-dual endomorphisms of a Euclidean space of dimension four.
-/
import Canon.Lemmas.InstantonFloer.OrthogonalPart
import Mathlib.Algebra.Order.Star.Real

/-!
# Self-dual endomorphisms

Let `G` be the Gram matrix of a metric on a tangent space of `ℝ × S³`.  The self-dual part of an
endomorphism is a multiple of an orthogonal almost complex structure, its orthogonal part, unless it
is zero, and it is not zero for an almost complex structure that induces the orientation.

## Main results

* `selfDualEnd_changeBasis`, `orthogonalPart_changeBasis`: the self-dual and the orthogonal part in
  another basis.
* `exists_selfDualEnd_eq_smul`: the orthogonal part is an almost complex structure.
* `orthogonalPart_vecMulVec`: an orthogonal almost complex structure from one of its values.
* `IsPositive.det_planes_nonneg`: the orientation of the planes of an almost complex structure.
* `selfDualEnd_ne_zero_of_isPositive`, `selfDualEnd_smul_add_timeTo_ne_zero`: endomorphisms with a
  self-dual part.
-/

open Matrix

noncomputable section

namespace SingularInstanton

/-- The dual of a decomposable 2-form. -/
theorem dotProduct_dualMatrix_mulVec (a b x y : Fin 4 → ℝ) :
    x ⬝ᵥ dualMatrix (vecMulVec a b - vecMulVec b a) *ᵥ y = (Matrix.of ![x, y, a, b]).det := by
  have e1 : Fin.succAbove (1 : Fin 4) 2 = 3 := rfl
  have e2 : Fin.succAbove (2 : Fin 4) 2 = 3 := rfl
  have e3 : Fin.succAbove (3 : Fin 4) 2 = 2 := rfl
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, dualMatrix, Matrix.mulVec, dotProduct,
    vecMulVec_apply, e1, e2, e3]
  ring

/-- The dual is linear. -/
theorem isLinearMap_dualMatrix : IsLinearMap ℝ dualMatrix :=
  ⟨fun ω η => by simpa using dualMatrix_add 1 1 ω η,
    fun c ω => by simpa using dualMatrix_add c 0 ω 0⟩

/-- **The dual in another basis.** -/
theorem dualMatrix_changeBasis {β : Matrix (Fin 4) (Fin 4) ℝ} (h : βᵀ = -β)
    (P : Matrix (Fin 4) (Fin 4) ℝ) :
    P * dualMatrix (Pᵀ * β * P) * Pᵀ = P.det • dualMatrix β := by
  have hs (i j) : β j i = -β i j := congrFun (congrFun h i) j
  have h2 : (2 : ℝ) • β = ∑ j, (vecMulVec (β.col j) (Pi.single j 1) -
      vecMulVec (Pi.single j 1) (β.col j)) := by
    ext i j
    simp [Matrix.sum_apply, vecMulVec_apply, Pi.single_apply, hs j i, two_mul,
      Finset.sum_sub_distrib]
    ring
  have h3 (a b : Fin 4 → ℝ) : P * dualMatrix (Pᵀ * (vecMulVec a b - vecMulVec b a) * P) * Pᵀ =
      P.det • dualMatrix (vecMulVec a b - vecMulVec b a) := by
    have h4 (a b : Fin 4 → ℝ) : Pᵀ * vecMulVec a b * P = vecMulVec (Pᵀ *ᵥ a) (b ᵥ* P) := by
      rw [mul_vecMulVec, vecMulVec_mul]
    ext i j
    have h5 (M : Matrix (Fin 4) (Fin 4) ℝ) : (P * M * Pᵀ) i j = P.row i ⬝ᵥ M *ᵥ P.row j := by
      simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, transpose_apply, Finset.sum_mul,
        Finset.mul_sum, Matrix.row]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have h6 (M : Matrix (Fin 4) (Fin 4) ℝ) : M i j = Pi.single i 1 ⬝ᵥ M *ᵥ Pi.single j 1 := by
      simp
    rw [h5, Matrix.mul_sub, Matrix.sub_mul, h4, h4, mulVec_transpose, mulVec_transpose,
      dotProduct_dualMatrix_mulVec, Matrix.smul_apply, h6 (dualMatrix _),
      dotProduct_dualMatrix_mulVec, smul_eq_mul, mul_comm, ← det_mul]
    congr 1
    ext k l
    fin_cases k <;> simp [Matrix.mul_apply, vecMul, dotProduct, Pi.single_apply]
  have h4 : (2 : ℝ) • (P * dualMatrix (Pᵀ * β * P) * Pᵀ) = (2 : ℝ) • P.det • dualMatrix β := by
    let L := isLinearMap_dualMatrix.mk' dualMatrix
    have h5 : (2 : ℝ) • (P * dualMatrix (Pᵀ * β * P) * Pᵀ) =
        P * L (Pᵀ * ((2 : ℝ) • β) * P) * Pᵀ := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, map_smul]
      rfl
    have h6 : (2 : ℝ) • P.det • dualMatrix β = P.det • L ((2 : ℝ) • β) := by
      rw [map_smul, smul_comm]
      rfl
    rw [h5, h6, h2]
    simp only [Matrix.mul_sum, Matrix.sum_mul, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => h3 _ _
  exact smul_right_injective _ two_ne_zero h4

/-- The dual of a skew matrix is skew. -/
theorem dualMatrix_transpose {β : Matrix (Fin 4) (Fin 4) ℝ} (h : βᵀ = -β) :
    (dualMatrix β)ᵀ = -dualMatrix β := by
  have hs (i j) : β j i = -β i j := congrFun (congrFun h i) j
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dualMatrix, hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3]

/-- The dual of the dual. -/
theorem dualMatrix_dualMatrix {β : Matrix (Fin 4) (Fin 4) ℝ} (h : βᵀ = -β) :
    dualMatrix (dualMatrix β) = β := by
  have hs (i j) : β j i = -β i j := congrFun (congrFun h i) j
  have h0 (i) : β i i = 0 := by linarith [hs i i]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dualMatrix, h0]

variable {G A P Ω Ω' : Matrix (Fin 4) (Fin 4) ℝ}

/-- The endomorphism `Ω` is skew for the metric with Gram matrix `G`, and its 2-form is
self-dual. -/
structure IsSelfDual (G Ω : Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  transpose_eq : (G * Ω)ᵀ = -(G * Ω)
  dual_eq : dualMatrix (G * Ω) * G = Real.sqrt G.det • Ω

/-- The 2-form of the self-dual part of an endomorphism. -/
theorem mul_selfDualEnd (hG : G.PosDef) (A : Matrix (Fin 4) (Fin 4) ℝ) :
    G * selfDualEnd G A = G * A - (G * A)ᵀ +
      (Real.sqrt G.det)⁻¹ • (G * dualMatrix (G * A - (G * A)ᵀ) * G) := by
  rw [selfDualEnd, Matrix.mul_add, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hG.det_pos.ne'.isUnit, Matrix.one_mul, Matrix.mul_smul,
    Matrix.mul_assoc]

/-- **The self-dual part** of an endomorphism is self-dual. -/
theorem isSelfDual_selfDualEnd (hG : G.PosDef) (A : Matrix (Fin 4) (Fin 4) ℝ) :
    IsSelfDual G (selfDualEnd G A) := by
  have hs := isHermitian_iff_isSymm.1 hG.1
  have hs' : Gᵀ = G := hs
  set ω := G * A - (G * A)ᵀ with hω
  have h1 : ωᵀ = -ω := by simp [hω]
  have h2 := dualMatrix_transpose h1
  have h3 := dualMatrix_changeBasis h2 G
  rw [hs', dualMatrix_dualMatrix h1] at h3
  have h4 : (0 : ℝ) < Real.sqrt G.det := Real.sqrt_pos.2 hG.det_pos
  have h5 : dualMatrix (G * dualMatrix ω * G) * G = G.det • (G⁻¹ * ω) := by
    have h6 := congrArg (G⁻¹ * ·) h3
    simp only [Matrix.mul_smul] at h6
    rw [← h6, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hG.det_pos.ne'.isUnit, Matrix.one_mul]
  refine ⟨?_, ?_⟩
  · rw [mul_selfDualEnd hG, ← hω, transpose_add, transpose_smul, transpose_mul, transpose_mul,
      hs', h1, h2, neg_add, ← smul_neg]
    simp [Matrix.mul_assoc]
  · rw [mul_selfDualEnd hG, ← hω, isLinearMap_dualMatrix.map_add, isLinearMap_dualMatrix.map_smul,
      Matrix.add_mul, Matrix.smul_mul, h5, selfDualEnd, ← hω, smul_add, smul_smul, smul_smul,
      mul_inv_cancel₀ h4.ne', one_smul, add_comm]
    congr 2
    rw [inv_mul_eq_div, Real.div_sqrt]

/-- The square of a self-dual endomorphism. -/
theorem IsSelfDual.mul_self (h : IsSelfDual G Ω) (hG : G.PosDef) :
    Ω * Ω = -(pfaffian (G * Ω) / Real.sqrt G.det) • 1 := by
  have h1 := dualMatrix_mul h.transpose_eq
  rw [← Matrix.mul_assoc, h.dual_eq, Matrix.smul_mul] at h1
  have h4 : (0 : ℝ) < Real.sqrt G.det := Real.sqrt_pos.2 hG.det_pos
  rw [← smul_right_injective _ h4.ne' |>.eq_iff]
  simp only [h1, smul_smul]
  congr 1
  field_simp

/-- The product of two images under `P`. -/
theorem mulVec_dotProduct_mulVec (P G : Matrix (Fin 4) (Fin 4) ℝ) (x y : Fin 4 → ℝ) :
    (P *ᵥ x) ⬝ᵥ G *ᵥ (P *ᵥ y) = x ⬝ᵥ (Pᵀ * G * P) *ᵥ y := by
  rw [mulVec_mulVec, ← vecMul_transpose P x, ← dotProduct_mulVec, mulVec_mulVec, Matrix.mul_assoc]

/-- The length of the images under a self-dual endomorphism. -/
theorem IsSelfDual.dotProduct_image (h : IsSelfDual G Ω) (hG : G.PosDef) (x : Fin 4 → ℝ) :
    (Ω *ᵥ x) ⬝ᵥ G *ᵥ (Ω *ᵥ x) = pfaffian (G * Ω) / Real.sqrt G.det * (x ⬝ᵥ G *ᵥ x) := by
  have hs : Gᵀ = G := isHermitian_iff_isSymm.1 hG.1
  have h1 : Ωᵀ * G = -(G * Ω) := by rw [← h.transpose_eq, transpose_mul, hs]
  rw [mulVec_dotProduct_mulVec, h1, Matrix.neg_mul, Matrix.mul_assoc, h.mul_self hG]
  simp [smul_mulVec]

/-- A self-dual endomorphism with a kernel is zero. -/
theorem IsSelfDual.eq_zero (h : IsSelfDual G Ω) (hG : G.PosDef) {x : Fin 4 → ℝ} (hx : x ≠ 0)
    (h0 : Ω *ᵥ x = 0) : Ω = 0 := by
  have h1 := h.dotProduct_image hG x
  rw [h0, zero_dotProduct] at h1
  have h2 : x ⬝ᵥ G *ᵥ x ≠ 0 := (by simpa using hG.dotProduct_mulVec_pos hx : (0 : ℝ) < _).ne'
  have h3 := (mul_eq_zero.1 h1.symm).resolve_right h2
  refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
  by_contra hy
  have h4 := hG.dotProduct_mulVec_pos (x := Ω *ᵥ y) (by simpa using hy)
  have h5 := h.dotProduct_image hG y
  rw [h3, zero_mul] at h5
  simp only [star_trivial] at h4
  exact h4.ne' h5

theorem IsSelfDual.smul (h : IsSelfDual G Ω) (r : ℝ) : IsSelfDual G (r • Ω) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_smul, transpose_smul, h.transpose_eq, smul_neg]
  · rw [Matrix.mul_smul, isLinearMap_dualMatrix.map_smul, Matrix.smul_mul, h.dual_eq, smul_comm]

theorem IsSelfDual.sub (h : IsSelfDual G Ω) (h' : IsSelfDual G Ω') : IsSelfDual G (Ω - Ω') := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_sub, transpose_sub, h.transpose_eq, h'.transpose_eq]
    abel
  · rw [Matrix.mul_sub, isLinearMap_dualMatrix.map_sub, Matrix.sub_mul, h.dual_eq, h'.dual_eq,
      smul_sub]

/-- An orthogonal almost complex structure which induces the orientation is self-dual. -/
theorem isSelfDual_of_orthogonal {J : Matrix (Fin 4) (Fin 4) ℝ} (hG : G.PosDef) (hJ : J * J = -1)
    (hp : IsPositive J) (ho : Jᵀ * G * J = G) : IsSelfDual G J :=
  ⟨transpose_mul_eq_neg hG hJ ho, dualMatrix_mul_eq hG hJ hp ho⟩

/-- A self-dual endomorphism with square `-1` is an isometry. -/
theorem IsSelfDual.isometry (h : IsSelfDual G Ω) (hG : G.PosDef) (hΩ : Ω * Ω = -1) :
    Ωᵀ * G * Ω = G := by
  have hs : Gᵀ = G := isHermitian_iff_isSymm.1 hG.1
  have h1 : Ωᵀ * G = -(G * Ω) := by rw [← h.transpose_eq, transpose_mul, hs]
  rw [h1, Matrix.neg_mul, Matrix.mul_assoc, hΩ, Matrix.mul_neg, Matrix.mul_one, neg_neg]

/-- A self-dual endomorphism with square `-1` induces the orientation on each pair of its planes. -/
theorem IsSelfDual.det_planes_nonneg (h : IsSelfDual G Ω) (hG : G.PosDef) (hΩ : Ω * Ω = -1)
    (x y : Fin 4 → ℝ) : 0 ≤ (Matrix.of ![x, Ω *ᵥ x, y, Ω *ᵥ y]).det := by
  obtain rfl | hx := eq_or_ne x 0
  · rw [Matrix.det_eq_zero_of_row_eq_zero 0 fun _ => rfl]
  obtain rfl | hy := eq_or_ne y 0
  · rw [Matrix.det_eq_zero_of_row_eq_zero 2 fun _ => rfl]
  have hs : Gᵀ = G := isHermitian_iff_isSymm.1 hG.1
  have ho := h.isometry hG hΩ
  have hpos {x : Fin 4 → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ G *ᵥ x := by
    simpa using hG.dotProduct_mulVec_pos hx
  have hsym (x y : Fin 4 → ℝ) : x ⬝ᵥ G *ᵥ y = y ⬝ᵥ G *ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]
  have hΩ2 (x : Fin 4 → ℝ) : Ω *ᵥ (Ω *ᵥ x) = -x := by
    rw [mulVec_mulVec, hΩ, neg_mulVec, one_mulVec]
  have hiso (x y : Fin 4 → ℝ) : (Ω *ᵥ x) ⬝ᵥ G *ᵥ (Ω *ᵥ y) = x ⬝ᵥ G *ᵥ y := by
    rw [mulVec_dotProduct_mulVec, ho]
  have hskew (x y : Fin 4 → ℝ) : (Ω *ᵥ x) ⬝ᵥ G *ᵥ y = -(x ⬝ᵥ G *ᵥ (Ω *ᵥ y)) := by
    rw [← hiso x (Ω *ᵥ y), hΩ2, mulVec_neg, dotProduct_neg, neg_neg]
  have h0 (x : Fin 4 → ℝ) : x ⬝ᵥ G *ᵥ (Ω *ᵥ x) = 0 := by
    have := hskew x x
    rw [hsym] at this
    linarith
  have hpf : 0 < pfaffian (G * Ω) := by
    have h1 := h.dotProduct_image hG x
    rw [hiso] at h1
    have h2 : pfaffian (G * Ω) / Real.sqrt G.det = 1 :=
      mul_right_cancel₀ (hpos hx).ne' (by rw [← h1, one_mul])
    have h4 : (0 : ℝ) < Real.sqrt G.det := Real.sqrt_pos.2 hG.det_pos
    rw [div_eq_one_iff_eq h4.ne'] at h2
    rwa [h2]
  refine nonneg_of_mul_nonneg_right (a := pfaffian (G * Ω)) ?_ hpf
  rw [pfaffian_mul_det h.transpose_eq]
  simp only [← mulVec_mulVec, hΩ2, mulVec_neg, dotProduct_neg, hiso, hskew]
  have h1 : 0 ≤ (y ⬝ᵥ G *ᵥ y) * ((x ⬝ᵥ G *ᵥ x) * (y ⬝ᵥ G *ᵥ y) - (x ⬝ᵥ G *ᵥ (Ω *ᵥ y)) ^ 2 -
      (x ⬝ᵥ G *ᵥ y) ^ 2) := by
    set z := (y ⬝ᵥ G *ᵥ y) • x - (x ⬝ᵥ G *ᵥ y) • y - (x ⬝ᵥ G *ᵥ (Ω *ᵥ y)) • (Ω *ᵥ y) with hz
    have h2 : 0 ≤ z ⬝ᵥ G *ᵥ z := by simpa using hG.posSemidef.dotProduct_mulVec_nonneg z
    refine h2.trans_eq ?_
    rw [hz]
    simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hiso, h0, hsym y x, hsym (Ω *ᵥ y)]
    ring
  have h2 := nonneg_of_mul_nonneg_right h1 (hpos hy)
  linarith

/-- **An almost complex structure** which induces the orientation does so on each pair of its
planes. -/
theorem IsPositive.det_planes_nonneg {J : Matrix (Fin 4) (Fin 4) ℝ} (hp : IsPositive J)
    (hJ : J * J = -1) (x y : Fin 4 → ℝ) : 0 ≤ (Matrix.of ![x, J *ᵥ x, y, J *ᵥ y]).det := by
  have hG : (1 + Jᵀ * J).PosDef := by
    simpa using Matrix.PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self J)
  refine (isSelfDual_of_orthogonal hG hJ hp ?_).det_planes_nonneg hG hJ x y
  have h1 : Jᵀ * Jᵀ = -1 := by rw [← transpose_mul, hJ, transpose_neg, transpose_one]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, hJ]
  simp [add_comm]

/-- **The orthogonal part** of an endomorphism whose self-dual part is not zero. -/
theorem exists_selfDualEnd_eq_smul (hG : G.PosDef) (h : selfDualEnd G A ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ selfDualEnd G A = r • orthogonalPart G A ∧
      orthogonalPart G A * orthogonalPart G A = -1 := by
  have hd := isSelfDual_selfDualEnd hG A
  set μ := pfaffian (G * selfDualEnd G A) / Real.sqrt G.det with hμ
  have hsq : selfDualEnd G A * selfDualEnd G A = -μ • 1 := hd.mul_self hG
  have hμ0 : 0 < μ := by
    obtain ⟨x, hx⟩ : ∃ x, selfDualEnd G A *ᵥ x ≠ 0 := by
      by_contra! h0
      exact h (Matrix.toLin'.injective (LinearMap.ext fun y => by simpa using h0 y))
    have hx0 : x ≠ 0 := fun h0 => hx (by rw [h0, mulVec_zero])
    have h1 := hd.dotProduct_image hG x
    have h2 := hG.dotProduct_mulVec_pos hx
    have h3 := hG.dotProduct_mulVec_pos hx0
    simp only [star_trivial] at h2 h3
    rw [h1] at h2
    exact pos_of_mul_pos_left h2 h3.le
  have h1 : orthogonalPart G A = (Real.sqrt μ)⁻¹ • selfDualEnd G A := by
    rw [orthogonalPart, hsq]
    simp
  have h2 : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ0
  refine ⟨Real.sqrt μ, h2, by rw [h1, smul_inv_smul₀ h2.ne'], ?_⟩
  rw [h1, Matrix.smul_mul, Matrix.mul_smul, hsq, smul_smul, smul_smul, ← mul_inv, ← pow_two,
    Real.sq_sqrt hμ0.le, mul_neg, inv_mul_cancel₀ hμ0.ne', neg_one_smul]

/-- **The self-dual part in another basis.** -/
theorem selfDualEnd_changeBasis (hG : G.PosDef) (hP : 0 < P.det) (A : Matrix (Fin 4) (Fin 4) ℝ) :
    selfDualEnd (Pᵀ * G * P) (P⁻¹ * A * P) = P⁻¹ * selfDualEnd G A * P := by
  have hu := hP.ne'.isUnit
  have hs : Gᵀ = G := isHermitian_iff_isSymm.1 hG.1
  set ω := G * A - (G * A)ᵀ with hω
  have h1 : ωᵀ = -ω := by simp [hω]
  have h2 : Pᵀ * G * P * (P⁻¹ * A * P) - (Pᵀ * G * P * (P⁻¹ * A * P))ᵀ = Pᵀ * ω * P := by
    have h3 : Pᵀ * G * P * (P⁻¹ * A * P) = Pᵀ * (G * A) * P := by
      simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hu]
    rw [h3, hω, Matrix.mul_sub, Matrix.sub_mul, transpose_mul, transpose_mul, transpose_transpose,
      Matrix.mul_assoc Pᵀ (G * A)ᵀ]
  have h3 : dualMatrix (Pᵀ * ω * P) * Pᵀ = P.det • (P⁻¹ * dualMatrix ω) := by
    rw [← Matrix.mul_smul, ← dualMatrix_changeBasis h1 P, Matrix.mul_assoc P,
      Matrix.nonsing_inv_mul_cancel_left _ _ hu]
  have h4 : Real.sqrt (Pᵀ * G * P).det = P.det * Real.sqrt G.det := by
    rw [det_mul, det_mul, det_transpose, mul_right_comm, ← pow_two,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hP.le]
  rw [selfDualEnd, h2, h4, selfDualEnd, ← hω]
  have h5 : (Pᵀ * G * P)⁻¹ * (Pᵀ * ω * P) = P⁻¹ * (G⁻¹ * ω) * P := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul_cancel_left _ _ (by rwa [det_transpose])]
  have h6 : dualMatrix (Pᵀ * ω * P) * (Pᵀ * G * P) = P.det • (P⁻¹ * (dualMatrix ω * G) * P) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h3]
    simp only [Matrix.smul_mul, Matrix.mul_assoc]
  rw [h5, h6, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ hP.ne', one_mul, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- An almost complex structure in another basis. -/
theorem changeBasis_mul_self {F N : Matrix (Fin 4) (Fin 4) ℝ} (hF : F.det ≠ 0) (hN : N * N = -1) :
    F⁻¹ * N * F * (F⁻¹ * N * F) = -1 := by
  calc F⁻¹ * N * F * (F⁻¹ * N * F) = F⁻¹ * (N * (F * F⁻¹) * N) * F := by
        simp only [Matrix.mul_assoc]
    _ = -1 := by
        rw [Matrix.mul_nonsing_inv _ hF.isUnit, mul_one, hN, mul_neg, mul_one, neg_mul,
          Matrix.nonsing_inv_mul _ hF.isUnit]

/-- **The orthogonal part in another basis.** -/
theorem orthogonalPart_changeBasis (hG : G.PosDef) (hP : 0 < P.det) (A : Matrix (Fin 4) (Fin 4) ℝ) :
    orthogonalPart (Pᵀ * G * P) (P⁻¹ * A * P) = P⁻¹ * orthogonalPart G A * P := by
  have hsq := (isSelfDual_selfDualEnd hG A).mul_self hG
  rw [orthogonalPart, selfDualEnd_changeBasis hG hP, orthogonalPart, Matrix.mul_smul,
    Matrix.smul_mul]
  congr 4
  have h1 : P⁻¹ * selfDualEnd G A * P * (P⁻¹ * selfDualEnd G A * P) =
      selfDualEnd G A * selfDualEnd G A := by
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hP.ne'.isUnit]
    rw [← Matrix.mul_assoc (selfDualEnd G A), hsq]
    simp [Matrix.nonsing_inv_mul _ hP.ne'.isUnit]
  rw [h1]

/-- The self-dual part of an endomorphism of rank one. -/
theorem selfDualEnd_vecMulVec_mulVec (hG : G.PosDef) {x v : Fin 4 → ℝ} (h0 : x ⬝ᵥ G *ᵥ v = 0) :
    selfDualEnd G (vecMulVec v (G *ᵥ x)) *ᵥ x = (x ⬝ᵥ G *ᵥ x) • v := by
  have hs : Gᵀ = G := isHermitian_iff_isSymm.1 hG.1
  have h2 : G * vecMulVec v (G *ᵥ x) - (G * vecMulVec v (G *ᵥ x))ᵀ =
      vecMulVec (G *ᵥ v) (G *ᵥ x) - vecMulVec (G *ᵥ x) (G *ᵥ v) := by
    rw [mul_vecMulVec, transpose_vecMulVec]
  have h3 : dualMatrix (vecMulVec (G *ᵥ v) (G *ᵥ x) - vecMulVec (G *ᵥ x) (G *ᵥ v)) *ᵥ (G *ᵥ x) =
      0 := by
    refine dotProduct_eq_zero_iff.1 fun y => ?_
    rw [dotProduct_comm, dotProduct_dualMatrix_mulVec]
    exact det_zero_of_row_eq (i := 1) (j := 3) (by decide) rfl
  rw [selfDualEnd, h2, add_mulVec, smul_mulVec, ← mulVec_mulVec x (dualMatrix _), h3, smul_zero,
    add_zero, ← mulVec_mulVec, sub_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, dotProduct_comm,
    dotProduct_comm (G *ᵥ v), h0]
  simp [mulVec_smul, Matrix.nonsing_inv_mul _ hG.det_pos.ne'.isUnit]

/-- **An orthogonal almost complex structure from one of its values.** -/
theorem orthogonalPart_vecMulVec {J : Matrix (Fin 4) (Fin 4) ℝ} (hG : G.PosDef) (hJ : J * J = -1)
    (hd : IsSelfDual G J) {x v : Fin 4 → ℝ} (hx : x ≠ 0) {r : ℝ} (hr : 0 < r)
    (h : J *ᵥ x = r • v) : orthogonalPart G (vecMulVec v (G *ᵥ x)) = J := by
  have hpos : 0 < x ⬝ᵥ G *ᵥ x := by simpa using hG.dotProduct_mulVec_pos hx
  have h0 : x ⬝ᵥ G *ᵥ v = 0 := by
    have h1 : x ⬝ᵥ G *ᵥ (J *ᵥ x) = -(x ⬝ᵥ G *ᵥ (J *ᵥ x)) := by
      conv_lhs => rw [mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hd.transpose_eq]
      rw [neg_mulVec, neg_dotProduct, dotProduct_comm, mulVec_mulVec]
    have h2 : x ⬝ᵥ G *ᵥ (J *ᵥ x) = 0 := by linarith
    rw [h, mulVec_smul, dotProduct_smul, smul_eq_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left hr.ne'
  have h2 : selfDualEnd G (vecMulVec v (G *ᵥ x)) = (x ⬝ᵥ G *ᵥ x / r) • J := by
    refine sub_eq_zero.1 (((isSelfDual_selfDualEnd hG _).sub (hd.smul _)).eq_zero hG hx ?_)
    rw [sub_mulVec, selfDualEnd_vecMulVec_mulVec hG h0, smul_mulVec, h, smul_smul,
      div_mul_cancel₀ _ hr.ne', sub_self]
  exact orthogonalPart_eq_of_selfDualEnd (div_pos hpos hr) hJ h2

/-- The 2-form of an endomorphism without self-dual part is anti-self-dual, so that its Pfaffian is
not positive. -/
theorem pfaffian_nonpos_of_selfDualEnd_eq_zero (hG : G.PosDef) (h : selfDualEnd G A = 0) :
    pfaffian (G * A - (G * A)ᵀ) ≤ 0 := by
  set ω := G * A - (G * A)ᵀ with hω
  have hs : Gᵀ = G := isHermitian_iff_isSymm.1 hG.1
  have h1 : ωᵀ = -ω := by simp [hω]
  have h2 : G⁻¹ * ω = -(Real.sqrt G.det)⁻¹ • (dualMatrix ω * G) := by
    rw [neg_smul, eq_neg_iff_add_eq_zero, ← h, selfDualEnd]
  have h3 : ω * (G⁻¹ * ω) = ((Real.sqrt G.det)⁻¹ * pfaffian ω) • G := by
    have h4 : ω * dualMatrix ω = -pfaffian ω • 1 := by
      have h5 := congrArg transpose (dualMatrix_mul h1)
      rw [transpose_mul, h1, dualMatrix_transpose h1, transpose_smul, transpose_one] at h5
      simpa using h5
    rw [h2, Matrix.mul_smul, ← Matrix.mul_assoc, h4, Matrix.smul_mul, Matrix.one_mul, smul_smul]
    congr 1
    ring
  have h4 := congrArg (fun M => Pi.single 0 1 ⬝ᵥ M *ᵥ Pi.single 0 1) h3
  have h5 : 0 < Pi.single 0 1 ⬝ᵥ G *ᵥ Pi.single 0 1 := by
    simpa using hG.dotProduct_mulVec_pos (x := Pi.single 0 1) (by simp)
  have h6 : 0 ≤ (ω *ᵥ Pi.single 0 1) ⬝ᵥ G⁻¹ *ᵥ (ω *ᵥ Pi.single 0 1) := by
    simpa using hG.inv.posSemidef.dotProduct_mulVec_nonneg (ω *ᵥ Pi.single 0 1)
  rw [mulVec_dotProduct_mulVec, h1, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc, neg_mulVec,
    dotProduct_neg] at h6
  simp only [smul_mulVec, dotProduct_smul, smul_eq_mul] at h4
  rw [h4, mul_assoc, mul_left_comm] at h6
  have h7 : (0 : ℝ) < (Real.sqrt G.det)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hG.det_pos)
  by_contra! h8
  linarith [mul_pos h8 (mul_pos h7 h5)]

/-- An endomorphism has a self-dual part if its 2-form is positive on the blocks of a positive
basis. -/
theorem selfDualEnd_ne_zero_of_det (hG : G.PosDef) {b c d : Fin 4 → ℝ}
    (h : 0 ≤ (Matrix.of ![Pi.single 0 1, b, c, d]).det) {ω : Matrix (Fin 4) (Fin 4) ℝ}
    (hω : G * A - (G * A)ᵀ = ω)
    (h' : 0 < (Pi.single 0 1 ⬝ᵥ ω *ᵥ b) * (c ⬝ᵥ ω *ᵥ d) - (Pi.single 0 1 ⬝ᵥ ω *ᵥ c) *
      (b ⬝ᵥ ω *ᵥ d) + (Pi.single 0 1 ⬝ᵥ ω *ᵥ d) * (b ⬝ᵥ ω *ᵥ c)) : selfDualEnd G A ≠ 0 := by
  intro h0
  subst hω
  rw [← pfaffian_mul_det (by simp)] at h'
  linarith [mul_nonpos_of_nonpos_of_nonneg (pfaffian_nonpos_of_selfDualEnd_eq_zero hG h0) h]

/-- There is a vector at which two functionals vanish. -/
theorem exists_dotProduct_eq_zero (a b : Fin 4 → ℝ) :
    ∃ c : Fin 4 → ℝ, c ≠ 0 ∧ a ⬝ᵥ c = 0 ∧ b ⬝ᵥ c = 0 := by
  obtain ⟨c, hc, hc0⟩ := (LinearMap.ker (Matrix.toLin' (Matrix.of ![a, b]))).ne_bot_iff.1
    (LinearMap.ker_ne_bot_of_finrank_lt (by simp))
  exact ⟨c, hc0, congrFun hc 0, congrFun hc 1⟩

/-- The values of the 2-form of an endomorphism. -/
theorem dotProduct_sub_transpose_mulVec (x y : Fin 4 → ℝ) :
    x ⬝ᵥ (G * A - (G * A)ᵀ) *ᵥ y = x ⬝ᵥ G *ᵥ (A *ᵥ y) - y ⬝ᵥ G *ᵥ (A *ᵥ x) := by
  rw [sub_mulVec, dotProduct_sub, mulVec_transpose, dotProduct_comm x (y ᵥ* _), ← dotProduct_mulVec,
    mulVec_mulVec, mulVec_mulVec]

/-- **An almost complex structure** which induces the orientation has a self-dual part. -/
theorem selfDualEnd_ne_zero_of_isPositive {J : Matrix (Fin 4) (Fin 4) ℝ} (hG : G.PosDef)
    (hJ : J * J = -1) (hp : IsPositive J) : selfDualEnd G J ≠ 0 := by
  have hpos {x : Fin 4 → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ G *ᵥ x := by
    simpa using hG.dotProduct_mulVec_pos hx
  have hnn (x : Fin 4 → ℝ) : 0 ≤ x ⬝ᵥ G *ᵥ x := by
    simpa using hG.posSemidef.dotProduct_mulVec_nonneg x
  have hJJ (x : Fin 4 → ℝ) : J *ᵥ (J *ᵥ x) = -x := by
    rw [mulVec_mulVec, hJ, neg_mulVec, one_mulVec]
  set ω := G * J - (G * J)ᵀ with hω
  have hωv (x : Fin 4 → ℝ) : x ⬝ᵥ ω *ᵥ (J *ᵥ x) =
      -(x ⬝ᵥ G *ᵥ x) - (J *ᵥ x) ⬝ᵥ G *ᵥ (J *ᵥ x) := by
    rw [hω, dotProduct_sub_transpose_mulVec, hJJ, mulVec_neg, dotProduct_neg]
  obtain ⟨c, hc, h1, h2⟩ := exists_dotProduct_eq_zero (Pi.single 0 1 ᵥ* ω)
    (Pi.single 0 1 ᵥ* ω ᵥ* J)
  rw [← dotProduct_mulVec] at h1 h2
  rw [← dotProduct_mulVec] at h2
  refine selfDualEnd_ne_zero_of_det hG (hp c) hω.symm ?_
  rw [h1, h2, zero_mul, zero_mul, sub_zero, add_zero, hωv, hωv]
  have h3 := hpos (x := Pi.single 0 1) (by simp)
  have h4 := hpos hc
  exact mul_pos_of_neg_of_neg (by linarith [hnn (J *ᵥ Pi.single 0 1)]) (by linarith [hnn (J *ᵥ c)])

/-- The value of an endomorphism on the time. -/
theorem mulVec_single_zero {J : Matrix (Fin 4) (Fin 4) ℝ} {v : Fin 3 → ℝ} {r : ℝ}
    (hv : ∀ k : Fin 3, J k.succ 0 = r * v k) :
    J *ᵥ Pi.single 0 1 = J 0 0 • Pi.single 0 1 + r • vecCons 0 v := by
  ext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp
  · simp [hv]

/-- **In the collars of a cobordism** the almost complex structure, brought to the vector field of
the end, has a self-dual part. -/
theorem selfDualEnd_smul_add_timeTo_ne_zero {g : Matrix (Fin 3) (Fin 3) ℝ}
    {J : Matrix (Fin 4) (Fin 4) ℝ} (hG : (productGram g).PosDef) (hJ : J * J = -1)
    (hp : IsPositive J) {v : Fin 3 → ℝ} {r : ℝ} (hr : 0 < r)
    (hv : ∀ k : Fin 3, J k.succ 0 = r * v k) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    selfDualEnd (productGram g) ((1 - s) • J + s • timeTo v) ≠ 0 := by
  set G := productGram g
  have hsG : Gᵀ = G := isHermitian_iff_isSymm.1 hG.1
  have hpos {x : Fin 4 → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ G *ᵥ x := by
    simpa using hG.dotProduct_mulVec_pos hx
  have hnn (x : Fin 4 → ℝ) : 0 ≤ x ⬝ᵥ G *ᵥ x := by
    simpa using hG.posSemidef.dotProduct_mulVec_nonneg x
  have hsym (x y : Fin 4 → ℝ) : x ⬝ᵥ G *ᵥ y = y ⬝ᵥ G *ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsG, dotProduct_comm]
  have hJJ (x : Fin 4 → ℝ) : J *ᵥ (J *ᵥ x) = -x := by
    rw [mulVec_mulVec, hJ, neg_mulVec, one_mulVec]
  set e : Fin 4 → ℝ := Pi.single 0 1 with he
  set u : Fin 4 → ℝ := vecCons 0 v with hu
  have hT (x : Fin 4 → ℝ) : timeTo v *ᵥ x = x 0 • u := by
    rw [timeTo, vecMulVec_mulVec, single_one_dotProduct]
    simp [hu]
  have hGe (x : Fin 4 → ℝ) : e ⬝ᵥ G *ᵥ x = x 0 := by
    rw [he, single_one_dotProduct, mulVec, dotProduct, Fin.sum_univ_succ]
    simp [G, productGram]
  have hJe : J *ᵥ e = J 0 0 • e + r • u := mulVec_single_zero hv
  have he0 : e ≠ 0 := by simp [he]
  have heu : e ⬝ᵥ G *ᵥ u = 0 := hGe u
  obtain rfl | hs1 := hs1.eq_or_lt
  · rw [sub_self, zero_smul, zero_add, one_smul]
    have h1 : timeTo v = vecMulVec u (G *ᵥ e) := by
      have h2 : G *ᵥ e = e := by
        rw [he, mulVec_single_one]
        ext k
        refine Fin.cases ?_ (fun k => ?_) k <;> simp [G, productGram]
      rw [h2]
      rfl
    intro h2
    have h3 := selfDualEnd_vecMulVec_mulVec hG heu
    rw [← h1, h2, zero_mulVec, eq_comm, smul_eq_zero, hGe, he, Pi.single_eq_same] at h3
    have h4 := hJJ e
    rw [hJe, h3.resolve_left one_ne_zero, smul_zero, add_zero, mulVec_smul, hJe,
      h3.resolve_left one_ne_zero, smul_zero, add_zero, smul_smul] at h4
    have h5 := congrFun h4 0
    simp only [Pi.smul_apply, Pi.neg_apply, he, Pi.single_eq_same, smul_eq_mul, mul_one] at h5
    linarith [mul_self_nonneg (J 0 0)]
  set A := (1 - s) • J + s • timeTo v with hA
  have hAx (x : Fin 4 → ℝ) : A *ᵥ x = (1 - s) • (J *ᵥ x) + (s * x 0) • u := by
    rw [hA, add_mulVec, smul_mulVec, smul_mulVec, hT, smul_smul]
  have hω (x y : Fin 4 → ℝ) := dotProduct_sub_transpose_mulVec (G := G) (A := A) x y
  obtain ⟨c, hc, h1, h2⟩ := exists_dotProduct_eq_zero (e ᵥ* (G * A - (G * A)ᵀ))
    (e ᵥ* (G * A - (G * A)ᵀ) ᵥ* J)
  rw [← dotProduct_mulVec] at h1 h2
  rw [← dotProduct_mulVec] at h2
  refine selfDualEnd_ne_zero_of_det hG (hp c) rfl ?_
  rw [← he, h1, h2, zero_mul, zero_mul, sub_zero, add_zero]
  rw [hω, hAx, hAx] at h1 h2 ⊢
  rw [hω, hAx, hAx]
  simp only [hJJ, mulVec_add, mulVec_smul, mulVec_neg, dotProduct_add, dotProduct_smul,
    dotProduct_neg, smul_eq_mul, hGe] at h1 h2 ⊢
  have e0 : e 0 = 1 := by simp [he]
  have u0 : u 0 = 0 := by simp [hu]
  have hxe (x : Fin 4 → ℝ) : x ⬝ᵥ G *ᵥ e = x 0 := by rw [hsym, hGe]
  have hN (x : Fin 4 → ℝ) : x 0 ^ 2 ≤ x ⬝ᵥ G *ᵥ x := by
    have h3 := hnn (x - x 0 • e)
    simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hGe, hxe, Pi.sub_apply, Pi.smul_apply, e0] at h3
    linarith
  have hJeu : J *ᵥ e ⬝ᵥ G *ᵥ u = r * (u ⬝ᵥ G *ᵥ u) := by
    rw [hJe, add_dotProduct, smul_dotProduct, smul_dotProduct, heu]
    simp
  have hxJe (x : Fin 4 → ℝ) : x ⬝ᵥ G *ᵥ (J *ᵥ e) = J 0 0 * x 0 + r * (x ⬝ᵥ G *ᵥ u) := by
    rw [hJe, mulVec_add, mulVec_smul, mulVec_smul, dotProduct_add, dotProduct_smul,
      dotProduct_smul, hxe, smul_eq_mul, smul_eq_mul]
  have hn := hnn (J *ᵥ e)
  have hn' := hnn u
  have h3 := hN c
  have h4 := hN (J *ᵥ c)
  have h5 := hpos hc
  rw [hxJe] at h1 h2
  rw [hJeu]
  simp only [e0, u0] at h1 h2 ⊢
  generalize c ⬝ᵥ G *ᵥ c = N at *
  generalize J *ᵥ c ⬝ᵥ G *ᵥ J *ᵥ c = N' at *
  generalize c ⬝ᵥ G *ᵥ u = V at *
  generalize J *ᵥ c ⬝ᵥ G *ᵥ u = W at *
  generalize u ⬝ᵥ G *ᵥ u = m at *
  generalize J *ᵥ e ⬝ᵥ G *ᵥ J *ᵥ e = n at *
  generalize (J *ᵥ c) 0 = Y at *
  generalize c 0 = X at *
  have hK : 0 < (1 - s) * r + s := by nlinarith [mul_pos (sub_pos.2 hs1) hr]
  have h6 : ((1 - s) * r + s) * (Y * V - X * W) = (1 - s) * (X ^ 2 + Y ^ 2) := by
    linear_combination (-Y) * h1 + X * h2
  have ht : 0 < 1 - s := sub_pos.2 hs1
  refine mul_pos_of_neg_of_neg ?_ ?_
  · linarith [mul_nonneg hs (mul_nonneg hr.le hn'), mul_nonneg ht.le hn]
  · by_contra! h
    have h7 := mul_nonneg hK.le h
    have h8 := mul_nonneg (mul_nonneg hs ht.le) (sub_nonneg.2 (add_le_add h3 h4))
    have h9 := mul_pos (mul_pos ht ht) (mul_pos hr (add_pos_of_pos_of_nonneg h5
      ((sq_nonneg Y).trans h4)))
    have h10 := congrArg (s * ·) h6
    linarith

end SingularInstanton
