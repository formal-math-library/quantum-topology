/-
Rotations in the polar decomposition of matrices.
-/
import Canon.Lemmas.SymmetryType.OrthogonalGroup
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Matrix.Order
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Polar decomposition

A real matrix with positive determinant is the product of a rotation and a positive definite matrix.
Both are unique and depend smoothly on the matrix.

## Main definition

* `FurtherProofs.InstantonKnot.rotationPart A`: the rotation.

## Main results

* `FurtherProofs.InstantonKnot.rotationPart_eq`: uniqueness.
* `FurtherProofs.InstantonKnot.contMDiffAt_rotationPart`: smoothness.
-/

open scoped Matrix Topology ContDiff MatrixOrder Manifold
open Matrix Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {n : ℕ} {A R S : Matrix (Fin n) (Fin n) ℝ}

/-- **Polar decomposition.** -/
private theorem exists_posDef (hA : 0 < A.det) :
    ∃ R ∈ specialOrthogonalGroup (Fin n) ℝ, (Rᵀ * A).PosDef := by
  have hS : (Aᵀ * A).PosSemidef := posSemidef_conjTranspose_mul_self A
  set P := CFC.sqrt (Aᵀ * A) with hPdef
  have hP : P * P = Aᵀ * A := CFC.sqrt_mul_sqrt_self _ hS.nonneg
  have hP' : P.PosSemidef := (CFC.sqrt_nonneg (Aᵀ * A)).posSemidef
  have hd : P.det * P.det = A.det * A.det := by rw [← det_mul, hP, det_mul, det_transpose]
  have hd' : P.det = A.det :=
    (mul_self_inj_of_nonneg hP'.det_nonneg hA.le).1 hd
  have hu : IsUnit P.det := (hd' ▸ hA).ne'.isUnit
  have hPt : Pᵀ = P := hP'.1
  have h1 : (A * P⁻¹)ᵀ * A = P := by
    rw [transpose_mul, transpose_nonsing_inv, hPt, mul_assoc, ← hP,
      nonsing_inv_mul_cancel_left _ _ hu]
  refine ⟨A * P⁻¹, mem_specialOrthogonalGroup_iff.2 ⟨(mem_orthogonalGroup_iff' _ _).2 ?_, ?_⟩, ?_⟩
  · show (A * P⁻¹)ᵀ * (A * P⁻¹) = 1
    rw [← mul_assoc, h1, mul_nonsing_inv _ hu]
  · rw [det_mul, det_nonsing_inv, hd', Ring.inverse_eq_inv', mul_inv_cancel₀ hA.ne']
  · rw [h1]
    exact hP'.posDef_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hu)

private theorem transpose_mul_self (hR : R ∈ specialOrthogonalGroup (Fin n) ℝ) : Rᵀ * R = 1 :=
  (mem_orthogonalGroup_iff' _ _).1 (mem_specialOrthogonalGroup_iff.1 hR).1

private theorem self_mul_transpose (hR : R ∈ specialOrthogonalGroup (Fin n) ℝ) : R * Rᵀ = 1 :=
  (mem_orthogonalGroup_iff _ _).1 (mem_specialOrthogonalGroup_iff.1 hR).1

/-- The square of the second factor. -/
private theorem mul_self_eq (hR : R ∈ specialOrthogonalGroup (Fin n) ℝ)
    (h : (Rᵀ * A).PosSemidef) : (Rᵀ * A) * (Rᵀ * A) = Aᵀ * A := by
  have h1 : (Rᵀ * A)ᵀ = Rᵀ * A := h.1
  nth_rw 1 [← h1]
  rw [transpose_mul, transpose_transpose, mul_assoc, ← mul_assoc R, self_mul_transpose hR, one_mul]

/-- The rotation is unique. -/
private theorem eq_of_posSemidef (hA : A.det ≠ 0) (hR : R ∈ specialOrthogonalGroup (Fin n) ℝ)
    (hS : S ∈ specialOrthogonalGroup (Fin n) ℝ) (h : (Rᵀ * A).PosSemidef)
    (h' : (Sᵀ * A).PosSemidef) : R = S := by
  have h1 : Rᵀ * A = Sᵀ * A := by
    rw [← CFC.sqrt_unique (mul_self_eq hR h) h.nonneg,
      CFC.sqrt_unique (mul_self_eq hS h') h'.nonneg]
  have h2 := congrArg (· * A⁻¹) h1
  simp only [mul_assoc, mul_nonsing_inv _ hA.isUnit, mul_one] at h2
  exact transpose_injective h2

/-- **The rotation** in the polar decomposition of a matrix with positive determinant. -/
def rotationPart (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  if h : 0 < A.det then (exists_posDef h).choose else 1

theorem rotationPart_mem (A : Matrix (Fin n) (Fin n) ℝ) :
    rotationPart A ∈ specialOrthogonalGroup (Fin n) ℝ := by
  rw [rotationPart]
  split_ifs with h
  · exact (exists_posDef h).choose_spec.1
  · exact one_mem _

theorem posDef_transpose_rotationPart_mul (hA : 0 < A.det) : ((rotationPart A)ᵀ * A).PosDef := by
  rw [rotationPart, dif_pos hA]
  exact (exists_posDef hA).choose_spec.2

/-- **The rotation is unique.** -/
theorem rotationPart_eq (hR : R ∈ specialOrthogonalGroup (Fin n) ℝ) (h : (Rᵀ * A).PosDef) :
    rotationPart A = R := by
  have hA : 0 < A.det := by
    have h1 := h.det_pos
    rwa [det_mul, det_transpose, (mem_specialOrthogonalGroup_iff.1 hR).2, one_mul] at h1
  exact eq_of_posSemidef hA.ne' (rotationPart_mem A) hR
    (posDef_transpose_rotationPart_mul hA).posSemidef h.posSemidef

theorem rotationPart_eq_one (hA : A.PosDef) : rotationPart A = 1 :=
  rotationPart_eq (one_mem _) (by rwa [transpose_one, one_mul])

/-- The rotation in other orthonormal bases. -/
theorem rotationPart_mul_mul (hA : 0 < A.det) (hR : R ∈ specialOrthogonalGroup (Fin n) ℝ)
    (hS : S ∈ specialOrthogonalGroup (Fin n) ℝ) :
    rotationPart (R * A * S) = R * rotationPart A * S := by
  refine rotationPart_eq (mul_mem (mul_mem hR (rotationPart_mem A)) hS) ?_
  have h1 : (R * rotationPart A * S)ᵀ * (R * A * S) = Sᵀ * ((rotationPart A)ᵀ * A) * S := by
    rw [transpose_mul, transpose_mul]
    calc Sᵀ * ((rotationPart A)ᵀ * Rᵀ) * (R * A * S)
        = Sᵀ * (rotationPart A)ᵀ * (Rᵀ * R) * A * S := by simp only [mul_assoc]
      _ = _ := by rw [transpose_mul_self hR, mul_one, mul_assoc Sᵀ]
  rw [h1]
  refine (posDef_transpose_rotationPart_mul hA).conjTranspose_mul_mul_same ?_
  intro v w hvw
  have h2 := congrArg (Sᵀ *ᵥ ·) hvw
  simp only [mulVec_mulVec, transpose_mul_self hS, one_mulVec] at h2
  exact h2

private theorem isClosed_posSemidef :
    IsClosed {P : Matrix (Fin n) (Fin n) ℝ | P.PosSemidef} := by
  have h1 : {P : Matrix (Fin n) (Fin n) ℝ | P.PosSemidef} =
      {P | Pᵀ = P} ∩ ⋂ v : Fin n → ℝ, {P | 0 ≤ v ⬝ᵥ P *ᵥ v} := by
    ext P
    simp [posSemidef_iff_dotProduct_mulVec, IsHermitian]
  rw [h1]
  exact (isClosed_eq continuous_id.matrix_transpose continuous_id).inter
    (isClosed_iInter fun v => isClosed_le continuous_const
      (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)))

/-- The rotation depends continuously on the matrix. -/
private theorem continuousAt_rotationPart (hA : 0 < A.det) : ContinuousAt rotationPart A := by
  have := compactSpace_specialOrthogonalGroup n
  refine (isCompact_iff_compactSpace (s := (specialOrthogonalGroup (Fin n) ℝ :
    Set (Matrix (Fin n) (Fin n) ℝ))).2 this).tendsto_nhds_of_unique_mapClusterPt
      (.of_forall rotationPart_mem) fun R hR h => ?_
  obtain ⟨U, hU, h1⟩ := mapClusterPt_iff_ultrafilter.1 h
  refine eq_of_posSemidef hA.ne' hR (rotationPart_mem A) ?_
    (posDef_transpose_rotationPart_mul hA).posSemidef
  have h2 : Tendsto (fun B => (rotationPart B)ᵀ * B) U (𝓝 (Rᵀ * A)) :=
    ((continuous_id.matrix_transpose.tendsto R).comp h1).mul hU
  refine isClosed_posSemidef.mem_of_tendsto h2 ?_
  filter_upwards [hU (continuous_id.matrix_det.continuousAt.eventually (lt_mem_nhds hA))] with B hB
    using (posDef_transpose_rotationPart_mul hB).posSemidef

/-- The derivative of the square at a positive definite matrix is injective. -/
private theorem eq_zero_of_mul_add_mul {P X : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (h : P * X + X * P = 0) : X = 0 := by
  have h1 := hP.posSemidef.conjTranspose_mul_mul_same X
  have h2 := hP.posSemidef.mul_mul_conjTranspose_same X
  have h3 : (Xᵀ * P * X).trace + (X * P * Xᵀ).trace = 0 := by
    rw [trace_mul_comm (X * P), ← trace_add, mul_assoc, ← mul_add, h, mul_zero, trace_zero]
  have h4 : (Xᵀ * P * X).trace = 0 :=
    ((add_eq_zero_iff_of_nonneg h1.trace_nonneg h2.trace_nonneg).1 h3).1
  have h5 : Xᵀ * P * X = 0 := h1.trace_eq_zero_iff.1 h4
  refine ext_of_mulVec_single fun i => ?_
  by_contra h6
  rw [zero_mulVec] at h6
  refine (hP.dotProduct_mulVec_pos h6).ne' ?_
  show (X *ᵥ Pi.single i 1) ⬝ᵥ P *ᵥ (X *ᵥ Pi.single i 1) = 0
  have h7 := congrArg (fun B => Pi.single i 1 ⬝ᵥ B *ᵥ Pi.single i 1) h5
  simp only [← mulVec_mulVec, zero_mulVec, dotProduct_zero] at h7
  rwa [dotProduct_mulVec, vecMul_transpose] at h7

open scoped Matrix.Norms.Operator in
/-- Near a matrix with positive determinant the rotation is a smooth function. -/
private theorem exists_contDiffAt (hA : 0 < A.det) :
    ∃ g : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ,
      ContDiffAt ℝ ∞ g A ∧ rotationPart =ᶠ[𝓝 A] g := by
  set P := (rotationPart A)ᵀ * A with hP
  have hP' := posDef_transpose_rotationPart_mul hA
  let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.mulLeft ℝ P + LinearMap.mulRight ℝ P
  have hL : Function.Injective L := (injective_iff_map_eq_zero L).2 fun X hX =>
    eq_zero_of_mul_add_mul hP' hX
  let e := (LinearEquiv.ofInjectiveEndo L hL).toContinuousLinearEquiv
  have h1 : ContDiffAt ℝ ∞ (fun B : Matrix (Fin n) (Fin n) ℝ => B * B) P :=
    contDiffAt_id.mul contDiffAt_id
  have h2 : HasFDerivAt (fun B : Matrix (Fin n) (Fin n) ℝ => B * B)
      (e : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ) P := by
    refine ((hasFDerivAt_id P).mul' (hasFDerivAt_id P)).congr_fderiv ?_
    ext X
    rfl
  have : CompleteSpace (Matrix (Fin n) (Fin n) ℝ) := FiniteDimensional.complete ℝ _
  set φ := h1.toOpenPartialHomeomorph _ h2 (by simp)
  have h3 : P * P = Aᵀ * A := mul_self_eq (rotationPart_mem A) hP'.posSemidef
  have h4 : ContDiffAt ℝ ∞ φ.symm (Aᵀ * A) := h3 ▸ h1.to_localInverse h2 (by simp)
  have h5 : ContDiffAt ℝ ∞ (fun B : Matrix (Fin n) (Fin n) ℝ => Bᵀ * B) A :=
    (transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toContinuousLinearEquiv.contDiff.contDiffAt.mul
      contDiffAt_id
  obtain ⟨u, hu⟩ : IsUnit P := hP'.isUnit
  have h6 : φ.symm (Aᵀ * A) = u := by
    rw [hu, ← h3]
    exact h1.localInverse_apply_image h2 (by simp)
  refine ⟨fun B => B * Ring.inverse (φ.symm (Bᵀ * B)), contDiffAt_id.mul (ContDiffAt.comp A
    (g := Ring.inverse) (h6 ▸ contDiffAt_ringInverse ℝ u) (ContDiffAt.comp A (f := fun B => Bᵀ * B)
      h4 h5)), ?_⟩
  have h7 : ContinuousAt (fun B => (rotationPart B)ᵀ * B) A :=
    (continuous_id.matrix_transpose.continuousAt.comp (continuousAt_rotationPart hA)).mul
      continuousAt_id
  filter_upwards [h7.eventually (φ.open_source.mem_nhds
    (h1.mem_toOpenPartialHomeomorph_source h2 (by simp))),
    continuous_id.matrix_det.continuousAt.eventually (lt_mem_nhds hA)] with B hB hB'
  have h8 := posDef_transpose_rotationPart_mul (A := B) hB'
  have h9 : φ.symm (Bᵀ * B) = (rotationPart B)ᵀ * B := by
    rw [← mul_self_eq (rotationPart_mem B) h8.posSemidef]
    exact φ.left_inv hB
  rw [h9]
  nth_rw 2 [← one_mul B]
  rw [← self_mul_transpose (rotationPart_mem B), mul_assoc (rotationPart B), mul_assoc,
    Ring.mul_inverse_cancel _ h8.isUnit, mul_one]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

open scoped Matrix.Norms.Operator in
/-- **The rotation depends smoothly on the matrix.** -/
theorem contMDiffAt_rotationPart {f : M → Matrix (Fin n) (Fin n) ℝ} {x : M}
    (hf : ∀ i j, ContMDiffAt I 𝓘(ℝ) ∞ (fun y => f y i j) x) (h0 : 0 < (f x).det) (i j : Fin n) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y => rotationPart (f y) i j) x := by
  obtain ⟨g, hg, hg'⟩ := exists_contDiffAt h0
  let F (y : M) : Fin n → Fin n → ℝ := f y
  have h1 : ContMDiffAt I 𝓘(ℝ, Fin n → Fin n → ℝ) ∞ F x :=
    contMDiffAt_pi_space.2 fun i => contMDiffAt_pi_space.2 (hf i)
  let L : (Fin n → Fin n → ℝ) ≃L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    (ofLinearEquiv ℝ).toContinuousLinearEquiv
  have h2 : ContDiffAt ℝ ∞ (fun B => g (L B) i j) (F x) :=
    (entryLinearMap ℝ ℝ i j).toContinuousLinearMap.contDiff.contDiffAt.comp _
      (ContDiffAt.comp (F x) (g := g) hg L.contDiff.contDiffAt)
  refine (h2.comp_contMDiffAt h1).congr_of_eventuallyEq ?_
  filter_upwards [h1.continuousAt.eventually hg'] with y hy
  exact congrFun (congrFun hy i) j

end FurtherProofs.InstantonKnot
