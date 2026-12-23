/-
Riemannian metrics given by positive definite matrices in frames.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LeviCivita
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Positive

/-!
# Metrics as matrices

Another Riemannian metric on a manifold with frames is given by its matrix on the dual frames.  The
rows of the square root of the matrix make the frames orthonormal.  So metrics can be glued with a
cut-off function: along an isometric piece the metric is prescribed.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricFrame.Stretch.ofGram`: the metric of a field of matrices.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.exists_isIsometry_stretch`: a metric which is that of
  another manifold where a cut-off function is one.
-/

open scoped Manifold ContDiff Topology Matrix MatrixOrder
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

/-- The square root of a positive definite matrix is positive definite. -/
theorem posDef_sqrt {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) : (CFC.sqrt P).PosDef :=
  Matrix.isStrictlyPositive_iff_posDef.1 hP.isStrictlyPositive.sqrt

/-- The square root of a turned matrix. -/
theorem sqrt_conj {R P : Matrix (Fin n) (Fin n) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) (hP : P.PosDef) :
    CFC.sqrt (R * P * Rᵀ) = R * CFC.sqrt P * Rᵀ := by
  have h1 := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  refine CFC.sqrt_unique ?_ ?_
  · calc R * CFC.sqrt P * Rᵀ * (R * CFC.sqrt P * Rᵀ)
        = R * (CFC.sqrt P * (Rᵀ * R) * CFC.sqrt P) * Rᵀ := by simp only [Matrix.mul_assoc]
      _ = R * P * Rᵀ := by rw [transpose_mul_of_mem hR, mul_one, h1]
  · simpa using ((posDef_sqrt hP).posSemidef.mul_mul_conjTranspose_same R).nonneg

omit [IsManifold I ∞ M] in
/-- The square root of a smooth field of positive definite matrices is smooth. -/
theorem contMDiffOn_sqrt {s : Set M} {P : M → Matrix (Fin n) (Fin n) ℝ}
    (hP : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => P x i j) s) (hpos : ∀ x ∈ s, (P x).PosDef)
    (i j : Fin n) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => CFC.sqrt (P x) i j) s := by
  obtain ⟨Q, hQ, h⟩ := Matrix.exists_contMDiffOn_sqrt hP hpos
  refine (hQ i j).congr fun x hx => ?_
  rw [CFC.sqrt_unique (h x hx).2 (h x hx).1.posSemidef.nonneg]

namespace MetricFrame

/-- The metric with given matrices on the dual frames. -/
def Stretch.ofGram (T : MetricFrame I M n) (P : M → Matrix (Fin n) (Fin n) ℝ)
    (hpos : ∀ x, (P x).PosDef) (hP : ∀ k i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun x => (T.turn k x * P x * (T.turn k x)ᵀ) i j) (T.source k)) : T.Stretch where
  toFun x := CFC.sqrt (P x)
  det_pos x := (posDef_sqrt (hpos x)).det_pos
  contMDiffOn k i j := by
    refine (contMDiffOn_sqrt (hP k) (fun x _ => ?_) i j).congr fun x _ => by
      rw [sqrt_conj (T.turn_mem k x) (hpos x)]
    have h := T.turn_mem k x
    simpa using (hpos x).mul_mul_conjTranspose_same (B := T.turn k x)
      (Matrix.vecMul_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one_right _ (transpose_mul_of_mem h)))

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {j : OpenPartialHomeomorph N M}

/-- **A metric which is prescribed along a piece.** -/
theorem exists_isIsometry_stretch (hj : T'.IsPositive T j) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (h0 : ∀ y, 0 ≤ φ y) (h1 : ∀ y, φ y ≤ 1)
    (hs : tsupport φ ⊆ j.target) :
    ∃ G : T.Stretch, (∀ y, (G.toFun y).PosDef ∧ (φ y = 0 → G.toFun y = 1)) ∧
      ∀ {s : Set N} (hs : IsOpen s), (∀ x ∈ j.source ∩ s, φ (j x) = 1) →
        T'.IsIsometry (T.stretch G) (j.restrOpen s hs) := by
  choose! B hB hframe using hj.exists_matrix
  let P : M → Matrix (Fin n) (Fin n) ℝ := fun y =>
    φ y • ((B (j.symm y))ᵀ * B (j.symm y)) + (1 - φ y) • 1
  have hP0 {y : M} (hy : φ y = 0) : P y = 1 := by simp only [P, hy, zero_smul, sub_zero, one_smul,
    zero_add]
  have hBB {y : M} (hy : y ∈ j.target) : ((B (j.symm y))ᵀ * B (j.symm y)).PosDef := by
    simpa using Matrix.PosDef.conjTranspose_mul_self (B (j.symm y))
      (Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2
        (hB _ (j.map_target hy)).ne'.isUnit))
  have hpos (y : M) : (P y).PosDef := by
    rcases (h0 y).eq_or_lt with h | h
    · rw [hP0 h.symm]
      exact Matrix.PosDef.one
    · exact ((hBB (hs (subset_tsupport φ h.ne'))).smul h).add_posSemidef
        (Matrix.PosSemidef.one.smul (sub_nonneg.2 (h1 y)))
  have hPs (k : T.Index) (i l : Fin n) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun y => (T.turn k y * P y * (T.turn k y)ᵀ) i l) (T.source k) := by
    intro y hk
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hk' := (T.isOpen_source k).mem_nhds hk
    by_cases hy : y ∈ tsupport φ
    · have hyt := hs hy
      have hm := T'.mem_source_index (j.symm y)
      set m := T'.index (j.symm y)
      have hO := ((j.isOpen_inter_preimage_symm (T'.isOpen_source m)).inter
        (T.isOpen_source k)).mem_nhds ⟨⟨hyt, hm⟩, hk⟩
      have h2 : (fun y => (T.turn k y * P y * (T.turn k y)ᵀ) i l) =ᶠ[𝓝 y] fun y =>
          φ y * (∑ p, T'.pushMatrix T j k m y p i * T'.pushMatrix T j k m y p l) +
            (1 - φ y) * (1 : Matrix (Fin n) (Fin n) ℝ) i l := by
        filter_upwards [hO] with z ⟨⟨hz, _⟩, hzk⟩
        have h3 : T'.pushMatrix T j k m z =
            T'.turn m (j.symm z) * B (j.symm z) * (T.turn k z)ᵀ := by
          obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = z :=
            ⟨j.symm z, j.map_target hz, j.right_inv hz⟩
          exact pushMatrix_eq m hzk fun q => by rw [push_apply _ hx, hframe x hx, j.left_inv hx]
        have h4 : (T'.pushMatrix T j k m z)ᵀ * T'.pushMatrix T j k m z =
            T.turn k z * ((B (j.symm z))ᵀ * B (j.symm z)) * (T.turn k z)ᵀ := by
          calc (T'.pushMatrix T j k m z)ᵀ * T'.pushMatrix T j k m z
              = T.turn k z * (B (j.symm z))ᵀ * ((T'.turn m (j.symm z))ᵀ * T'.turn m (j.symm z)) *
                  B (j.symm z) * (T.turn k z)ᵀ := by
                rw [h3]
                simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
            _ = _ := by
                rw [transpose_mul_of_mem (T'.turn_mem m _), mul_one]
                simp only [Matrix.mul_assoc]
        have h5 := congrFun (congrFun h4 i) l
        rw [Matrix.mul_apply] at h5
        simp only [Matrix.transpose_apply] at h5
        rw [h5]
        simp only [P, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
          turn_mul_transpose, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      refine ContMDiffAt.congr_of_eventuallyEq ?_ h2
      have h3 (p i : Fin n) := (contMDiffOn_pushMatrix hj.contMDiffOn
        hj.contMDiffOn_symm k m p i).contMDiffAt hO
      exact (hφ.contMDiffAt.mul (contMDiffAt_finsetSum fun p _ => (h3 p i).mul (h3 p l))).add
        ((contMDiffAt_const.sub hφ.contMDiffAt).mul contMDiffAt_const)
    · refine (contMDiffAt_const (c := (1 : Matrix (Fin n) (Fin n) ℝ) i l)).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hy] with z hz
      rw [hP0 (image_eq_zero_of_notMem_tsupport hz), mul_one, turn_mul_transpose]
  refine ⟨.ofGram T P hpos hPs, fun y => ⟨posDef_sqrt (hpos y), fun hy => ?_⟩, fun {s} hso h =>
    ⟨hj.contMDiffOn.mono inter_subset_left, hj.contMDiffOn_symm.mono inter_subset_left,
      fun x hx => ?_⟩⟩
  · show CFC.sqrt (P y) = 1
    rw [hP0 hy, CFC.sqrt_one]
  · have h2 : P (j x) = (B x)ᵀ * B x := by
      simp only [P, h x hx, j.left_inv hx.1, one_smul, sub_self, zero_smul, add_zero]
    have hG := posDef_sqrt (hpos (j x))
    have hu : IsUnit (CFC.sqrt (P (j x))).det := hG.det_pos.ne'.isUnit
    have hGT : (CFC.sqrt (P (j x)))ᵀ = CFC.sqrt (P (j x)) := by simpa using hG.isHermitian.eq
    have h3 : (B x * (CFC.sqrt (P (j x)))⁻¹)ᵀ * (B x * (CFC.sqrt (P (j x)))⁻¹) = 1 := by
      calc (B x * (CFC.sqrt (P (j x)))⁻¹)ᵀ * (B x * (CFC.sqrt (P (j x)))⁻¹)
          = (CFC.sqrt (P (j x)))⁻¹ * ((B x)ᵀ * B x) * (CFC.sqrt (P (j x)))⁻¹ := by
            rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hGT]
            simp only [Matrix.mul_assoc]
        _ = (CFC.sqrt (P (j x)))⁻¹ * (CFC.sqrt (P (j x)) * CFC.sqrt (P (j x))) *
              (CFC.sqrt (P (j x)))⁻¹ := by
            rw [CFC.sqrt_mul_sqrt_self _ (hpos (j x)).posSemidef.nonneg, h2]
        _ = 1 := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul, Matrix.mul_nonsing_inv _ hu]
    refine ⟨B x * (CFC.sqrt (P (j x)))⁻¹, Matrix.mem_specialOrthogonalGroup_iff.2
      ⟨(Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).2 h3, ?_⟩, fun i => ?_⟩
    · have h4 := congrArg Matrix.det h3
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h4
      refine (mul_self_eq_one_iff.1 h4).resolve_right fun h5 => ?_
      have h6 : 0 < (B x * (CFC.sqrt (P (j x)))⁻¹).det := by
        rw [Matrix.det_mul]
        exact mul_pos (hB x hx.1) hG.inv.det_pos
      linarith
    · refine (hframe x hx.1 i).trans ?_
      show _ = ∑ l, _ • ∑ q, CFC.sqrt (P (j x)) l q • T.frame q (j x)
      rw [← sum_mul_smul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, mul_one]

end MetricFrame

end FurtherProofs.InstantonKnot
