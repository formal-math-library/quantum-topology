/-
The deformation of the positive frames of a Riemannian manifold to the orthonormal ones that
commutes with rotations.
-/
import Canon.Lemmas.Manifold.FrameOrthonormalization
import Canon.Lemmas.Matrix.SmoothSqrt
import Canon.Lemmas.FurtherNotions.SpinReduction.FrameAction
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Orthonormal frames by polar decomposition

Let `M` be an oriented manifold with a continuous Riemannian metric.  A positive frame `p` with Gram
matrix `G` becomes orthonormal when it is multiplied from the right by the inverse of the positive
square root of `G`.  On the way there, along a segment of matrices, it remains a frame.  Unlike the
Gram–Schmidt process, this deformation commutes with the right action of the rotations on frames.

## Main definitions

* `FurtherNotions.SpinReduction.invSqrt G`: the inverse of the positive square root of `G`.

## Main statements

* `FurtherNotions.SpinReduction.exists_equivariant_deformation`: the deformation.
-/

open scoped Manifold ContDiff Matrix MatrixOrder
open Manifold Module Bundle

noncomputable section

namespace FurtherNotions.SpinReduction

section Matrix

variable {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}

/-- The inverse of the positive square root of a positive definite matrix. -/
def invSqrt (G : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ := (CFC.sqrt G)⁻¹

/-- The positive square root of a positive definite matrix is positive definite. -/
theorem posDef_sqrt (hG : G.PosDef) : (CFC.sqrt G).PosDef :=
  Matrix.isStrictlyPositive_iff_posDef.1 hG.isStrictlyPositive.sqrt

/-- The inverse of the positive square root is positive definite. -/
theorem posDef_invSqrt (hG : G.PosDef) : (invSqrt G).PosDef := (posDef_sqrt hG).inv

/-- The inverse of the positive square root of the identity matrix is the identity matrix. -/
theorem invSqrt_one : invSqrt (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  rw [invSqrt, CFC.sqrt_unique (one_mul 1) Matrix.PosDef.one.posSemidef.nonneg, inv_one]

/-- The inverse of the positive square root makes the matrix the identity. -/
theorem invSqrt_mul_mul (hG : G.PosDef) : invSqrt G * G * invSqrt G = 1 := by
  have hu : IsUnit (CFC.sqrt G).det := (posDef_sqrt hG).det_pos.ne'.isUnit
  nth_rw 2 [← CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg]
  rw [invSqrt, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul,
    Matrix.mul_nonsing_inv _ hu]

/-- The inverse of the positive square root of a matrix in turned coordinates. -/
theorem invSqrt_conj (hG : G.PosDef) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    invSqrt (Aᵀ * G * A) = Aᵀ * invSqrt G * A := by
  have h1 : Aᵀ * A = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 hA
  have h2 : A * Aᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 hA
  have h3 : CFC.sqrt (Aᵀ * G * A) = Aᵀ * CFC.sqrt G * A := by
    refine CFC.sqrt_unique ?_ ?_
    · calc Aᵀ * CFC.sqrt G * A * (Aᵀ * CFC.sqrt G * A)
          = Aᵀ * (CFC.sqrt G * (A * Aᵀ) * CFC.sqrt G) * A := by simp only [Matrix.mul_assoc]
        _ = Aᵀ * G * A := by rw [h2, mul_one, CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg]
    · simpa using ((posDef_sqrt hG).posSemidef.conjTranspose_mul_mul_same A).nonneg
  rw [invSqrt, h3, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv h2,
    Matrix.inv_eq_right_inv h1, ← Matrix.mul_assoc, invSqrt]

/-- The inverse of the positive square root depends continuously on a positive definite matrix. -/
theorem continuousOn_invSqrt :
    ContinuousOn (invSqrt : Matrix (Fin n) (Fin n) ℝ → _) {G | G.PosDef} := by
  obtain ⟨P, hP, h⟩ := Matrix.exists_contMDiffOn_sqrt (I := 𝓘(ℝ, Fin n → Fin n → ℝ))
    (s := {G : Fin n → Fin n → ℝ | (Matrix.of G).PosDef}) (G := Matrix.of)
    (fun i j => (contDiff_apply_apply ℝ ℝ i j).contMDiff.contMDiffOn)
    fun x hx => hx
  have h1 : ContinuousOn P {G | (Matrix.of G).PosDef} :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => (hP i j).continuousOn
  have h2 : ContinuousOn (CFC.sqrt : Matrix (Fin n) (Fin n) ℝ → _) {G | G.PosDef} :=
    h1.congr fun G hG => CFC.sqrt_unique (h G hG).2 (h G hG).1.posSemidef.nonneg
  refine fun G hG => (continuousAt_matrix_inv _ ?_).comp_continuousWithinAt (h2 G hG)
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ (posDef_sqrt hG).det_pos.ne'

end Matrix

section Frames

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {o : Orientation I M}

open OrientedFrameBundle

variable [RiemannianBundle (fun x : M => TangentSpace I x)]

/-- The Gram matrix of a frame. -/
def frameGram (p : OrientedFrameBundle o) : Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ :=
  Matrix.gram ℝ (vec p)

/-- The Gram matrix of a frame is positive definite. -/
theorem posDef_frameGram (p : OrientedFrameBundle o) : (frameGram p).PosDef := by
  obtain ⟨b, -, hv⟩ := exists_basis_coe_eq_vec p
  exact Matrix.posDef_gram_of_linearIndependent (hv ▸ b.linearIndependent)

/-- The Gram matrix of the frame `p · A`. -/
theorem frameGram_frameOfMatrix (p : OrientedFrameBundle o)
    (A : ↥(Matrix.DetPos (Fin (finrank ℝ E)))) :
    frameGram (frameOfMatrix p A) = A.1ᵀ * frameGram p * A.1 := by
  ext i j
  change inner ℝ (∑ k, A.1 k i • vec p k) (∑ l, A.1 l j • vec p l) = _
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Matrix.mul_apply,
    Matrix.transpose_apply, frameGram, Matrix.gram_apply]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- The matrix on the segment from `1` to the inverse square root of the Gram matrix of a frame. -/
def segmentMatrix (p : OrientedFrameBundle o) (t : unitInterval) :
    ↥(Matrix.DetPos (Fin (finrank ℝ E))) :=
  ⟨(1 - (t : ℝ)) • 1 + (t : ℝ) • invSqrt (frameGram p), by
    have h := posDef_invSqrt (posDef_frameGram p)
    have h1 : ((1 - (t : ℝ)) • 1 + (t : ℝ) • invSqrt (frameGram p)).PosDef := by
      rcases t.2.2.eq_or_lt with ht | ht
      · rwa [ht, sub_self, zero_smul, zero_add, one_smul]
      · exact (Matrix.PosDef.one.smul (sub_pos.2 ht)).add_posSemidef (h.posSemidef.smul t.2.1)
    exact h1.det_pos⟩

/-- The matrix on the segment for a turned frame. -/
theorem mul_segmentMatrix_frameOfMatrix (p : OrientedFrameBundle o)
    (A : ↥(Matrix.DetPos (Fin (finrank ℝ E))))
    (hA : A.1 ∈ Matrix.orthogonalGroup (Fin (finrank ℝ E)) ℝ) (t : unitInterval) :
    A * segmentMatrix (frameOfMatrix p A) t = segmentMatrix p t * A := by
  have h : A.1 * A.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ ℝ).1 hA
  refine Subtype.ext ?_
  change A.1 * ((1 - (t : ℝ)) • 1 + (t : ℝ) • invSqrt (frameGram (frameOfMatrix p A))) =
    ((1 - (t : ℝ)) • 1 + (t : ℝ) • invSqrt (frameGram p)) * A.1
  rw [frameGram_frameOfMatrix, invSqrt_conj (posDef_frameGram p) hA, mul_add, add_mul,
    mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_one, one_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc A.1, h, one_mul]

variable [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- The Gram matrix depends continuously on the frame. -/
theorem continuous_frameGram : Continuous (frameGram : OrientedFrameBundle o → _) := by
  have h : ∀ i, Continuous fun p : OrientedFrameBundle o =>
      (⟨p.1.1, vec p i⟩ : TangentBundle I M) := fun i =>
    ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)).congr
      fun p => (totalSpaceMk_vec p i).symm
  exact continuous_matrix fun i j => (h i).inner_bundle (h j)

variable (o) in
/-- The deformation of the positive frames of a Riemannian manifold onto the orthonormal ones, over
the manifold, that commutes with the right action of the orthogonal matrices on frames.  The
orthonormal frames do not move. -/
theorem exists_equivariant_deformation :
    ∃ D : C(OrientedFrameBundle o × unitInterval, OrientedFrameBundle o),
      (∀ p, D (p, 0) = p) ∧ (∀ p t, (D (p, t)).1.1 = p.1.1) ∧
      (∀ p, Orthonormal ℝ (vec (D (p, 1)))) ∧
      (∀ p, Orthonormal ℝ (vec p) → ∀ t, D (p, t) = p) ∧
      ∀ A : ↥(Matrix.DetPos (Fin (finrank ℝ E))),
        A.1 ∈ Matrix.orthogonalGroup (Fin (finrank ℝ E)) ℝ →
          ∀ p t, D (frameOfMatrix p A, t) = frameOfMatrix (D (p, t)) A := by
  have hc : Continuous fun q : OrientedFrameBundle o × unitInterval => segmentMatrix q.1 q.2 := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun p : OrientedFrameBundle o => invSqrt (frameGram p) :=
      continuousOn_invSqrt.comp_continuous continuous_frameGram posDef_frameGram
    have h2 : Continuous fun q : OrientedFrameBundle o × unitInterval => (q.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.sub h2).smul continuous_const).add (h2.smul (h1.comp continuous_fst))
  refine ⟨⟨fun q => frameOfMatrix q.1 (segmentMatrix q.1 q.2),
    continuous_frameOfMatrix.comp (continuous_fst.prodMk hc)⟩, fun p => ?_, fun p t => rfl,
    fun p => ?_, fun p hp t => ?_, fun A hA p t => ?_⟩
  · change frameOfMatrix p (segmentMatrix p 0) = p
    have h : segmentMatrix p 0 = 1 := Subtype.ext (by
      change (1 - ((0 : unitInterval) : ℝ)) • 1 + ((0 : unitInterval) : ℝ) • _ = 1
      simp)
    rw [h, frameOfMatrix_one]
  · have h : (segmentMatrix p 1).1 = invSqrt (frameGram p) := by
      change (1 - ((1 : unitInterval) : ℝ)) • 1 + ((1 : unitInterval) : ℝ) • _ = _
      simp
    have h1 : frameGram (frameOfMatrix p (segmentMatrix p 1)) = 1 := by
      have h2 := (posDef_invSqrt (posDef_frameGram p)).isHermitian.eq
      rw [frameGram_frameOfMatrix, h, ← Matrix.conjTranspose_eq_transpose_of_trivial, h2,
        invSqrt_mul_mul (posDef_frameGram p)]
    refine orthonormal_iff_ite.2 fun i j => (congrFun (congrFun h1 i) j).trans ?_
    rw [Matrix.one_apply]
  · change frameOfMatrix p (segmentMatrix p t) = p
    have h1 : frameGram p = 1 := by
      ext i j
      exact (orthonormal_iff_ite.1 hp i j).trans (Matrix.one_apply ..).symm
    have h : segmentMatrix p t = 1 := Subtype.ext (by
      change (1 - (t : ℝ)) • 1 + (t : ℝ) • invSqrt (frameGram p) = 1
      rw [h1, invSqrt_one, ← add_smul, sub_add_cancel, one_smul])
    rw [h, frameOfMatrix_one]
  · change frameOfMatrix (frameOfMatrix p A) (segmentMatrix (frameOfMatrix p A) t) =
      frameOfMatrix (frameOfMatrix p (segmentMatrix p t)) A
    rw [← frameOfMatrix_mul, ← frameOfMatrix_mul, mul_segmentMatrix_frameOfMatrix p A hA]

end Frames

end FurtherNotions.SpinReduction
