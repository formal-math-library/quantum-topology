/-
Metrics which are stretched along a unit vector field.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IsometryLength
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.IsometryMatrix

/-!
# Metrics which are stretched along a unit vector field

Let `ν` be a unit vector field on a Riemannian manifold.  The metric is changed by a factor in the
direction of `ν` and kept on its orthogonal complement.

## Main definition

* `FurtherProofs.InstantonKnot.stretchMatrix`: the matrix of such a change of an inner product.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.exists_isSmoothFamily_stretchMatrix`: the metrics, for
  any smooth family of factors.
* `FurtherProofs.InstantonKnot.MetricFrame.IsIsometry.stretch_stretchMatrix`: an isometry which
  carries the vector fields to each other is an isometry for the new metrics.
-/

open scoped Manifold ContDiff Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {n : ℕ} {ν : Fin n → ℝ} {r : ℝ}

/-- The matrix which multiplies the unit vector `ν` by `r` and keeps the vectors orthogonal to
it. -/
def stretchMatrix (ν : Fin n → ℝ) (r : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + (r - 1) • Matrix.vecMulVec ν ν

/-- The matrix in another orthonormal basis. -/
theorem mul_stretchMatrix_mul_transpose {R : Matrix (Fin n) (Fin n) ℝ} (hR : R * Rᵀ = 1) :
    R * stretchMatrix ν r * Rᵀ = stretchMatrix (R *ᵥ ν) r := by
  rw [stretchMatrix, stretchMatrix, mul_add, add_mul, mul_one, hR, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

theorem transpose_stretchMatrix : (stretchMatrix ν r)ᵀ = stretchMatrix ν r := by
  rw [stretchMatrix, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_vecMulVec,
    Matrix.transpose_one]

/-- The matrix for a vector of the basis. -/
theorem stretchMatrix_single (i : Fin n) (r : ℝ) :
    stretchMatrix (Pi.single i 1) r = Matrix.diagonal (Function.update 1 i r) := by
  ext j k
  by_cases hj : j = i <;> by_cases hk : j = k <;>
    simp_all [stretchMatrix, Matrix.vecMulVec_apply, Pi.single_apply]

variable (hν : ν ⬝ᵥ ν = 1)
include hν

theorem det_stretchMatrix (r : ℝ) : (stretchMatrix ν r).det = r := by
  have h := Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Unit) ((r - 1) • ν) ν
  rw [← Matrix.vecMulVec_eq, Matrix.smul_vecMulVec, dotProduct_smul, hν] at h
  exact h.trans (by simp)

theorem stretchMatrix_mul_stretchMatrix (r s : ℝ) :
    stretchMatrix ν r * stretchMatrix ν s = stretchMatrix ν (r * s) := by
  have h : Matrix.vecMulVec ν ν * Matrix.vecMulVec ν ν = Matrix.vecMulVec ν ν := by
    rw [Matrix.vecMulVec_mul_vecMulVec, hν, one_smul]
  simp only [stretchMatrix, mul_add, add_mul, mul_one, one_mul, Matrix.smul_mul, Matrix.mul_smul, h,
    smul_smul]
  module

theorem posDef_stretchMatrix (hr : 0 < r) : (stretchMatrix ν r).PosDef := by
  have h := Matrix.PosDef.conjTranspose_mul_self (stretchMatrix ν √r)
    (Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2
      (by rw [det_stretchMatrix hν]; exact (Real.sqrt_pos.2 hr).ne'.isUnit)))
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial, transpose_stretchMatrix,
    stretchMatrix_mul_stretchMatrix hν, Real.mul_self_sqrt hr.le] at h

omit hν

namespace MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M n} {V : (x : M) → TangentSpace I x}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- **The metrics which are stretched along a unit vector field**, for a smooth family of
factors. -/
theorem exists_isSmoothFamily_stretchMatrix
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ fun x => (⟨x, V x⟩ : TangentBundle I M))
    (hV1 : ∀ x, ∑ i, T.coeff i x (V x) ^ 2 = 1) {v : Λ × M → ℝ}
    (hv : ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, ℝ) ∞ v) (hv0 : ∀ z, 0 < v z) :
    ∃ G : Λ → T.Stretch, IsSmoothFamily G ∧
      ∀ l x, (G l).toFun x = stretchMatrix (fun i => T.coeff i x (V x)) (v (l, x)) := by
  have h1 (k : T.Index) (i j : Fin n) : ContMDiffOn (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : Λ × M => (T.turn k z.2 * stretchMatrix (fun i => T.coeff i z.2 (V z.2)) (v z) *
        (T.turn k z.2)ᵀ) i j) (univ ×ˢ T.source k) := by
    have h2 (i : Fin n) : ContMDiffOn (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun z : Λ × M => (T.isLocalFrameOn k).coeff i z.2 (V z.2)) (univ ×ˢ T.source k) :=
      ContMDiffOn.comp (g := fun x => (T.isLocalFrameOn k).coeff i x (V x)) (fun x hx =>
        (contMDiffAt_coeff (T.isLocalFrameOn k) (T.isOpen_source k) hx (hV x)
          i).contMDiffWithinAt) contMDiffOn_snd fun z hz => hz.2
    refine ((contMDiffOn_const (c := (1 : Matrix (Fin n) (Fin n) ℝ) i j)).add
      ((hv.contMDiffOn.sub (contMDiffOn_const (c := (1 : ℝ)))).mul ((h2 i).mul (h2 j)))).congr
        fun z hz => ?_
    rw [mul_stretchMatrix_mul_transpose (T.turn_mul_transpose k z.2)]
    simp only [Pi.add_apply, Pi.mul_apply, T.coeff_gauge hz.2]
    rfl
  refine ⟨fun l => ⟨fun x => stretchMatrix (fun i => T.coeff i x (V x)) (v (l, x)), fun x => ?_,
    fun k i j => ?_⟩, h1, fun l x => rfl⟩
  · rw [det_stretchMatrix (by simpa [dotProduct, ← sq] using hV1 x)]
    exact hv0 _
  · exact (h1 k i j).comp (contMDiffOn_const.prodMk contMDiffOn_id) fun x hx => ⟨mem_univ l, hx⟩

/-- **An isometry which carries the vector fields to each other** is an isometry for the metrics
which are stretched along them. -/
theorem IsIsometry.stretch_stretchMatrix {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] {T' : MetricFrame I' N n}
    {j : OpenPartialHomeomorph N M} (h : T'.IsIsometry T j) {V' : (x : N) → TangentSpace I' x}
    (hV : ∀ x ∈ j.source, mfderiv I' I j x (V' x) = V (j x)) {G : T.Stretch} {G' : T'.Stretch}
    {r : N → ℝ} (hG : ∀ x ∈ j.source,
      G.toFun (j x) = stretchMatrix (fun i => T.coeff i (j x) (V (j x))) (r x))
    (hG' : ∀ x ∈ j.source, G'.toFun x = stretchMatrix (fun i => T'.coeff i x (V' x)) (r x)) :
    (T'.stretch G').IsIsometry (T.stretch G) j where
  contMDiffOn := h.contMDiffOn
  contMDiffOn_symm := h.contMDiffOn_symm
  exists_turn x hx := by
    obtain ⟨R, hR, h1⟩ := h.exists_turn x hx
    have hR1 : R * Rᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 (Matrix.mem_specialOrthogonalGroup_iff.1 hR).1
    have h2 : T'.derivMatrix T j x = R := T.eq_of_sum_smul_frame_eq fun i =>
      (mfderiv_frame_eq_sum T' T j x i).symm.trans (h1 i)
    have h3 : R *ᵥ (fun i => T.coeff i (j x) (V (j x))) = fun i => T'.coeff i x (V' x) := by
      rw [← hV x hx, show (fun i => T.coeff i (j x) (mfderiv I' I j x (V' x))) = _ from
        funext (coeff_mfderiv_eq h1 (V' x)), ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hR1,
        Matrix.one_mulVec]
    refine ⟨R, hR, mfderiv_stretch_eq_iff.2 ?_⟩
    rw [h2, hG x hx, hG' x hx, ← h3, ← mul_stretchMatrix_mul_transpose hR1, Matrix.mul_assoc,
      transpose_mul_of_mem hR, mul_one]

end MetricFrame

end FurtherProofs.InstantonKnot
