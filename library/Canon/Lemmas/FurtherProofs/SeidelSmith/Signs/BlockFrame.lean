/-
Frames of the mixed blocks of a matrix.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.FlatProduct
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.BlockPath
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.ClusterMatrices

/-!
# Frames of the mixed blocks

A projection of rank one divides the complex `2 × 2` matrices into blocks.  The two mixed blocks do
not have a frame that depends continuously on the projection, but they have one after two dimensions
are added.

## Main definitions and results

* `SeidelSmith.frameMatrix`: the matrices of trace zero with given complex coordinates.
* `SeidelSmith.blockFrame`, `SeidelSmith.exists_blockFrame`: the frame.
-/

open Matrix FurtherProofs.SeidelSmith Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open scoped ComplexOrder ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace SeidelSmith

/-- The matrices of trace zero by three complex coordinates. -/
def tracelessMatrix : (Fin 4 → ℂ) →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => !![w 2, w 0 - w 1 * Complex.I; w 0 + w 1 * Complex.I, -w 2]
      map_add' := fun v w => by
        ext i j
        fin_cases i <;> fin_cases j <;> simp <;> ring
      map_smul' := fun c v => by
        ext i j
        fin_cases i <;> fin_cases j <;> simp <;> ring }

/-- The matrices of trace zero whose square is `-η^2` times the sum of the squares of the three
coordinates; for imaginary coordinates they are self-adjoint for the metric that belongs to `P`. -/
def frameMatrix (η : ℝ) (P : Matrix (Fin 2) (Fin 2) ℂ) :
    (Fin 4 → ℂ) →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (posRoot (splitMetric 1 P))⁻¹ * ((Complex.I * η) • tracelessMatrix w) *
        posRoot (splitMetric 1 P)
      map_add' := fun v w => by
        rw [map_add, smul_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c v => by
        rw [map_smul, smul_comm, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }

variable {η : ℝ} {P : Matrix (Fin 2) (Fin 2) ℂ}

/-- The entries of the matrix. -/
theorem tracelessMatrix_apply (w : Fin 4 → ℂ) :
    tracelessMatrix w = !![w 2, w 0 - w 1 * Complex.I; w 0 + w 1 * Complex.I, -w 2] := rfl

/-- The matrix is conjugated by the root of the metric. -/
theorem frameMatrix_apply (w : Fin 4 → ℂ) : frameMatrix η P w = (posRoot (splitMetric 1 P))⁻¹ *
    ((Complex.I * η) • tracelessMatrix w) * posRoot (splitMetric 1 P) := rfl

/-- The trace and the determinant of these matrices. -/
theorem frameMatrix_spec (w : Fin 4 → ℂ) : (frameMatrix η P w).trace = 0 ∧
    (frameMatrix η P w).det = (η : ℂ) ^ 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by
  have h1 := posRoot_mul_inv (posDef_splitMetric one_pos P)
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_one] at h2
  constructor
  · rw [frameMatrix_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul,
      Matrix.trace_smul, Matrix.trace_fin_two, tracelessMatrix_apply]
    simp
  · rw [frameMatrix_apply, Matrix.det_mul, Matrix.det_mul, mul_right_comm, mul_comm (det _) (det _),
      h2, one_mul, Matrix.det_smul, tracelessMatrix_apply, Matrix.det_fin_two_of, Fintype.card_fin]
    linear_combination (-(η : ℂ) ^ 2 * (w 0 ^ 2 + w 2 ^ 2) +
      (Complex.I ^ 2 - 1) * (η : ℂ) ^ 2 * w 1 ^ 2) * Complex.I_sq

/-- For imaginary coordinates the matrix is self-adjoint. -/
theorem frameMatrix_ofReal (s : Fin 4 → ℝ) : frameMatrix η P (fun k => s k * Complex.I) =
    metricPauli (splitMetric 1 P) (-η • !₂[s 0, s 1, s 2]) := by
  rw [frameMatrix_apply, metricPauli, pauli_apply, tracelessMatrix_apply]
  congr 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp <;> ring

/-- The matrices depend smoothly on the projection. -/
theorem contDiff_frameMatrix (η : ℝ) : ContDiff ℝ ∞
    fun p : Matrix (Fin 2) (Fin 2) ℂ × (Fin 4 → ℂ) => frameMatrix η p.1 p.2 := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  have h1 : ContDiffAt ℝ ∞
      (fun p : Matrix (Fin 2) (Fin 2) ℂ × (Fin 4 → ℂ) => splitMetric 1 p.1) p :=
    (contDiff_splitMetric.comp (contDiff_const.prodMk contDiff_fst)).contDiffAt
  have h2 : ContDiffAt ℝ ∞
      (fun p : Matrix (Fin 2) (Fin 2) ℂ × (Fin 4 → ℂ) => posRoot (splitMetric 1 p.1)) p :=
    ContDiffAt.comp (g := posRoot) p (contDiffAt_posRoot (posDef_splitMetric one_pos p.1)) h1
  have h3 : ContDiffAt ℝ ∞
      (fun p : Matrix (Fin 2) (Fin 2) ℂ × (Fin 4 → ℂ) => (posRoot (splitMetric 1 p.1))⁻¹) p :=
    ContDiffAt.comp (g := fun h => (posRoot h)⁻¹) p
      (contDiffAt_inv_posRoot (posDef_splitMetric one_pos p.1)) h1
  have h4 : ContDiffAt ℝ ∞
      (fun p : Matrix (Fin 2) (Fin 2) ℂ × (Fin 4 → ℂ) => tracelessMatrix p.2) p :=
    ((tracelessMatrix.restrictScalars ℝ).contDiff.comp contDiff_snd).contDiffAt
  have h5 := contDiffAt_const (c := (Complex.I * η : ℂ)).smul h4
  have h6 := (h3.mul h5).mul h2
  exact h6.congr_of_eventuallyEq (.of_forall fun q => frameMatrix_apply q.2)

/-- The mixed blocks of these matrices and two numbers. -/
def blockFrame (η : ℝ) (P : Matrix (Fin 2) (Fin 2) ℂ) :
    (Fin 4 → ℂ) →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ × (Fin 2 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (P * frameMatrix η P w * (1 - P) + (1 - P) * frameMatrix η P w * P,
        ![Complex.I * (P * frameMatrix η P w).trace / η, w 3])
      map_add' := fun v w => by
        refine Prod.ext ?_ ?_
        · simp only [map_add, Matrix.mul_add, Matrix.add_mul, Prod.mk_add_mk]
          abel
        · ext k
          fin_cases k <;> simp [mul_add, add_div]
      map_smul' := fun c v => by
        refine Prod.ext ?_ ?_
        · simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, smul_add, Prod.smul_mk,
            RingHom.id_apply]
        · ext k
          fin_cases k <;> simp [mul_div_assoc, mul_left_comm] }

/-- The value of the frame. -/
theorem blockFrame_apply (w : Fin 4 → ℂ) : blockFrame η P w =
    (P * frameMatrix η P w * (1 - P) + (1 - P) * frameMatrix η P w * P,
      ![Complex.I * (P * frameMatrix η P w).trace / η, w 3]) := rfl

/-- The frame depends smoothly on the projection. -/
theorem contDiff_blockFrame (η : ℝ) : ContDiff ℝ ∞
    fun p : Matrix (Fin 2) (Fin 2) ℂ × (Fin 4 → ℂ) => blockFrame η p.1 p.2 := by
  have h1 := contDiff_frameMatrix η
  have h2 : ContDiff ℝ ∞ fun p : Matrix (Fin 2) (Fin 2) ℂ × (Fin 4 → ℂ) => 1 - p.1 :=
    contDiff_const.sub contDiff_fst
  have h3 : ContDiff ℝ ∞ fun p : Matrix (Fin 2) (Fin 2) ℂ × (Fin 4 → ℂ) =>
      (p.1 * frameMatrix η p.1 p.2).trace :=
    (Matrix.traceLinearMap (Fin 2) ℝ ℂ).toContinuousLinearMap.contDiff.comp (contDiff_fst.mul h1)
  have h4 : ContDiff ℝ ∞ fun p : Matrix (Fin 2) (Fin 2) ℂ × (Fin 4 → ℂ) =>
      (![Complex.I * (p.1 * frameMatrix η p.1 p.2).trace / η, p.2 3] : Fin 2 → ℂ) := by
    refine contDiff_pi.2 fun k => ?_
    fin_cases k
    · exact (contDiff_const.mul h3).div_const _
    · exact (contDiff_apply ℝ ℂ (3 : Fin 4)).comp contDiff_snd
  have h5 := (((contDiff_fst.mul h1).mul h2).add ((h2.mul h1).mul contDiff_fst)).prodMk h4
  simp only [blockFrame_apply]
  exact h5

/-- **Frames of the mixed blocks** of a matrix and two numbers: the product of the blocks with two
squares added becomes a sum of four squares, and the self-adjoint matrices with imaginary numbers
are the imaginary vectors. -/
theorem exists_blockFrame {η : ℝ} (hη : 0 < η) :
    ∃ F : Matrix (Fin 2) (Fin 2) ℂ → (Fin 4 → ℂ) →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ × (Fin 2 → ℂ),
      (ContDiff ℝ ∞ fun p : Matrix (Fin 2) (Fin 2) ℂ × (Fin 4 → ℂ) => F p.1 p.2) ∧
      ∀ P : Matrix (Fin 2) (Fin 2) ℂ, P.trace = 1 → P.det = 0 →
        (∀ w, P * (F P w).1 * (1 - P) + (1 - P) * (F P w).1 * P = (F P w).1) ∧
        (∀ w, -(P * (F P w).1 * (1 - P) * ((1 - P) * (F P w).1 * P)).trace / (η : ℂ) ^ 2 +
          ∑ k, (F P w).2 k ^ 2 = ∑ k, w k ^ 2) ∧
        F P '' imaginaryVectors 4 =
          {m | ∃ b, P * b * (1 - P) = b ∧ m = b + blockAdjoint P b} ×ˢ imaginaryVectors 2 := by
  refine ⟨blockFrame η, contDiff_blockFrame η, fun P htr hdet => ?_⟩
  have hP := mul_self_of_trace_eq_one htr hdet
  have h1 := mul_one_sub_self hP
  have h2 := one_sub_mul_self hP
  have h3 := one_sub_mul_one_sub hP
  have hpos := posDef_splitMetric one_pos P
  have hη' : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hη.ne'
  -- the blocks of the mixed part
  have hU : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      P * (P * M * (1 - P) + (1 - P) * M * P) * (1 - P) = P * M * (1 - P) := fun M => by
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, hP, h1, Matrix.zero_mul, add_zero]
    rw [Matrix.mul_assoc _ (1 - P), h3]
  have hL : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      (1 - P) * (P * M * (1 - P) + (1 - P) * M * P) * P = (1 - P) * M * P := fun M => by
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, h2, h3, Matrix.zero_mul, zero_add]
    rw [Matrix.mul_assoc _ P, hP]
  refine ⟨fun w => ?_, fun w => ?_, ?_⟩
  · simp only [blockFrame_apply]
    rw [hU, hL]
  · simp only [blockFrame_apply]
    obtain ⟨h4, h5⟩ := frameMatrix_spec (η := η) (P := P) w
    have h6 := congrArg Matrix.trace (mixed_mul_mixed htr hdet h4)
    have h7 : ((1 - P) * frameMatrix η P w).trace = -(P * frameMatrix η P w).trace := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, h4, zero_sub]
    rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, htr, h5, h7] at h6
    rw [hU, hL, Matrix.trace_mul_comm, h6, Fin.sum_univ_two, Fin.sum_univ_four]
    simp
    field_simp
    ring_nf
    simp
  · have him : ∀ {n : ℕ} {z : Fin n → ℂ}, z ∈ imaginaryVectors n ↔ ∀ k, (z k).re = 0 :=
      fun {n z} => forall_congr' fun k => by simp
    have hPh : (splitMetric 1 P * P).IsHermitian := by
      have h4 := hpos.isHermitian.sub (isHermitian_splitMetric_mul_one_sub hP)
      rwa [Matrix.mul_sub, Matrix.mul_one, sub_sub_cancel] at h4
    ext ⟨m, u⟩
    constructor
    · rintro ⟨w, hw, h4⟩
      obtain ⟨s, rfl⟩ : ∃ s : Fin 4 → ℝ, w = fun k => s k * Complex.I :=
        ⟨fun k => (w k).im, funext fun k => Complex.ext (by simpa using him.1 hw k) (by simp)⟩
      rw [blockFrame_apply, frameMatrix_ofReal, Prod.mk.injEq] at h4
      have h5 := isHermitian_mul_metricPauli hpos (-η • !₂[s 0, s 1, s 2])
      generalize metricPauli (splitMetric 1 P) (-η • !₂[s 0, s 1, s 2]) = M at h4 h5
      obtain ⟨rfl, rfl⟩ := h4
      have h6 := Complex.conj_eq_iff_im.1 (star_trace_mul hpos hPh h5)
      refine ⟨⟨P * M * (1 - P), ?_, ?_⟩, him.2 fun k => ?_⟩
      · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP, Matrix.mul_assoc _ (1 - P), h3]
      · rw [blockAdjoint_mixed hP h5]
      · fin_cases k <;> simp [Complex.div_ofReal_re, h6]
    · rintro ⟨⟨b, hb, rfl⟩, hu⟩
      have h4 := blockAdjoint_upper hP hb
      have h5 := isHermitian_add_blockAdjoint P b
      have h6 : b.trace = 0 := trace_eq_zero_of_mul_mul h2 hb
      have h7 : (blockAdjoint P b).trace = 0 := trace_eq_zero_of_mul_mul h1 h4
      generalize blockAdjoint P b = c at h4 h5 h7
      obtain ⟨M, hM⟩ : ∃ M, M = b + c + ((u 0).im * η) • (P - (1 - P)) := ⟨_, rfl⟩
      obtain ⟨v, hv⟩ := exists_metricPauli_eq hpos (m := M) (by
        rw [hM, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub]
        exact h5.add ((hPh.sub (isHermitian_splitMetric_mul_one_sub hP)).smul
          (IsSelfAdjoint.all _))) (by
        rw [hM, Matrix.trace_add, Matrix.trace_add, h6, h7, Matrix.trace_smul, Matrix.trace_sub,
          Matrix.trace_sub, Matrix.trace_one, htr]
        norm_num)
      refine ⟨fun k => (![-v 0 / η, -v 1 / η, -v 2 / η, (u 1).im] k : ℝ) * Complex.I,
        him.2 fun k => by simp, ?_⟩
      have h8 : -η • !₂[-v 0 / η, -v 1 / η, -v 2 / η] = v := by
        ext k
        fin_cases k <;> simp <;> field_simp
      rw [blockFrame_apply, frameMatrix_ofReal]
      simp only [Matrix.cons_val]
      have k1 : P * M = b + ((u 0).im * η) • P := by
        have k2 : P * b = b := by rw [← hb, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP]
        have k3 : P * c = 0 := by
          rw [← h4, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.zero_mul, Matrix.zero_mul]
        rw [hM, Matrix.mul_add, Matrix.mul_add, k2, k3, Matrix.mul_smul, Matrix.mul_sub, hP, h1,
          add_zero, sub_zero]
      have k2 : (1 - P) * M = c - ((u 0).im * η) • (1 - P) := by
        rw [Matrix.sub_mul, Matrix.one_mul, k1, hM]
        module
      have k3 : b * (1 - P) = b := by rw [← hb, Matrix.mul_assoc, h3]
      have k4 : c * P = c := by rw [← h4, Matrix.mul_assoc, hP]
      rw [h8, hv, k1, k2, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, h1, h2,
        k3, k4, smul_zero, add_zero, sub_zero, Matrix.trace_add, Matrix.trace_smul, htr, h6]
      refine Prod.ext rfl (funext fun k => ?_)
      have h9 := him.1 hu k
      fin_cases k
      · refine Complex.ext ?_ ?_ <;> simp [Complex.div_ofReal_re, Complex.div_ofReal_im, hη.ne']
        exact h9.symm
      · refine Complex.ext ?_ ?_ <;> simp
        exact h9.symm

end SeidelSmith
