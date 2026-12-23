import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Spheres of self-adjoint matrices

For a Hermitian metric `h` on `ℂ²` the `h`-self-adjoint matrices of trace zero and square one form a
two-sphere.  It has a parametrisation that depends smoothly on the metric.

## Main definitions

* `SeidelSmith.pauli`: the Hermitian matrices of trace zero.
* `SeidelSmith.posRoot`: the positive square root of a metric.
* `SeidelSmith.metricPauli`: the self-adjoint matrices of trace zero.
* `SeidelSmith.metricCoord`: their coordinates.
-/

open Matrix
open scoped ContDiff ComplexConjugate ComplexOrder Matrix.Norms.Frobenius

noncomputable section

namespace SeidelSmith

/-- The Hermitian matrix of trace zero with given coordinates. -/
def pauli : EuclideanSpace ℝ (Fin 3) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !![(v 2 : ℂ), v 0 - v 1 * Complex.I; v 0 + v 1 * Complex.I, -v 2]
      map_add' := fun v w => by
        ext i j
        fin_cases i <;> fin_cases j <;> simp <;> ring
      map_smul' := fun c v => by
        ext i j
        fin_cases i <;> fin_cases j <;> simp <;> ring }

/-- The coordinates of a Hermitian matrix of trace zero. -/
def pauliCoord : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun m => !₂[(m 1 0).re, (m 1 0).im, (m 0 0).re]
      map_add' := fun v w => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c v => by
        ext i
        fin_cases i <;> simp }

theorem pauli_apply (v : EuclideanSpace ℝ (Fin 3)) :
    pauli v = !![(v 2 : ℂ), v 0 - v 1 * Complex.I; v 0 + v 1 * Complex.I, -v 2] :=
  rfl

theorem pauliCoord_pauli (v : EuclideanSpace ℝ (Fin 3)) : pauliCoord (pauli v) = v := by
  ext i
  fin_cases i <;> simp [pauliCoord, pauli_apply]

/-- Hermitian matrices of trace zero are determined by their coordinates. -/
theorem pauli_pauliCoord {m : Matrix (Fin 2) (Fin 2) ℂ} (hm : m.IsHermitian) (ht : m.trace = 0) :
    pauli (pauliCoord m) = m := by
  have h0 := hm.coe_re_apply_self 0
  have h1 := hm.apply 0 1
  rw [Matrix.trace_fin_two] at ht
  have h2 : m 1 1 = -m 0 0 := eq_neg_of_add_eq_zero_right ht
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [pauli_apply, pauliCoord] using h0
  · simp [pauli_apply, pauliCoord, ← h1, Complex.ext_iff]
  · simp [pauli_apply, pauliCoord]
  · simpa [pauli_apply, pauliCoord, h2] using h0

theorem conjTranspose_pauli (v : EuclideanSpace ℝ (Fin 3)) : (pauli v)ᴴ = pauli v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli_apply]
  ring

theorem trace_pauli (v : EuclideanSpace ℝ (Fin 3)) : (pauli v).trace = 0 := by
  simp [pauli_apply, Matrix.trace_fin_two]

theorem det_pauli (v : EuclideanSpace ℝ (Fin 3)) : (pauli v).det = -(‖v‖ ^ 2 : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq, pauli_apply, Matrix.det_fin_two_of, Fin.sum_univ_three]
  simp
  ring_nf
  simp
  ring

/-- The theorem of Cayley and Hamilton. -/
theorem mul_self_fin_two (m : Matrix (Fin 2) (Fin 2) ℂ) :
    m * m = m.trace • m - m.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

/-- The positive square root of a Hermitian metric. -/
def posRoot (h : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (√(h.trace.re + 2 * √h.det.re))⁻¹ • (h + √h.det.re • (1 : Matrix (Fin 2) (Fin 2) ℂ))

section PosDef

variable {h : Matrix (Fin 2) (Fin 2) ℂ} (hh : h.PosDef)
include hh

theorem conjTranspose_posRoot : (posRoot h)ᴴ = posRoot h := by
  simp [posRoot, Matrix.conjTranspose_smul, hh.isHermitian.eq]

theorem posRoot_mul_self : posRoot h * posRoot h = h := by
  have h1 := Complex.pos_iff.1 hh.trace_pos
  have h2 := Complex.pos_iff.1 hh.det_pos
  have h3 : h.trace = (h.trace.re : ℂ) := Complex.ext rfl (by simp [← h1.2])
  have h4 : h.det = (h.det.re : ℂ) := Complex.ext rfl (by simp [← h2.2])
  have h5 := mul_self_fin_two h
  rw [h3, h4, Complex.coe_smul, Complex.coe_smul] at h5
  have h6 := Real.mul_self_sqrt h2.1.le
  have h7 : 0 < h.trace.re + 2 * √h.det.re := add_pos_of_pos_of_nonneg h1.1 (by positivity)
  have h8 := Real.mul_self_sqrt h7.le
  have h9 : (h + √h.det.re • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (h + √h.det.re • 1) =
      (h.trace.re + 2 * √h.det.re) • h := by
    rw [add_mul, mul_add, mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, mul_one,
      one_mul, Matrix.mul_smul, mul_one, smul_smul, h5, h6]
    module
  rw [posRoot, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h9, smul_smul, ← mul_inv, h8,
    inv_mul_cancel₀ h7.ne', one_smul]

theorem isUnit_posRoot : IsUnit (posRoot h) :=
  IsUnit.of_mul_eq_one (posRoot h * h⁻¹) (by
    rw [← Matrix.mul_assoc, posRoot_mul_self hh,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hh.isUnit)])

theorem contDiffAt_posRoot : ContDiffAt ℝ ∞ posRoot h := by
  have h1 := (Complex.pos_iff.1 hh.trace_pos).1
  have h2 := (Complex.pos_iff.1 hh.det_pos).1
  have h7 : 0 < h.trace.re + 2 * √h.det.re := add_pos_of_pos_of_nonneg h1 (by positivity)
  have ht : ContDiff ℝ ∞ fun h : Matrix (Fin 2) (Fin 2) ℂ => h.trace.re :=
    (Complex.reLm.comp (Matrix.traceLinearMap (Fin 2) ℝ ℂ)).toContinuousLinearMap.contDiff
  have he : ∀ i j, ContDiff ℝ ∞ fun h : Matrix (Fin 2) (Fin 2) ℂ => h i j := fun i j =>
    (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff
  have hd : ContDiff ℝ ∞ fun h : Matrix (Fin 2) (Fin 2) ℂ => h.det.re := by
    simp only [Matrix.det_fin_two]
    exact Complex.reCLM.contDiff.comp (((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0)))
  have hs : ContDiffAt ℝ ∞ (fun h : Matrix (Fin 2) (Fin 2) ℂ => √h.det.re) h :=
    hd.contDiffAt.sqrt h2.ne'
  exact (((ht.contDiffAt.add (contDiffAt_const.mul hs)).sqrt h7.ne').inv
    (Real.sqrt_ne_zero'.2 h7)).smul (contDiffAt_id.add (hs.smul contDiffAt_const))

theorem contDiffAt_inv_posRoot : ContDiffAt ℝ ∞ (fun h => (posRoot h)⁻¹) h := by
  obtain ⟨u, hu⟩ := isUnit_posRoot hh
  have h1 := contDiffAt_ringInverse ℝ u (n := ∞)
  rw [hu] at h1
  have h2 := h1.comp h (contDiffAt_posRoot hh)
  have h3 : Ring.inverse ∘ posRoot = fun h => (posRoot h)⁻¹ :=
    funext fun h => (Matrix.nonsing_inv_eq_ringInverse _).symm
  exact h3 ▸ h2

end PosDef

/-- Self-adjoint matrices are equal to their adjoints. -/
theorem eq_adjoint {h m : Matrix (Fin 2) (Fin 2) ℂ} (hh : h.PosDef) (hm : (h * m).IsHermitian) :
    m = h⁻¹ * mᴴ * h := by
  have h1 := hm.eq
  rw [Matrix.conjTranspose_mul, hh.isHermitian.eq] at h1
  rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hh.isUnit), Matrix.one_mul]

/-- Products of self-adjoint matrices have a real trace. -/
theorem star_trace_mul {h m m' : Matrix (Fin 2) (Fin 2) ℂ} (hh : h.PosDef)
    (hm : (h * m).IsHermitian) (hm' : (h * m').IsHermitian) :
    star (m * m').trace = (m * m').trace := by
  have h1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hh.isUnit)
  have h2 : (m * m').trace = star (m' * m).trace :=
    calc (m * m').trace = (h⁻¹ * mᴴ * h * (h⁻¹ * m'ᴴ * h)).trace := by
          rw [← eq_adjoint hh hm, ← eq_adjoint hh hm']
      _ = (h⁻¹ * (mᴴ * m'ᴴ * h)).trace := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc h⁻¹ m'ᴴ, ← Matrix.mul_assoc h, h1, Matrix.one_mul,
            Matrix.mul_assoc h⁻¹, Matrix.mul_assoc mᴴ]
      _ = star (m' * m).trace := by
          rw [Matrix.trace_mul_comm, Matrix.mul_assoc, h1, Matrix.mul_one,
            ← Matrix.conjTranspose_mul, Matrix.trace_conjTranspose]
  nth_rewrite 1 [h2]
  rw [star_star, Matrix.trace_mul_comm]

/-- The self-adjoint matrix of trace zero with given coordinates, for the metric `h`. -/
def metricPauli (h : Matrix (Fin 2) (Fin 2) ℂ) (v : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (posRoot h)⁻¹ * pauli v * posRoot h

/-- The coordinates of a self-adjoint matrix of trace zero, for the metric `h`. -/
def metricCoord (h m : Matrix (Fin 2) (Fin 2) ℂ) : EuclideanSpace ℝ (Fin 3) :=
  pauliCoord (posRoot h * m * (posRoot h)⁻¹)

section Metric

variable {h : Matrix (Fin 2) (Fin 2) ℂ} (hh : h.PosDef) (v : EuclideanSpace ℝ (Fin 3))
include hh

theorem posRoot_mul_inv : posRoot h * (posRoot h)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_posRoot hh))

theorem trace_metricPauli : (metricPauli h v).trace = 0 := by
  rw [metricPauli, Matrix.trace_mul_comm, ← Matrix.mul_assoc, posRoot_mul_inv hh, Matrix.one_mul,
    trace_pauli]

theorem det_metricPauli : (metricPauli h v).det = -(‖v‖ ^ 2 : ℝ) := by
  have h1 := congrArg Matrix.det (posRoot_mul_inv hh)
  rw [Matrix.det_mul, Matrix.det_one] at h1
  rw [metricPauli, Matrix.det_mul, Matrix.det_mul, det_pauli]
  linear_combination -(‖v‖ ^ 2 : ℝ) * h1

theorem metricCoord_metricPauli : metricCoord h (metricPauli h v) = v := by
  rw [metricCoord, metricPauli, Matrix.mul_assoc (posRoot h)⁻¹, ← Matrix.mul_assoc (posRoot h),
    posRoot_mul_inv hh, Matrix.one_mul, Matrix.mul_assoc, posRoot_mul_inv hh, Matrix.mul_one,
    pauliCoord_pauli]

/-- The matrix is self-adjoint. -/
theorem isHermitian_mul_metricPauli : (h * metricPauli h v).IsHermitian := by
  have h1 : h * metricPauli h v = posRoot h * pauli v * posRoot h := by
    nth_rewrite 1 [← posRoot_mul_self hh]
    rw [metricPauli, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (posRoot h),
      posRoot_mul_inv hh, Matrix.mul_one]
  rw [h1, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    conjTranspose_posRoot hh, conjTranspose_pauli, Matrix.mul_assoc]

omit v in
/-- All self-adjoint matrices of trace zero have coordinates. -/
theorem exists_metricPauli_eq {m : Matrix (Fin 2) (Fin 2) ℂ} (hm : (h * m).IsHermitian)
    (ht : m.trace = 0) : ∃ v, metricPauli h v = m := by
  have h1 := posRoot_mul_inv hh
  have h2 := mul_eq_one_comm.1 h1
  have h3 : (posRoot h * m * (posRoot h)⁻¹).IsHermitian := by
    have h4 := hm.eq
    rw [Matrix.conjTranspose_mul, hh.isHermitian.eq] at h4
    nth_rewrite 1 2 [← posRoot_mul_self hh] at h4
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_nonsing_inv, conjTranspose_posRoot hh]
    calc (posRoot h)⁻¹ * (mᴴ * posRoot h)
        = (posRoot h)⁻¹ * (mᴴ * (posRoot h * posRoot h)) * (posRoot h)⁻¹ := by
          simp only [Matrix.mul_assoc, h1, Matrix.mul_one]
      _ = posRoot h * m * (posRoot h)⁻¹ := by
          rw [h4]
          simp only [← Matrix.mul_assoc, h2, Matrix.one_mul]
  refine ⟨pauliCoord (posRoot h * m * (posRoot h)⁻¹), ?_⟩
  rw [metricPauli, pauli_pauliCoord h3]
  · simp only [← Matrix.mul_assoc, h2, Matrix.one_mul]
    rw [Matrix.mul_assoc, h2, Matrix.mul_one]
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h2, Matrix.one_mul, ht]

/-- The matrices depend smoothly on the metric. -/
theorem contDiffAt_metricPauli :
    ContDiffAt ℝ ∞ (fun p : Matrix (Fin 2) (Fin 2) ℂ × EuclideanSpace ℝ (Fin 3) =>
      metricPauli p.1 p.2) (h, v) := by
  have h4 : ContDiffAt ℝ ∞ (fun p : Matrix (Fin 2) (Fin 2) ℂ × EuclideanSpace ℝ (Fin 3) =>
      (posRoot p.1)⁻¹) (h, v) :=
    ContDiffAt.comp (g := fun h => (posRoot h)⁻¹) (h, v) (contDiffAt_inv_posRoot hh) contDiffAt_fst
  have h5 : ContDiffAt ℝ ∞ (fun p : Matrix (Fin 2) (Fin 2) ℂ × EuclideanSpace ℝ (Fin 3) =>
      posRoot p.1) (h, v) := ContDiffAt.comp (h, v) (contDiffAt_posRoot hh) contDiffAt_fst
  have h6 : ContDiffAt ℝ ∞ (fun p : Matrix (Fin 2) (Fin 2) ℂ × EuclideanSpace ℝ (Fin 3) =>
      pauli p.2) (h, v) := pauli.contDiff.contDiffAt.comp (h, v) contDiffAt_snd
  exact (h4.mul h6).mul h5

omit v in
/-- The coordinates depend smoothly on the metric. -/
theorem contDiffAt_metricCoord (m : Matrix (Fin 2) (Fin 2) ℂ) :
    ContDiffAt ℝ ∞ (fun p : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ =>
      metricCoord p.1 p.2) (h, m) := by
  have h4 : ContDiffAt ℝ ∞ (fun p : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ =>
      (posRoot p.1)⁻¹) (h, m) :=
    ContDiffAt.comp (g := fun h => (posRoot h)⁻¹) (h, m) (contDiffAt_inv_posRoot hh) contDiffAt_fst
  have h5 : ContDiffAt ℝ ∞ (fun p : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ =>
      posRoot p.1) (h, m) := ContDiffAt.comp (h, m) (contDiffAt_posRoot hh) contDiffAt_fst
  exact pauliCoord.contDiff.contDiffAt.comp (h, m) ((h5.mul contDiffAt_snd).mul h4)

end Metric

end SeidelSmith
