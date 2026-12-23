/-
The Hodge stars of singular forms in an orthonormal frame.
-/
import Canon.Lemmas.FurtherProofs.SingularForms.Descent

/-!
# Hodge stars in the orthonormal frame

The two Hodge stars of the singular instanton homology of a link are given by Gram matrices in the
left-invariant frame.  In the orthonormal frame they are given by the turning matrices and their
minors.

## Main results

* `FurtherProofs.InstantonKnot.IsReading.sqrt_det`: the density of the volume.
* `FurtherProofs.InstantonKnot.IsReading.starOne_eq`: the star of a one-form.
* `FurtherProofs.InstantonKnot.IsReading.readForm_starTwo`: the star of a two-form.
-/

open scoped Manifold ContDiff Quaternion Matrix
open SingularInstanton Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.IsReading

/-- The minors of a matrix of order three, with their signs. -/
private def minors (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ := fun i d =>
  A (i + 1) (d + 1) * A (i + 2) (d + 2) - A (i + 1) (d + 2) * A (i + 2) (d + 1)

/-- The expansion of the determinant. -/
private theorem minors_mul_transpose (A : Matrix (Fin 3) (Fin 3) ℝ) :
    minors A * Aᵀ = A.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, minors, Fin.sum_univ_three,
    Matrix.smul_apply, Matrix.one_apply, Matrix.det_fin_three]
  fin_cases i <;> fin_cases j <;> simp <;> ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {T : MetricFrame I N 3} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form}
  {F : QuaternionBundle T} {p : N → ℍ[ℝ]} {y : N}

/-- The density of the volume in the left-invariant frame. -/
theorem sqrt_det (h : IsReading V G A₀ R F p) {x : ℍ[ℝ]} (hx : x ∈ V) :
    √(G x).det = (R x).det⁻¹ := by
  have h1 : (R x).det * (G x).det * (R x).det = 1 := by
    simpa using congrArg Matrix.det (h.mul_mul_transpose hx)
  have h2 := h.det_pos hx
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (inv_pos.2 h2)]
  field_simp
  linarith

/-- The star of a one-form. -/
theorem starOne_eq (h : IsReading V G A₀ R F p) (b : Form) (hy : p y ∈ V) (a : Fin 3) :
    starOne G b a (p y) = (R (p y)).det⁻¹ • ∑ i, R (p y) i a • readForm R p b y i := by
  have h1 (d : Fin 3) : (G (p y))⁻¹ a d = ∑ i, R (p y) i a * R (p y) i d := by
    rw [← h.transpose_mul_self hy, Matrix.mul_apply]
    rfl
  simp only [starOne, h.sqrt_det hy, h1, readForm, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

/-- **The star of a two-form.** -/
theorem readForm_starTwo (h : IsReading V G A₀ R F p) (β : Form) (hy : p y ∈ V) (i : Fin 3) :
    readForm R p (starTwo G β) y i = ∑ d, (R (p y) (i + 1) (d + 1) * R (p y) (i + 2) (d + 2) -
      R (p y) (i + 1) (d + 2) * R (p y) (i + 2) (d + 1)) • β d (p y) := by
  have h1 : minors (R (p y)) = (R (p y)).det • (R (p y) * G (p y)) := by
    have h2 := mul_eq_one_comm.1 (h.mul_mul_transpose hy)
    rw [← Matrix.mul_one (minors _), ← h2, ← Matrix.mul_assoc, minors_mul_transpose,
      Matrix.smul_mul, Matrix.one_mul]
  have h2 (d : Fin 3) :
      minors (R (p y)) i d = ∑ a, R (p y) i a * ((R (p y)).det * G (p y) a d) := by
    rw [h1, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _
  refine Eq.trans ?_ (Finset.sum_congr rfl fun d _ => congrArg (· • β d (p y)) (h2 d).symm)
  simp only [starTwo, h.sqrt_det hy, inv_inv, readForm, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

end FurtherProofs.InstantonKnot.IsReading
