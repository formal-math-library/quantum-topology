/-
The Lie algebra of the special linear group contains the complex multiples of the Lie algebra
of the special unitary group.
-/
import Canon.Lemmas.Gauge.SkewHermitian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Canon.Gauge.Connection

/-!
# Complex multiples of skew-Hermitian matrices of trace zero

The group `SL(n, ℂ)` of complex matrices of determinant one is written
`MonoidHom.mker Matrix.detMonoidHom`, a submonoid of the matrices.

* `Gauge.smul_mem_lieAlgebra_mker_det`: every complex multiple `c • X` of a skew-Hermitian matrix
  `X` of trace zero lies in the Lie algebra of `SL(n, ℂ)`, in the sense of `Gauge.lieAlgebra`:
  the determinant of `exp (t c X)` is `1` for every real `t`.
-/

open scoped Matrix.Norms.L2Operator
open Matrix NormedSpace

namespace Gauge

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A complex multiple of a skew-Hermitian matrix of trace zero lies in the Lie algebra of the
group of matrices of determinant one. -/
theorem smul_mem_lieAlgebra_mker_det {X : Matrix n n ℂ} (hX : Xᴴ = -X) (htr : X.trace = 0)
    (c : ℂ) :
    c • X ∈ lieAlgebra (MonoidHom.mker (Matrix.detMonoidHom : Matrix n n ℂ →* ℂ)) := by
  intro t
  obtain ⟨U, d, hU, hXU⟩ := exists_unitary_diagonal_of_skewHermitian hX
  have hsum : ∑ j, Complex.I * (d j : ℂ) = 0 := by
    have h : X.trace = ∑ j, Complex.I * (d j : ℂ) := by
      rw [hXU, trace_unitary_mul_mul_star hU, trace_diagonal]
    rw [← h, htr]
  have h1 : t • c • X =
      U * diagonal (fun j => (t : ℂ) * c * (Complex.I * (d j : ℂ))) * star U := by
    rw [hXU, ← Matrix.smul_mul, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Complex.real_smul]
      ring
    · simp [hij]
  rw [MonoidHom.mem_mker]
  show (NormedSpace.exp (t • c • X)).det = 1
  rw [h1, exp_unitary_mul_diagonal_mul_star hU, det_unitary_mul_mul_star hU, det_diagonal,
    ← Complex.exp_sum, ← Finset.mul_sum, hsum, mul_zero, Complex.exp_zero]

end Gauge
