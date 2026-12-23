/-
Holonomy along paths on whose velocity a connection is constant.
-/
import Canon.Gauge.HolonomyRepresentation
import Canon.Lemmas.Gauge.Holonomy.PathOrderedExp
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Holonomy along a path with a constant connection value

* `Gauge.Connection.hasHolonomyAlong_of_forall_eq`: if the connection has the value `X` on the
  velocity of a path at all times, the holonomy along the path is `exp X`.
* `Gauge.exp_smul_diagonal`: `exp (z • diag (1, -1))` is `diag (exp z, exp (-z))`.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Set

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] {G : Submonoid 𝔸}

/-- The holonomy along a path on whose velocity the connection has the constant value `X` is
`exp X`. -/
theorem Connection.hasHolonomyAlong_of_forall_eq (A : Connection I M G) {Γ : ℝ → M} {X : 𝔸}
    (hΓ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ Γ (Icc 0 1))
    (hX : ∀ t ∈ Icc (0 : ℝ) 1,
      A (Γ t) ![mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc 0 1) t (1 : ℝ)] = X) :
    A.HasHolonomyAlong Γ (NormedSpace.exp X) := by
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s : ℝ => NormedSpace.exp (s • X))
      (NormedSpace.exp (t • X) * X) (Icc 0 1) t := fun t _ =>
    (hasDerivAt_exp_smul_const X t).hasDerivWithinAt
  refine ⟨hΓ, fun s => NormedSpace.exp (s • X), by simp, fun t ht => ?_, fun g hg0 hg => ?_,
    by simp⟩
  · rw [hX t ht]
    exact hd t ht
  · refine Manifold.eqOn_Icc_of_hasDerivWithinAt_mul_right (K := ‖X‖) (fun t ht => ?_) hg
      (fun t ht => ?_) (by simpa using hg0)
    · rw [hX t ht]
    · rw [hX t ht]
      exact hd t ht

/-- The exponential of `z • diag (1, -1)` is `diag (exp z, exp (-z))`. -/
theorem exp_smul_diagonal (z : ℂ) :
    NormedSpace.exp (z • Matrix.diagonal ![(1 : ℂ), -1]) =
      Matrix.diagonal ![Complex.exp z, Complex.exp (-z)] := by
  have h : z • Matrix.diagonal ![(1 : ℂ), -1] = Matrix.diagonal ![z, -z] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [h, Matrix.exp_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal, Pi.coe_exp, Complex.exp_eq_exp_ℂ]

end Gauge

end
