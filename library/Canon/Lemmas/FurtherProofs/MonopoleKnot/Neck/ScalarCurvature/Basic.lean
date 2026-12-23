/-
Definitions and first lemmas: the Weitzenböck formula with the scalar curvature.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.Compactness.BaseRemainder

/-!
# The Weitzenböck formula with the scalar curvature: definitions and first lemmas

## Main definitions

* `SeibergWitten.quarterScalar`: a quarter of the scalar curvature of the metric of a frame.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Quaternion Manifold MeasureTheory

noncomputable section

namespace SeibergWitten

/-- The form `⟪f, q f⟫` of a quaternion `q` is its real part times the square of the norm. -/
theorem inner_mul_self_left (q f : ℍ[ℝ]) : ⟪f, q * f⟫ = q.re * ‖f‖ ^ 2 := by
  have h : ‖f‖ ^ 2 = f.re ^ 2 + f.imI ^ 2 + f.imJ ^ 2 + f.imK ^ 2 := by
    rw [sq ‖f‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  rw [h]
  simp [Quaternion.inner_def]
  ring

section Fields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The curvature of the spin connection of the frame on `e (k + 1), e (k + 2)`, as an imaginary
quaternion acting on spinors from the left. -/
def spinCurvature (he : IsLocalFrameOn I E ∞ e univ) (k : Fin 3) (x : M) : ℍ[ℝ] :=
  leftCurvature (fun i j m => structureFunction he i j m x) (fun i => spinCoeff he i x)
    (fun i j => frameDeriv e i (spinCoeff he j) x) k

/-- A quarter of the scalar curvature of the metric for which the frame is orthonormal: minus the
trace of the curvature of the spin connection. -/
def quarterScalar (he : IsLocalFrameOn I E ∞ e univ) (x : M) : ℝ :=
  -∑ k, ⟪imQ (Pi.single k 1), spinCurvature he k x⟫

end Fields

end SeibergWitten

end
