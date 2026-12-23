/-
The derivative of a change of the time on a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Comap

/-!
# Changes of the time in frames

A change of the time on a cylinder stretches the first vector of the frame and keeps the others.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.derivMatrix_time`
-/

open scoped Manifold ContDiff
open Manifold

namespace FurtherProofs.InstantonKnot

/-- The derivative of a change of the time on a cylinder. -/
theorem MetricFrame.derivMatrix_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} (T : MetricFrame I M n) {τ : ℝ → ℝ} {p : ℝ × M}
    (hτ : DifferentiableAt ℝ τ p.1) : T.cylinder.derivMatrix T.cylinder (Prod.map τ id) p =
      Matrix.diagonal (Fin.cons (deriv τ p.1) 1) := by
  refine T.cylinder.eq_of_sum_smul_frame_eq (x := Prod.map τ id p) fun i => ?_
  refine (mfderiv_frame_eq_sum _ _ _ p i).symm.trans ?_
  have h0 : HasMFDerivAt (𝓘(ℝ, ℝ).prod I) I Prod.snd p (.snd ℝ ℝ E) := hasMFDerivAt_snd p
  have h1 := ((hτ.hasFDerivAt.hasMFDerivAt.comp p (hasMFDerivAt_fst p)).prodMk h0).mfderiv
  refine (congrArg (fun L : ℝ × E →L[ℝ] ℝ × E => L (cylinderFrame T.frame i p))
    h1).trans ?_
  refine Eq.trans ?_ (sum_smul_cylinderFrame _ _).symm
  refine Fin.cases (Prod.ext ?_ ?_) (fun i => Prod.ext ?_ ?_) i
  · show fderiv ℝ τ p.1 1 = Matrix.diagonal (Fin.cons (deriv τ p.1) 1) 0 0
    simp
  · show (0 : E) = ∑ l : Fin n, Matrix.diagonal (Fin.cons (deriv τ p.1) 1) 0 l.succ •
      (T.frame l p.2 : E)
    refine (Finset.sum_eq_zero fun l _ => ?_).symm
    rw [Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero l).symm]
    exact zero_smul ℝ (T.frame l p.2 : E)
  · show fderiv ℝ τ p.1 0 = Matrix.diagonal (Fin.cons (deriv τ p.1) 1) i.succ 0
    rw [Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero i), map_zero]
  · show (T.frame i p.2 : E) = ∑ l : Fin n, Matrix.diagonal (Fin.cons (deriv τ p.1) 1) i.succ
      l.succ • (T.frame l p.2 : E)
    simp [Matrix.diagonal_apply]

end FurtherProofs.InstantonKnot
