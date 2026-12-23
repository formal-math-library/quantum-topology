import Canon.Bridge.Proofs.Heegaard.Tunnel.SaddleParam
import Canon.Manifold.Morse

/-!
# Morse functions and splittings in both parts of the library

Translations between the critical points, Hessians and indices of `Canon.Manifold.Morse` and the
notions under the older existence theorem of splittings.
-/

noncomputable section

open Set Filter

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.Export.Manifold3

/-- The two Hessians agree: on a manifold without boundary no range restriction is left. -/
theorem chartHessianB_eq_chartHessian {n : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] (g : N → ℝ) (x : N) :
    _root_.Manifold.chartHessianB (𝓡 n) g x = Canon.chartHessian (𝓡 n) g x := by
  simp only [_root_.Manifold.chartHessianB, Canon.chartHessian, ModelWithCorners.range_eq_univ,
    fderivWithin_univ]

end FurtherProofs.DInvariant.Export.Manifold3
