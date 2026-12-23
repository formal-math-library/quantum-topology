/-
The integral of the cubic Maurer-Cartan form is an integer.
-/
import Canon.Lemmas.Gauge.CheegerChernSimons.CubicIntegralChain
import Canon.Lemmas.Gauge.CheegerChernSimons.PeriodLattice
import Canon.Lemmas.Manifold.Integral.SmoothFundamentalCycle

/-!
# The integral of the cubic Maurer-Cartan form is an integer
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]

/-- The integral of the cubic form of `g⁻¹ dg` over a closed three-manifold lies in `24 π² ℤ`. -/
theorem exists_int_integral_cubicFormOf_maurerCartan (o : Manifold.Orientation (𝓡 3) M)
    (g : GaugeTransformation (𝓡 3) M (specialLinearMker n)) :
    ∃ k : ℤ, Manifold.integral (𝓡 3) o (g.maurerCartan.cubicFormOf (traceCLM n)) =
      k * (24 * (π : ℂ) ^ 2) := by
  obtain ⟨z, hz, hzint⟩ := Manifold.exists_smoothCycle_integral_eq o
  obtain ⟨k, hk⟩ := exists_cubicPeriod_eq g hz
  refine ⟨k, ?_⟩
  rw [← hk, Manifold.integral_eq_re_im (𝓡 3) o g.maurerCartan.isSmoothForm_cubicFormOf
    finrank_euclideanSpace_fin.symm]
  exact Complex.ext (hzint _ (isSmoothForm_realCubicForm Complex.reCLM g))
    (hzint _ (isSmoothForm_realCubicForm Complex.imCLM g))

end Gauge

end
