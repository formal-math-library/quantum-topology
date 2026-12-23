/-
Algebraic properties of sums of chart integrals of a differential form.
-/
import Canon.Lemmas.Manifold.Integral.Basic

/-!
# Linearity, orientation reversal and positivity for sums of chart integrals

* `Manifold.chartSum_smul`, `Manifold.chartSum_add`: linearity in the form.
-/

open scoped Manifold ContDiff Topology
open Module MeasureTheory Set Function

noncomputable section

namespace FurtherProofs.RationalSurgery.Manifold

open _root_.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

variable [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A sum of chart integrals is homogeneous in the form. -/
theorem chartSum_smul (o : Manifold.Orientation I M) {k : ℕ} (r : ℝ)
    (α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F) (h : k = finrank ℝ E)
    (b : Basis (Fin (finrank ℝ E)) ℝ E) (μ : Measure E) {ι : Type*} (ρ : ι → M → ℝ)
    (c : ι → M) :
    chartSum I o (fun x => r • α x) h b μ ρ c = r • chartSum I o α h b μ ρ c := by
  unfold chartSum
  rw [smul_finsum]
  refine finsum_congr fun i => ?_
  rw [← MeasureTheory.integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  exact smul_comm _ _ _

end FurtherProofs.RationalSurgery.Manifold
