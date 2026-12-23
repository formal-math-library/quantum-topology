/-
Parametrisations of the solutions on manifolds with ends, with gauge fixing.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.PositiveCharts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.SliceChart

/-!
# Parametrisations with gauge fixing

Each solution on a manifold with ends whose equation is regular is equivalent to the centre of a
smooth parametrisation by solutions with gauge fixing at this centre.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsRegularUpTo.exists_isSliceChart`
-/

open scoped Manifold ContDiff NNReal ENNReal Topology
open Set Manifold MeasureTheory Function Module Filter Metric
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {x : ∀ k, (N k).CriticalClass} {k : ℕ}

/-- **Smooth parametrisations with gauge fixing** near a solution on a manifold with ends. -/
theorem QuaternionBundle.Ends.IsRegularUpTo.exists_isSliceChart (hW : W.IsRegularUpTo P k)
    (hP : P.IsSmoothTerm) (hE : finrank ℝ E = 4)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (z : P.problem.SolutionSpace (W.ofDimension P.problem x k)) :
    ∃ r > 0, ∃ (j : EuclideanSpace ℝ (Fin k) → F.imaginaryForms.jets)
      (γ : EuclideanSpace ℝ (Fin k) → P.problem.SolutionSpace (W.ofDimension P.problem x k)),
        (OrbitSpace.mk (γ 0) : OrbitSpace F.boundedGaugeGroup _) = OrbitSpace.mk z ∧
          IsSliceChart r j γ ∧ Problem.IsSmoothChart (P := P.problem) (k := k) (ball 0 r) γ := by
  obtain ⟨y, hy, C, hC, r, hr, j, hj⟩ := exists_mk_eq_isZeroChart hW hP z
  obtain ⟨r', hr', hr'r, γ, rfl, hγ, h5⟩ := hW.exists_isSmoothChart_of_isZeroChart hE hM y hC hr hj
  exact ⟨r', hr', j, γ, hy, ⟨⟨C, hC, hj.mono hr'r⟩, h5⟩, hγ⟩

end FurtherProofs.InstantonKnot
