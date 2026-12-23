/-
Finitely many generators for admissible Floer data with tame perturbations.
-/
import Canon.InstantonFloer.Admissible.Orientation
import Canon.Lemmas.GaugeAnalysis.CritFinite.CriticalLimit
import Canon.Lemmas.GaugeAnalysis.CritFinite.FiniteCriticalClass
import Canon.Lemmas.GaugeAnalysis.CritFinite.SpinPushSubseq

/-!
# Finitely many generators

On a closed three-manifold without singular set a tame perturbation gives limits of critical
connections, marked off a transverse curve, so admissible Floer data have finitely many generators
as soon as non-degenerate critical connections are isolated.

## Main results

* `GaugeAnalysis.hasCriticalLimits_admissible`: the limits.
* `GaugeAnalysis.finite_admissibleCriticalClass`: finiteness.
-/

open scoped Manifold ContDiff
open Set InstantonWeb InstantonFloer.Admissible

noncomputable section

namespace GaugeAnalysis

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
  {o : Manifold.Orientation I M} {θ : M → ℂ} {w : Set M}

/-- Critical connections marked off a transverse curve have limits where the perturbation is
tame. -/
theorem hasCriticalLimits_admissible (a : InstantonFloer.Admissible.FloerData o w)
    (hw : IsTransverseCurve I θ w) {s : Finset (Patch a.atlas)}
    (hcov : ∀ p : M, ∃ b ∈ s, p ∈ b.point '' cube 3 (1 / 2))
    (h : IsTamePerturbation a.metric a.perturbation (s : Set (Patch a.atlas))) :
    HasCriticalLimits a.toWebData (s : Set (Patch a.atlas)) :=
  exists_criticalLimit a.toWebData hcov h fun Q => Marking.exists_finite_markings hw Q

/-- **Finitely many generators.** -/
theorem finite_admissibleCriticalClass (a : InstantonFloer.Admissible.FloerData o w)
    (hw : IsTransverseCurve I θ w) {s : Finset (Patch a.atlas)}
    (hcov : ∀ p : M, ∃ b ∈ s, p ∈ b.point '' cube 3 (1 / 2))
    (h : IsTamePerturbation a.metric a.perturbation (s : Set (Patch a.atlas)))
    (hiso : HasIsolatedCritical a.toWebData (s : Set (Patch a.atlas))) : Finite a.CriticalClass :=
  finite_criticalClass (hasCriticalLimits_admissible a hw hcov h) hiso

end GaugeAnalysis
