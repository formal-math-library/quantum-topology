/-
Finite-dimensional instanton homology of admissible data on a closed three-manifold.
-/
import Canon.Lemmas.GaugeAnalysis.FiniteClasses
import Canon.Lemmas.GaugeAnalysis.CritFinite.AdmissibleFinite
import Canon.Lemmas.GaugeAnalysis.CritFinite.HodgeSplit
import Canon.Lemmas.GaugeAnalysis.CritFinite.Isolation
import Canon.Lemmas.GaugeAnalysis.CritFinite.Tame

/-!
# Finite-dimensional instanton homology

On a closed three-manifold, marked off a transverse curve, every perturbation is tame, the
one-forms split by the covariant derivative, and so non-degenerate critical connections are
isolated and have limits: the generators of admissible Floer data are finitely many, and sutured
instanton homology is finite dimensional for all data.

## Main results

* `GaugeAnalysis.finite_criticalClass_of_isTransverseCurve`: finitely many generators.
* `GaugeAnalysis.finiteDimensional_suturedHomology_of_meetsOddly`: sutured instanton homology.
-/

open scoped Manifold ContDiff
open Set InstantonWeb InstantonFloer.Admissible

noncomputable section

namespace GaugeAnalysis

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {oY : Manifold.Orientation (𝓡 3) Y}
  {θ : Y → ℂ} {w : Set Y}

/-- **Finitely many generators** for all Floer data marked off a transverse curve. -/
theorem finite_criticalClass_of_isTransverseCurve (a : InstantonFloer.Admissible.FloerData oY w)
    (hw : IsTransverseCurve (𝓡 3) θ w) : Finite a.CriticalClass := by
  borelize Y
  obtain ⟨s, hs⟩ := exists_finite_patches a.atlas
  have htame : IsTamePerturbation a.metric a.perturbation (s : Set (Patch a.atlas)) :=
    isTamePerturbation (fun m => hs m) a.metric a.perturbation
  exact finite_admissibleCriticalClass a hw hs htame
    (hasIsolatedCritical a.toWebData hs htame fun Q B hB hpar b hb =>
      exists_covAdjoint_sub_covDeriv_eq_zero a.metric a.isOriented hB hpar hb)

/-- **Sutured instanton homology is finite dimensional** for all data of a surface and an odd
curve. -/
theorem finiteDimensional_suturedHomology_of_meetsOddly {R : FibreSurface (𝓡 3) Y}
    (hw : MeetsOddly R w) {a : InstantonFloer.Admissible.FloerData oY w} (d : OrientationData a) :
    FiniteDimensional ℂ ↥(d.suturedHomology R) :=
  have := finite_criticalClass_of_isTransverseCurve a hw.1
  finiteDimensional_suturedHomology d R

end GaugeAnalysis
