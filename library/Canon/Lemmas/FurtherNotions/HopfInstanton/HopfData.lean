/-
Auxiliary data of the Hopf link with its arc which have one critical point up to gauge.
-/
import Canon.Lemmas.GaugeAnalysis.DefiningFunction
import Canon.Lemmas.GaugeAnalysis.HopfFlat.Classes
import Canon.Lemmas.GaugeAnalysis.HopfHessian.Injective
import Canon.Lemmas.FurtherNotions.HopfInstanton.ExistsData

/-!
# Auxiliary data of the Hopf link with its arc

For the Hopf link of two great circles with its quarter circle the flat singular connections are
non-degenerate and form one class modulo gauge.  So there are tame auxiliary data with exactly one
class of critical points, without any hypothesis.  The link with an arc of the hemisphere, which is
`K♮` for the unknot, is the same link with another parameter of the arc.

## Main results

* `FurtherNotions.HopfInstanton.exists_auxData_of_complement_eq`: links with an arc which have the
  complement of the Hopf link with its arc.
* `FurtherNotions.HopfInstanton.exists_auxData_greatHopf`,
  `FurtherNotions.HopfInstanton.exists_auxData_greatDisk`: **auxiliary data with one critical point**.
-/

open scoped Quaternion
open Metric SingularInstanton GaugeAnalysis
open GaugeAnalysis.InstantonChain (GaugeRel)

noncomputable section

namespace FurtherNotions.HopfInstanton

/-- Tame auxiliary data with one class of critical points, for a link with an arc which has the
complement of the Hopf link with its arc, the same model connection and the same metric. -/
theorem exists_auxData_of_complement_eq {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hΓ : Γ.complement = greatHopf.complement) (hG : IsOrbifoldMetric Γ (coneMetric hopfFn))
    (hA : IsSingularModel Γ hopfModel) :
    ∃ a : AuxData Γ hopfModel, a.metric = coneMetric hopfFn ∧ a.basepoint = hopfModel ∧
      IsTame Γ.complement a.metric hopfModel a.perturbation ∧
      hopfModel ∈ criticalSet Γ.complement a.metric hopfModel a.perturbation ∧
      ∀ β ∈ criticalSet Γ.complement a.metric hopfModel a.perturbation,
        GaugeRel Γ.complement hopfModel β := by
  obtain ⟨f, hf, h, hc, -⟩ := exists_isTame_of_hasInjectiveHessian hG hA (by
    rw [hΓ]
    exact fun β hβ => HopfHessian.hasInjectiveHessian_hopf hβ)
  refine ⟨⟨_, f, _, h⟩, rfl, rfl, hf, ?_, ?_⟩
  · rw [hc, hΓ]
    exact HopfFlat.hopfModel_mem_criticalSet
  · rw [hc, hΓ]
    exact fun β hβ => HopfFlat.gaugeRel_hopfModel hβ

/-- **The Hopf link with its arc has auxiliary data with one critical point** up to gauge
transformations: the flat connection. -/
theorem exists_auxData_greatHopf :
    ∃ a : AuxData greatHopf hopfModel, a.metric = coneMetric hopfFn ∧ a.basepoint = hopfModel ∧
      IsTame greatHopf.complement a.metric hopfModel a.perturbation ∧
      hopfModel ∈ criticalSet greatHopf.complement a.metric hopfModel a.perturbation ∧
      ∀ β ∈ criticalSet greatHopf.complement a.metric hopfModel a.perturbation,
        GaugeRel greatHopf.complement hopfModel β :=
  exists_auxData_of_complement_eq rfl (isOrbifoldMetric_coneMetric isDefiningFunction_hopfFn)
    isSingularModel_hopfModel

/-- The same for `K♮` of the unknot with the hemisphere as its meridian disk. -/
theorem exists_auxData_greatDisk :
    ∃ a : AuxData greatDisk.arcLink hopfModel, a.metric = coneMetric hopfFn ∧
      a.basepoint = hopfModel ∧
      IsTame greatDisk.arcLink.complement a.metric hopfModel a.perturbation ∧
      hopfModel ∈ criticalSet greatDisk.arcLink.complement a.metric hopfModel a.perturbation ∧
      ∀ β ∈ criticalSet greatDisk.arcLink.complement a.metric hopfModel a.perturbation,
        GaugeRel greatDisk.arcLink.complement hopfModel β :=
  exists_auxData_of_complement_eq greatDisk_complement
    (isOrbifoldMetric_coneMetric isDefiningFunction_greatDisk)
    (isSingularModel_greatDisk_iff.2 isSingularModel_hopfModel)

end FurtherNotions.HopfInstanton
