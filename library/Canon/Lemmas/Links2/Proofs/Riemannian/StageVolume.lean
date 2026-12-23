/-
The volume of a piece of a Ricci flow with surgery.
-/
import Canon.Lemmas.Riemannian.Geometrisation.NormalisedHistory
import Canon.Lemmas.Riemannian.VolumeMeasure

/-!
# The volume of a stage

The proofs about Ricci flow with surgery measure the volume of a closed three-manifold at a time of
the flow, `Riemannian.Surgery.Stage.volume`.  It is the official volume `Riemannian.volume` of the
metric at that time, which is finite.

## Main results

* `Published2.Links.Riemannian.stageVolume_eq`: the two volumes agree.
* `Published2.Links.Riemannian.volume_stage_eq_ofReal`: the official volume is finite and given by
  the other one.
-/

open MeasureTheory Riemannian.Surgery Set
open scoped Manifold

noncomputable section

namespace Published2.Links.Riemannian

universe u

/-- **The volume of a stage.**  The volume of a stage of a Ricci flow with surgery at the time `t`
is the official volume of the metric at the time `t`, for all stages and times. -/
theorem stageVolume_eq (S : Stage.{u}) (t : ℝ) :
    S.volume t = (Riemannian.volume (S.metric t)).toReal := by
  borelize S.space.carrier
  have : SecondCountableTopology S.space.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) S.space.carrier
  rw [S.volume_eq, Measure.real, Riemannian.volumeMeasure_univ]

/-- The official volume of the metric of a stage is finite: it is the volume of the stage. -/
theorem volume_stage_eq_ofReal (S : Stage.{u}) (t : ℝ) :
    Riemannian.volume (S.metric t) = ENNReal.ofReal (S.volume t) := by
  borelize S.space.carrier
  have : SecondCountableTopology S.space.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) S.space.carrier
  have := Riemannian.isFiniteMeasure_volumeMeasure (S.metric t)
  rw [stageVolume_eq, ENNReal.ofReal_toReal]
  rw [← Riemannian.volumeMeasure_univ]
  exact measure_ne_top _ _

end Published2.Links.Riemannian

end
