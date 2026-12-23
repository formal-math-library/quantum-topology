/-
The linearised operator in two charts of an atlas.
-/
import Canon.Lemmas.Gauge.NahmPole.JetChange
import Canon.Lemmas.Gauge.NahmPole.TwoCharts

/-!
# Covariance of the linearised operator

On the overlap of two charts of an atlas the linearisation at moved jets is the moved value of the
linearisation.
-/

open scoped Manifold ContDiff Bundle

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}
  (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))

/-- **The linearised operator in two charts.** -/
theorem Atlas.linearizationAt_change (𝒰 : Atlas P o) (F : Fields P) {c d : Fin 𝒰.size} {z : Coord}
    (hz : z ∈ 𝒰.overlap c d) (j : OneJet 𝔸 × OneJet 𝔸) :
    linearization g F (𝒰.chart c) (𝒰.triv c) z
        (𝒰.changeJet c d z j.1, 𝒰.changeJet c d z j.2) =
      conjTarget (𝒰.conjMap c d z) (pullTarget (jacobianOf (𝒰.change c d) z)
        (linearization g F (𝒰.chart d) (𝒰.triv d) (𝒰.change c d z) j)) :=
  jetLinearization_change g F (𝒰.isOrientedChart c) (𝒰.isOrientedChart d) (𝒰.source_subset c)
    (𝒰.source_subset d) hz.1.1.1 hz.1.2 (𝒰.mem_source_of_mem_core hz.2) j

end KapustinWitten

end
