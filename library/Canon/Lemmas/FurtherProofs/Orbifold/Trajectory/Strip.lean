/-
Strips of a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.Strip
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderVolume

/-!
# Strips

## Main results

* `FurtherProofs.Orbifold.MetricFrame.eLpNorm_strip_add`: norms on translated strips.
-/

open scoped Manifold ContDiff ENNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (preimage_strip strip)

variable {N : Type*} {r r' s s' : ℝ}

variable [TopologicalSpace N]

/-- **Norms on translated strips.** -/
theorem MetricFrame.eLpNorm_strip_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [OrbifoldSpace I N] [MeasurableSpace N]
    [BorelSpace N] [SecondCountableTopology N] {n : ℕ}
    (T : MetricFrame I N n) {W : Type*} [TopologicalSpace W] [ContinuousENorm W] (f : ℝ × N → W)
    (p : ℝ≥0∞) (r s c : ℝ) :
    eLpNorm (fun q => f (q.1 + c, q.2)) p (T.cylinder.volume.restrict (strip N r s)) =
      eLpNorm f p (T.cylinder.volume.restrict (strip N r (s + c))) := by
  let e : ℝ × N ≃ᵐ ℝ × N :=
    ((Homeomorph.addRight c).prodCongr (Homeomorph.refl N)).toMeasurableEquiv
  have h1 : MeasurePreserving e T.cylinder.volume T.cylinder.volume := by
    rw [T.volume_cylinder]
    exact (measurePreserving_add_right MeasureTheory.volume c).prod (.id T.volume)
  have h2 := h1.restrict_preimage_emb e.measurableEmbedding (strip N r (s + c))
  rw [← h2.map_eq, e.measurableEmbedding.eLpNorm_map_measure]
  exact congrArg (fun S => eLpNorm (fun q : ℝ × N => f (q.1 + c, q.2)) p
    (T.cylinder.volume.restrict S)) (preimage_strip r s c).symm

end FurtherProofs.Orbifold
