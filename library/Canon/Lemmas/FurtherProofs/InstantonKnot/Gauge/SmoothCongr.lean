/-
Smooth sections of a bundle depend on its gauges alone.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ImaginaryForms

/-!
# Smooth sections of a bundle and its gauges

Two connections on one bundle have the same smooth sections.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.isSmooth_iff_of_turn_eq`,
  `FurtherProofs.InstantonKnot.MetricBundle.isDiffAt_iff_of_turn_eq`: bundles with the same gauges
  have the same smooth sections.
* `FurtherProofs.InstantonKnot.QuaternionBundle.turn_imaginaryForms_eq`: the gauges of the
  one-forms with imaginary values.
-/

open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

namespace MetricBundle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F F' : MetricBundle T V}
  {u : M → V}

private theorem read_eq (h : F.turn = F'.turn) (k : T.Index) : F.read k u = F'.read k u :=
  funext fun x => congrArg (fun t => t k x (u x)) h

/-- Bundles with the same gauges have the same smooth sections. -/
theorem isSmooth_iff_of_turn_eq (h : F.turn = F'.turn) : F.IsSmooth u ↔ F'.IsSmooth u :=
  forall_congr' fun k => by rw [read_eq h]

/-- Bundles with the same gauges have the same differentiable sections. -/
theorem isDiffAt_iff_of_turn_eq (h : F.turn = F'.turn) {x : M} :
    F.IsDiffAt u x ↔ F'.IsDiffAt u x := by
  rw [IsDiffAt, IsDiffAt, read_eq h]

end MetricBundle

/-- The gauges of the one-forms with imaginary values do not depend on the connection. -/
theorem QuaternionBundle.turn_imaginaryForms_eq [CompleteSpace E] {F F' : QuaternionBundle T}
    (h : F.turn = F'.turn) : F.imaginaryForms.turn = F'.imaginaryForms.turn :=
  funext fun k => funext fun x => LinearIsometryEquiv.ext fun a =>
    toForm.injective <| PiLp.ext fun i => by
      show ∑ j, T.turn k x i j • F.turn k x (toForm a j) =
        ∑ j, T.turn k x i j • F'.turn k x (toForm a j)
      rw [h]

end FurtherProofs.InstantonKnot
