/-
Maps between the fibres of bundles over orbifolds which commute with gauges and connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ParallelMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Deriv

/-!
# Parallel maps between fibres over orbifolds

A map between the fibres of two metric bundles which commutes with the changes of gauges and with
the connections acts on sections.  It need not be linear.

## Main definition

* `FurtherProofs.Orbifold.IsParallelMap F F' Ψ`: the map `Ψ` is parallel.

## Main results

* `FurtherProofs.Orbifold.IsParallelMap.deriv`: the chain rule.
* `FurtherProofs.Orbifold.MetricBundle.isParallelMap_radial`: maps which change the length only.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The map `Ψ` between the fibres commutes with the changes of gauges and with the connections. -/
def IsParallelMap (F : MetricBundle T V) (F' : MetricBundle T W) (Ψ : V → W) : Prop :=
  InstantonKnot.IsParallelMap F.cover F'.cover Ψ

namespace IsParallelMap

variable {F : MetricBundle T V} {F' : MetricBundle T W} {Ψ : V → W} (hΨ : IsParallelMap F F' Ψ)

include hΨ

/-- Parallel maps carry smooth sections to smooth sections. -/
theorem isSmooth (hs : ContDiff ℝ ∞ Ψ) {f : X → V} (hf : F.IsSmooth f) :
    F'.IsSmooth fun x => Ψ (f x) := InstantonKnot.IsParallelMap.isSmooth hΨ hs hf

/-- **The chain rule for parallel maps.** -/
theorem deriv {f : X → V} {x : X} (hf : F.IsDiffAt f x) (i : Fin n) :
    F'.deriv i (fun y => Ψ (f y)) x = fderiv ℝ Ψ (f x) (F.deriv i f x) := by
  have h := InstantonKnot.IsParallelMap.deriv hΨ hf.lift i
  rwa [Function.comp_apply, proj_lift] at h

end IsParallelMap

/-- **Maps which change the length only** are parallel. -/
theorem MetricBundle.isParallelMap_radial (F : MetricBundle T V) {χ : ℝ → ℝ}
    (hχ : Differentiable ℝ χ) : IsParallelMap F F fun v => χ (‖v‖ ^ 2) • v :=
  F.cover.isParallelMap_radial hχ

end FurtherProofs.Orbifold
