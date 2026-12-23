/-
Multiples of smooth families of sections over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Family

/-!
# Multiples of smooth families

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsSmoothFamily.smul`: multiples of a smooth family by a
  smooth function of the parameter.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Manifold Filter

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {F : MetricBundle T V} {P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P] {U : Set P} {f : P → X → V}

/-- Multiples of a smooth family by a smooth function of the parameter. -/
theorem IsSmoothFamily.smul {φ : P → ℝ} (hφ : ContDiffOn ℝ ∞ φ U) (hf : F.IsSmoothFamily U f) :
    F.IsSmoothFamily U fun p x => φ p • f p x :=
  fun k => ((hφ.contMDiffOn.comp contMDiff_fst.contMDiffOn fun _ hz => hz.1).smul (hf k)).congr
    fun _ _ => map_smul _ _ _

end FurtherProofs.Orbifold.MetricBundle
