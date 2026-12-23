/-
Manifolds with a global frame.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Basic

/-!
# Manifolds with a global frame

A frame of a manifold is orthonormal for one Riemannian metric.

## Main definition

* `FurtherProofs.InstantonKnot.MetricFrame.ofFrame`: the metric of a frame.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

/-- **The metric of a frame.** -/
@[simps frame]
def MetricFrame.ofFrame {e : Fin n → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) : MetricFrame I M n where
  frame := e
  Index := Unit
  countable_index := inferInstance
  source _ := univ
  isOpen_source _ := isOpen_univ
  exists_mem_source _ := ⟨(), mem_univ _⟩
  turn _ _ := 1
  turn_mem _ _ := one_mem _
  measurable_turn _ _ _ := measurable_const
  isLocalFrameOn _ := by simpa [Matrix.one_apply] using he

end FurtherProofs.InstantonKnot
