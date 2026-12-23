/-
Every knot in the 3-sphere has a 0-trace with a smooth corner.
-/
import Canon.Lemmas.Kirby.SmoothTwoHandlebody.Existence

/-!
# Existence of 0-traces with a smooth corner

The 2-handlebody of the knot with framing zero is a 0-trace.

## Main results

* `Kirby.exists_isSmoothZeroTrace`: every knot has a 0-trace with a smooth corner.
-/

open Metric
open scoped Manifold ContDiff

namespace Kirby

/-- **Every knot in the 3-sphere has a 0-trace with a smooth corner.** -/
theorem exists_isSmoothZeroTrace
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (o : Manifold.Orientation (𝓡∂ 4) W),
      IsSmoothZeroTrace K W o := by
  obtain ⟨W, _, _, _, o, h⟩ := exists_isSmoothTwoHandlebody ⟨K, fun _ => 0⟩
  exact ⟨W, _, _, ‹_›, o, isSmoothZeroTrace_iff.2 h⟩

end Kirby
