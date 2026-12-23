/-
Derivatives along a frame of functions that agree near a point.
-/
import Canon.Manifold.FrameCalculus

/-!
# Derivatives along a frame are local

* `Manifold.frameDeriv_eq_of_eventuallyEq`: functions that agree near a point have the same
  derivatives there.
-/

open scoped Manifold Topology

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {ι : Type*}
  {e : ι → (x : M) → TangentSpace I x} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Functions that agree near a point have the same derivatives along a frame there. -/
theorem frameDeriv_eq_of_eventuallyEq {f g : M → V} {x : M} (h : f =ᶠ[𝓝 x] g) (i : ι) :
    frameDeriv e i f x = frameDeriv e i g x := by
  rw [frameDeriv, h.mfderiv_eq]
  rfl

end Manifold
