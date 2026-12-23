/-
The equator two-sphere of the three-sphere with two great circles: a pointed Heegaard diagram
of genus zero with two basepoints.
-/
import Canon.Manifold3.PointedHeegaardDiagram
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# A pointed Heegaard diagram of genus zero with two basepoints

The hyperplane `x 3 = 0` cuts the unit sphere of `EuclideanSpace ℝ (Fin 4)` into two closed
hemispheres, a Heegaard splitting of genus zero whose Heegaard surface is the equator
two-sphere. On it the great circle `x 1 = 0` bounds a disc in each hemisphere, and so does the
great circle `x 0 = 0`; the two circles cross at the two points `(0, 0, ±1, 0)`. Each circle cuts
the equator two-sphere into two open half spheres, so one lower circle, one upper circle and
two basepoints in opposite quarters form a pointed Heegaard diagram with two basepoints.

## Main results

* `Manifold3.IsCrossingChart.exists_image`: crossing charts are carried along embeddings.
-/

open Set Topology Metric Complex HeegaardFloer

namespace FurtherProofs.RationalSurgery.Manifold3

open _root_.Manifold3

/-! ### Embeddings -/

section Embedding

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {f : X → M}

/-- Crossing charts are carried along embeddings. -/
theorem IsCrossingChart.exists_image (hf : IsEmbedding f) {S A B : Set X} {p : X}
    {c : OpenPartialHomeomorph S ℂ} (hc : IsCrossingChart S A B p c) :
    ∃ c' : OpenPartialHomeomorph (f '' S) ℂ,
      IsCrossingChart (f '' S) (f '' A) (f '' B) (f p) c' := by
  refine ⟨(hf.homeomorphImage S).symm.transOpenPartialHomeomorph c, hc.1, ?_, fun z hz => ?_⟩
  · change f (c.symm 0 : X) = f p
    rw [hc.2.1]
  · have h := hc.2.2 z hz
    change (f (c.symm z : X) ∈ f '' A ↔ z.im = 0) ∧ (f (c.symm z : X) ∈ f '' B ↔ z.re = 0)
    rw [hf.injective.mem_set_image, hf.injective.mem_set_image]
    exact h

end Embedding

end FurtherProofs.RationalSurgery.Manifold3
