/-
Continuity of the maps that read a window of a cobordism.
-/
import Canon.Lemmas.Knot.SeifertAlgorithm.Picture

/-!
# The maps of a window

The projection to the plane and the point at a given height over a point of the plane are
continuous, and so is every function with a compact graph.

## Main results

* `FurtherNotions.HaydenSundberg.continuous_vertProj`, `FurtherNotions.HaydenSundberg.continuous_lift`;
* `FurtherNotions.HaydenSundberg.continuousOn_image_of_isCompact`.
-/

noncomputable section

open Diagram Set
open Knot.SeifertAlgorithm (lift)

namespace FurtherNotions.HaydenSundberg

/-- The point at a given height over a point of the plane depends continuously on the latter. -/
theorem continuous_lift (h : ℝ) : Continuous fun z => lift z h := by
  unfold lift
  fun_prop

/-- The vertical projection is continuous. -/
theorem continuous_vertProj : Continuous vertProj := by
  unfold vertProj
  fun_prop

/-- A function with a compact graph is continuous. -/
theorem continuousOn_image_of_isCompact {X Y Z : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [TopologicalSpace Z] {A : Set Z} (hA : IsCompact A) {u : Z → X}
    {v : Z → Y} (hu : Continuous u) (hv : Continuous v) {f : X → Y} (h : ∀ a ∈ A, f (u a) = v a) :
    ContinuousOn f (u '' A) := by
  refine continuousOn_iff_isClosed.2 fun s hs =>
    ⟨u '' (A ∩ v ⁻¹' s), ((hA.inter_right (hs.preimage hv)).image hu).isClosed, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, a, ha, rfl⟩
    exact ⟨⟨a, ⟨ha, by rwa [mem_preimage, ← h a ha]⟩, rfl⟩, a, ha, rfl⟩
  · rintro ⟨⟨a, ⟨ha, hs⟩, rfl⟩, -⟩
    exact ⟨by rwa [mem_preimage, h a ha], a, ha, rfl⟩

end FurtherNotions.HaydenSundberg

end
