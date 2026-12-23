/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.SurfaceBounds
import Canon.Lemmas.FurtherNotions.SurgeryHQFT.SolidTorus

/-!
# Surfaces over a discrete space

The map of an X-surface to a discrete space is constant, since it is so on every component and has
the base point as a value there.  So X-surfaces over a discrete space bound, like closed surfaces.

## Main results

* `FurtherTheory.GraphHQFT.exists_bounding`: the X-cobordism from an empty surface.
-/

open Set HQFT DefectTQFT
open scoped Manifold

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- **X-surfaces over a discrete space bound.** -/
theorem exists_bounding {X : Type*} [TopologicalSpace X] [DiscreteTopology X] {x : X}
    (M : XManifold.{0} X x 2) :
    ∃ W : XCobordism.{0} X x 2, IsEmpty W.xBase₀.M ∧ Nonempty (M.XHomeomorph W.xBase₁) := by
  let N : BordismB.ClosedOrientedManifold 2 :=
    { carrier := M.M, orientation := M.orientation.toOrientation }
  obtain ⟨V⟩ := SurfaceBounds.nonempty_bordism N
  have : IsEmpty (BordismB.ClosedOrientedManifold.empty 2).carrier := inferInstance
  refine ⟨FurtherNotions.SurgeryHQFT.cobordismOf V M.orientation rfl M.basepoints
    M.existsUnique_basepoint (.const _ x) fun _ _ => rfl,
    inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M),
    ⟨⟨.refl _ _ _, ManifoldOrientation.isPreserving_id _, image_id _, fun m => ?_⟩⟩⟩
  obtain ⟨p, ⟨hp, hm⟩, -⟩ := M.existsUnique_basepoint m
  exact (M.charMap_basepoint p hp).symm.trans (isPreconnected_connectedComponent.constant
    M.charMap.continuous.continuousOn hm mem_connectedComponent)

end FurtherTheory.GraphHQFT

end
