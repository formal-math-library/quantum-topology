import Canon.Lemmas.Links2.PlaneTopology.Crosscut
import Canon.Other.Proofs.Lemmas.Topology.Plane.ConvexCrossCuts

/-!
# Cross-cuts with a parameter

The proofs use cross-cuts of a plane set with a parametrisation by the unit interval, the official
crosscuts are subsets. A simple arc is a cross-cut of the proofs exactly when its image is an
official crosscut, and every official crosscut has such a parametrisation.

## Main results

* `Published2.Links.Plane.isConvexCrossCut_iff`: the two notions agree for every simple arc.
* `Published2.Links.Plane.isCrosscut_iff_exists`: every official crosscut comes from one of the
  proofs.
-/

open Set unitInterval

namespace Published2.Links.Plane

open Canon (IsConvexCrossCut)
open Published2.PlaneTopology (IsCrosscut isCrosscut_image_iff)

variable {K L : Set ℂ} {γ : ℝ → ℂ}

/-- A simple arc in the plane is a cross-cut of a set in the sense of the proofs exactly when its
image is an official crosscut of this set. -/
theorem isConvexCrossCut_iff : IsConvexCrossCut K γ ↔
    ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧ IsCrosscut K (γ '' Icc 0 1) := by
  refine ⟨fun h => ⟨h.continuousOn, h.injOn, (isCrosscut_image_iff h.continuousOn h.injOn).2
    ⟨h.zero_mem, h.one_mem, h.mapsTo⟩⟩, fun ⟨hc, hi, h⟩ => ?_⟩
  obtain ⟨h0, h1, h⟩ := (isCrosscut_image_iff hc hi).1 h
  exact ⟨hc, hi, h0, h1, h⟩

/-- A set is an official crosscut exactly when it is the image of a cross-cut of the proofs. -/
theorem isCrosscut_iff_exists : IsCrosscut K L ↔ ∃ γ, IsConvexCrossCut K γ ∧ γ '' Icc 0 1 = L := by
  constructor
  · rintro ⟨a, b, p, hp, rfl, h⟩
    have hr : p.extend '' Icc 0 1 = range p := p.image_extend_of_subset Subset.rfl
    refine ⟨p.extend, isConvexCrossCut_iff.2 ⟨p.continuous_extend.continuousOn, ?_,
      hr ▸ ⟨a, b, p, hp, rfl, h⟩⟩, hr⟩
    intro s hs t ht hst
    rw [p.extend_apply hs, p.extend_apply ht] at hst
    exact congrArg Subtype.val (hp hst)
  · rintro ⟨γ, h, rfl⟩
    exact (isConvexCrossCut_iff.1 h).2.2

end Published2.Links.Plane
