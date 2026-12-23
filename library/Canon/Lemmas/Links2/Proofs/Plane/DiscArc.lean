/-
Arcs across the closed unit disc: the notion of the proofs and the official crosscuts.
-/
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscArcs
import Canon.Port.Crosscut

/-!
# Arcs across the closed unit disc

`Canon.IsDiscArc` and the official `Port.IsDiscCrosscut` both say that a path in the plane, read on
the parameters from `0` to `1`, is an embedded arc with its two ends on the unit circle and all its
other points in the open unit disc. They hold for the same paths.

## Main results

* `Published2.Links.Plane.isDiscArc_iff`: the two notions hold for the same paths.
-/

open Set Metric

namespace Published2.Links.Plane

/-- A path in the plane is an arc across the closed unit disc in the sense of the proofs if and only
if it is a crosscut of that disc in the official sense, for every path. -/
theorem isDiscArc_iff (γ : ℝ → ℂ) : Canon.IsDiscArc γ ↔ Port.IsDiscCrosscut γ where
  mp h := ⟨h.continuousOn, h.injOn, mem_sphere_zero_iff_norm.2 h.norm_zero,
    mem_sphere_zero_iff_norm.2 h.norm_one, h.mapsTo⟩
  mpr h := ⟨h.continuousOn, h.injOn, mem_sphere_zero_iff_norm.1 h.left_mem_sphere,
    mem_sphere_zero_iff_norm.1 h.right_mem_sphere, h.mapsTo_ball⟩

end Published2.Links.Plane
