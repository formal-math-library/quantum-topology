/-
Crosscuts of the closed unit disc: the notion of the proofs and the official one.
-/
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscExtension
import Canon.Port.Crosscut

/-!
# Crosscuts of the closed unit disc

`Canon.IsCrosscut` and the official `Port.IsDiscCrosscut` both say that a path is an arc in the
closed unit disc of the plane which meets the unit circle exactly at its two ends.  The first
measures the distance to the centre by the norm, the second by membership in balls and spheres.
They hold for the same paths.

## Main results

* `Published2.Links.Plane.isCrosscut_iff`: the two notions hold for the same paths.
-/

open Set Metric

namespace Published2.Links.Plane

/-- A path in the plane is a crosscut of the closed unit disc in the sense of the proofs if and only
if it is one in the official sense, for every path. -/
theorem isCrosscut_iff (γ : ℝ → ℂ) : Canon.IsCrosscut γ ↔ Port.IsDiscCrosscut γ where
  mp h :=
    { continuousOn := h.continuousOn
      injOn := h.injOn
      left_mem_sphere := mem_sphere_zero_iff_norm.2 h.norm_zero
      right_mem_sphere := mem_sphere_zero_iff_norm.2 h.norm_one
      mapsTo_ball := fun t ht => mem_ball_zero_iff.2 (h.norm_lt t ht) }
  mpr h :=
    { continuousOn := h.continuousOn
      injOn := h.injOn
      norm_zero := mem_sphere_zero_iff_norm.1 h.left_mem_sphere
      norm_one := mem_sphere_zero_iff_norm.1 h.right_mem_sphere
      norm_lt := fun _ ht => mem_ball_zero_iff.1 (h.mapsTo_ball ht) }

end Published2.Links.Plane
