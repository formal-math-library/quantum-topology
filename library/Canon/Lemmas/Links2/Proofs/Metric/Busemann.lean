/-
Geodesic rays and Busemann functions, in the proofs and officially.
-/
import Canon.Lemmas.Geometry.Metric.HypConvex.Horo
import Canon.Published2.Metric.Geodesic

/-!
# Geodesic rays and Busemann functions

The proofs parametrise a geodesic ray of a metric space by the whole real line, whose negative
numbers do not matter, and officially the parameters are the non-negative numbers.  The Busemann
function of a ray is an infimum in the proofs and officially a limit.

## Main results

* `Published2.Links.Busemann.isRay_iff`: the geodesic rays are the same.
* `Published2.Links.Busemann.busemann_eq`: they have the same Busemann functions.
-/

open Filter Topology
open scoped NNReal

namespace Published2.Links.Busemann

variable {X : Type*} [MetricSpace X] {c : ℝ → X}

/-- A map from the real line to a metric space is a ray in the sense of the proofs exactly when its
restriction to the non-negative numbers is an official geodesic ray. -/
theorem isRay_iff : HypConvex.IsRay c ↔ Metric.IsGeodesicRay fun t : ℝ≥0 => c t :=
  ⟨fun h => Isometry.of_dist_eq fun s t => h s t s.2 t.2,
    fun h s t hs ht => h.dist_eq ⟨s, hs⟩ ⟨t, ht⟩⟩

/-- The Busemann function of a geodesic ray in the sense of the proofs is the official one. -/
theorem busemann_eq (hc : HypConvex.IsRay c) :
    HypConvex.busemann c = Metric.busemann fun t : ℝ≥0 => c t := by
  funext z
  have h := (tendsto_atTop_ciInf (HypConvex.busemann_antitone hc z).1
    (HypConvex.busemann_antitone hc z).2).comp (NNReal.tendsto_coe_atTop.2 tendsto_id)
  refine (Tendsto.limUnder_eq (h.congr fun t => ?_)).symm
  simp

end Published2.Links.Busemann
