import Canon.Lemmas.Geometry.CATZero.CartanHadamard
import Canon.Lemmas.Links.Proofs.Geometry.GeodesicSpace
import Canon.Published.Geometry.LocalGeodesicSpace
import Mathlib.Topology.Separation.Connected

/-!
# The space of local geodesics from a point and its end point map

`Metric.localGeodesicsFrom` and `Published2.Metric.localGeodesicsFrom` are the same set of curves
on the unit interval. On it the end point map `Metric.endpoint` is the exponential map
`Published.Geometry.exponentialMap`.

## Main results

* `Published.Links.LocalGeodesicSpace.localGeodesicsFrom_eq`: the two spaces.
* `Published.Links.LocalGeodesicSpace.endpoint_eq`: the two maps.
-/

open Set

namespace Published.Links.LocalGeodesicSpace

variable {X : Type*} [MetricSpace X]

/-- **The spaces of local geodesics from a point agree**: for every point of a metric space
`Metric.localGeodesicsFrom` and `Published2.Metric.localGeodesicsFrom` are the same subspace of the
space of continuous maps on the unit interval. -/
theorem localGeodesicsFrom_eq (p : X) :
    Metric.localGeodesicsFrom p = Published2.Metric.localGeodesicsFrom p := by
  refine Set.ext fun c => and_comm.trans (and_congr_right fun _ => ?_)
  have hc : (Icc (0 : ℝ) 1).domRestrict (IccExtend zero_le_one c) = c :=
    funext fun t => IccExtend_val _ _ t
  refine ⟨fun ⟨v, h⟩ => ?_, fun ⟨v, h⟩ => ⟨v, (GeodesicSpace.isLocalGeodesicOn_iff _ v _).2 ?_⟩⟩
  · rcases lt_or_ge v 0 with hv | hv
    · have := (GeodesicSpace.isLocalGeodesicOn_iff_of_neg _ hv _).1 h
      have : Subsingleton unitInterval := PreconnectedSpace.trivial_of_discrete
      exact absurd (Subsingleton.elim (0 : unitInterval) 1) zero_ne_one
    · exact ⟨⟨v, hv⟩, hc ▸ (GeodesicSpace.isLocalGeodesicOn_iff _ ⟨v, hv⟩ _).1 h⟩
  · rwa [hc]

/-- **The exponential map**: on the space of the local geodesics that start at a point `p`, the end
point map `Metric.endpoint` is `Published.Geometry.exponentialMap p`. -/
theorem endpoint_eq {p : X} (c : Metric.localGeodesicsFrom p) :
    Metric.endpoint c =
      Published.Geometry.exponentialMap p (Equiv.setCongr (localGeodesicsFrom_eq p) c) :=
  rfl

end Published.Links.LocalGeodesicSpace
