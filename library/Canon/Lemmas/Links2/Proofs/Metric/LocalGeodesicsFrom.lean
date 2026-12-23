import Canon.Lemmas.Geometry.Metric.HypConvex.GeodesicLifts
import Canon.Published2.Metric.Geodesic

/-!
# The space of the local geodesics from a point

`HypConvex.GeoFrom p` consists of the continuous maps `[0, 1] → X` from the point `p` that are local
geodesics of constant speed, with the uniform distance. It is the official space
`Published2.Metric.localGeodesicsFrom p`.

## Main results

* `Published2.Links.Metric.isGeoOn_iccExtend_iff`: the condition on the maps.
* `Published2.Links.Metric.geoFromIsometryEquiv`: the two spaces.
-/

open Set
open scoped unitInterval

namespace Published2.Links.Metric

variable {X : Type*} [MetricSpace X]

/-- A continuous map from `[0, 1]` is a local geodesic of constant speed in the proofs exactly when
it is an official local geodesic of some speed. -/
theorem isGeoOn_iccExtend_iff {c : C(I, X)} :
    HypConvex.IsGeoOn (IccExtend zero_le_one c) 0 1 ↔
      ∃ v, Published2.Metric.IsLocalGeodesicWith v c := by
  have e (s : I) : IccExtend zero_le_one c s = c s := IccExtend_val _ _ s
  constructor
  · rintro ⟨L, hL, h⟩
    refine ⟨⟨L, hL⟩, fun r => ?_⟩
    obtain ⟨δ, hδ, h⟩ := h r r.2
    refine ⟨_, Metric.ball_mem_nhds r hδ, fun s hs t ht => ?_⟩
    rw [← e, ← e]
    exact h s s.2 t t.2 hs ht
  · rintro ⟨L, h⟩
    refine ⟨L, L.2, fun r hr => ?_⟩
    obtain ⟨U, hU, h⟩ := h ⟨r, hr⟩
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨δ, hδ, fun s hs t ht hsr htr => ?_⟩
    rw [e ⟨s, hs⟩, e ⟨t, ht⟩]
    exact h ⟨s, hs⟩ (hδU hsr) ⟨t, ht⟩ (hδU htr)

/-- **The space of the local geodesics from a point** is the official one, with its distance. -/
def geoFromIsometryEquiv (p : X) :
    HypConvex.GeoFrom p ≃ᵢ Published2.Metric.localGeodesicsFrom p where
  toEquiv := Equiv.subtypeEquivRight fun _ =>
    and_comm.trans (and_congr_right fun _ => isGeoOn_iccExtend_iff)
  isometry_toFun _ _ := rfl

end Published2.Links.Metric
