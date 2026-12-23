import Canon.Lemmas.Links2.Hyperbolic.Perpendicular
import Canon.Published2.Hyperbolic.GeodesicProjection

/-!
# The nearest point of a geodesic line

The value of the projection to a geodesic line is the only nearest point of the line.
-/

namespace Published2.Hyperbolic

open _root_.Hyperbolic

/-- The projection of `p` to the geodesic line `L` is the point of `L` nearest to `p`. -/
theorem geodesicProjection_eq_iff (L : {L : Set UpperHalfSpace // IsGeodesicLine L})
    (p q : UpperHalfSpace) :
    geodesicProjection L p = q ↔ q ∈ L.1 ∧ ∀ r ∈ L.1, dist p q ≤ dist p r := by
  have h := existsUnique_nearest L.2 p
  have h' := @Classical.epsilon_spec _ (fun q => q ∈ L.1 ∧ ∀ r ∈ L.1, dist p q ≤ dist p r) h.exists
  exact ⟨fun e => e ▸ h', h.unique h'⟩

end Published2.Hyperbolic
