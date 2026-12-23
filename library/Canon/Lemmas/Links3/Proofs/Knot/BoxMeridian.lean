import Canon.Lemmas.Links3.Proofs.Knot.ArcMeridian

/-!
# The meridian of a box below a strand

The meridian of a small box below one strand of a link of period one is the class of the loops that
cross the box from right to left.  It is the official meridian of the arc of this strand.

## Main results

* `Published3.Links.ArcMeridian.isArcMeridian_iff_eq_boxMeridian`.
-/

open scoped Manifold
open Real

namespace Published3.Links.ArcMeridian

/-- An element of the group of a link is the official meridian of the arc over a box exactly if it
is the meridian of the box. -/
theorem isArcMeridian_iff_eq_boxMeridian {n : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {i : Fin n} (S : L.toPeriodOne.SimpleBox i)
    {p : L.toPeriodOne.complement} (hp : p ∈ S.carrier) (hs : S.side p = 0) {x : L.complement}
    (hx : complementPeriodOne L x ∈ L.toPeriodOne.upperRegion)
    (g : FundamentalGroup L.complement x) :
    IsArcMeridian L i (2 * π * S.param p) g ↔ groupPeriodOne L x g = S.meridian hx := by
  rw [← isMeridianLoop_iff S hp hs]
  exact ⟨fun h => h.unique (S.isMeridianLoop_meridian hx),
    fun h => h ▸ S.isMeridianLoop_meridian hx⟩

end Published3.Links.ArcMeridian
