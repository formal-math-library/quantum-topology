/-
The regular points of a gluing of panels.
-/
import Canon.Lemmas.Links2.Proofs.HalfTranslation.Prongs

/-!
# Regular points

`Surface.Panels.IsNatural` singles out the points of a glued surface around which the coordinates of
the panels fit together to a chart.  In the official terms these are the points with two prongs,
where the cone angle is `2 π`.

## Main results

* `Published2.Links.HalfTranslation.isNatural_iff_hasProngs`
-/

open Filter Topology
open Published2.HalfTranslation

namespace Published2.Links.HalfTranslation

variable {D : Type} [TopologicalSpace D]

/-- **The natural points are the points with two prongs.**  The coordinates of the panels fit
together around a point of the glued surface exactly when the cone angle at it is `2 π`. -/
theorem isNatural_iff_hasProngs [Finite D] [DiscreteTopology D] (P : Surface.Panels D)
    (x : P.Space) : P.IsNatural x ↔ HasProngs (naturalCharts P) id x 2 := by
  constructor
  · rintro ⟨e, hx, he⟩
    refine ⟨e.transHomeomorph (Homeomorph.subRight (e x)), hx, sub_self _,
      fun e' he' y hy' hy => ?_⟩
    obtain ⟨σ, c, h⟩ := Surface.Panels.AffineAt.exists_eventually_eq (A := LinearMap.id)
      Function.injective_id (he y hy) (he' y hy')
    refine ⟨((σ : ℤ) : ℂ) * e x + c, ?_⟩
    filter_upwards [h] with w hw
    rcases Int.units_eq_one_or σ with rfl | rfl
    · simp [hw]
    · simp [hw]
      ring
  · intro h
    by_contra hx
    obtain ⟨u, rfl⟩ := P.exists_spot_of_not_isNatural hx
    obtain ⟨η, hη⟩ := P.exists_isRadius u
    exact hx (hη.isNatural_center ((hasProngs_iff P u 2).1 h).symm)

end Published2.Links.HalfTranslation
