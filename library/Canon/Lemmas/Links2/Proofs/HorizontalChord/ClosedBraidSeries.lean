/-
The series of unframed chord diagrams of a closed braid.
-/
import Canon.Bridge.Proofs.Braid.Pure
import Canon.Lemmas.Links2.Proofs.HorizontalChord.BraidRepresentation
import Canon.Lemmas.Links2.Proofs.HorizontalChord.ClosedBraid
import Canon.Published2.ClosedBraid.Series

/-!
# The series of a closed braid

The proofs give a series of unframed chord diagrams on a circle to every closed braid.  If the
closed braid is a knot, it is the official series of the closed braid, for framed diagrams on any
number of circles, followed by the projection to unframed diagrams.  If not, it is zero.

## Main results

* `Published2.Links.HorizontalChord.unframedSeriesEquiv_closureSeries`: the series of a knot.
* `Published2.Links.HorizontalChord.closureSeries_eq_zero`: the value if there are several circles.
-/

noncomputable section

namespace Published2.Links.HorizontalChord

open Canon.FiniteType Canon.FiniteType.StrandBlocks

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : Canon.FreeSeries R (Fin 2)} {n : ℕ}

/-- **The series of a closed braid** that is a knot: for a Drinfeld series, the series of the proofs
is the official series of the closed braid, followed by the projection to unframed diagrams. -/
theorem unframedSeriesEquiv_closureSeries (hΦ : IsDrinfeldSeries Φ) (β : Braid.BraidGroup n)
    {j : Fin n} (hb : ∀ i, ∃! c : Fin 1,
      (Braid.BraidGroup.toPerm n β).SameCycle ((fun _ => j) c) i) :
    CircleAlgebra.unframedSeriesEquiv R (closureSeries hΦ (Bridge.Braid.groupEquiv n β)) =
      ChordSeries.unframeSeries R 1
        (ClosedBraid.series ((isDrinfeldSeries_iff Φ).1 hΦ) β (fun _ => j) hb) := by
  rw [closureSeries, Braid.toPerm_groupEquiv, unframedSeriesEquiv_closingSeries hΦ hb,
    seriesEquiv_braidSeries, ClosedBraid.series]
  exact congrArg (fun u => ChordSeries.unframeSeries R 1 (ClosedBraid.closing u _ _ hb _))
    (Units.ext rfl)

/-- The series of the proofs is zero if the closed braid is not a knot. -/
theorem closureSeries_eq_zero (hΦ : IsDrinfeldSeries Φ) (β : Braid.BraidGroup n)
    (hβ : ¬∃ j, ∀ i, (Braid.BraidGroup.toPerm n β).SameCycle j i) :
    closureSeries hΦ (Bridge.Braid.groupEquiv n β) = 0 := by
  rw [closureSeries, Braid.toPerm_groupEquiv, closingSeries, dif_neg]
  exact fun h => hβ ⟨⟨0, h.1⟩, h.2 _⟩

end Published2.Links.HorizontalChord

end
