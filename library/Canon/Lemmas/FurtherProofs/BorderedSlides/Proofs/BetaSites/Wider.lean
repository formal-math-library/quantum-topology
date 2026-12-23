/-
Sets about two circles of the capped surface that a further set contains.
-/
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.Stage

/-!
# Wider sets

A strip between two free circles is tracked in a closed set of the capped surface.  When the strip
is lengthened, a wider set takes its place: it ends only at the two circles and at a rim off the
first set.

## Main definitions

* `FurtherProofs.BorderedSlides.IsWider`: the wider sets.
-/

open Set BorderedFloer BorderedFloer.Gluing FurtherProofs.BorderedNice

namespace FurtherProofs.BorderedSlides

/-- A closed set `K'` with connected complement that contains the set `K` about the circles `i` and
`j` and ends only at these and at a rim off `K`. -/
structure IsWider {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
    {H : AnalyticBorderedDiagram Z} (b₀ : Fin H.genus → Circle → Capped C H) (i j : Fin H.genus)
    (K K' : Set (Capped C H)) : Prop where
  /-- The set is larger. -/
  subset : K ⊆ K'
  /-- It is on the side of the diagram. -/
  subset_outer : K' ⊆ outer C H
  /-- It is closed. -/
  isClosed : IsClosed K'
  /-- Its complement is connected. -/
  isPreconnected_compl : IsPreconnected K'ᶜ
  /-- The two circles are in the smaller set. -/
  circles_subset : range (b₀ i) ∪ range (b₀ j) ⊆ K
  /-- The larger set ends at the two circles and at a rim. -/
  exists_rim : ∃ T, IsClosed T ∧ Disjoint K T ∧ frontier K' ⊆ range (b₀ i) ∪ range (b₀ j) ∪ T

end FurtherProofs.BorderedSlides
