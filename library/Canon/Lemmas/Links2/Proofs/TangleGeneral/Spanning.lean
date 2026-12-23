import Canon.Published2.ActiveMap
import Canon.TangleGeneral.DimensionZero.Proofs.Cuts

/-!
# Spanning maps of multi-indices are the active ones

In the proofs on configurations of points a map of multi-indices spans every direction,
`TangleGeneral.DimensionZero.IsSpanning`, when it hits the first and the last division points.
These are the official active morphisms of tuples, `Published2.IsActive`.

## Main results

* `Published2.Links.SpanningMaps.isSpanning_iff_isActive`
-/

namespace Published2.Links.SpanningMaps

/-- For all multi-indices the spanning maps are the active morphisms. -/
theorem isSpanning_iff_isActive {d : ℕ} {K L : Fin d → SimplexCategory} (g : K ⟶ L) :
    TangleGeneral.DimensionZero.IsSpanning g ↔ IsActive g :=
  Iff.rfl

end Published2.Links.SpanningMaps
