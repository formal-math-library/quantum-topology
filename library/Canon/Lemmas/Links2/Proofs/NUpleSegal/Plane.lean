import Canon.Lemmas.Links2.Proofs.NUpleSegal.Local
import Canon.Published2.PartialCompleteness
import Canon.TangleGeneral.Values.Proofs.Plane

/-!
# Planes of a target

The proofs read a target in two adjacent directions. There it is a plane,
`TangleGeneral.Values.IsPlane`: a fibrant 2-fold Segal space that is complete in its second
direction.

## Main result

* `Published2.Links.NUpleSegal.isPlane_iff`
-/

open TangleGeneral (Local.Diagram Values.IsPlane)

namespace Published2.Links.NUpleSegal

/-- The planes of the proofs are the fibrant 2-fold Segal spaces that are complete after the first
direction. -/
theorem isPlane_iff {Y : Local.Diagram 2} :
    Values.IsPlane Y ↔ PartialCompleteness.IsCompleteAfter 1 Y := by
  refine ⟨fun h => ⟨isInjectivelyFibrant_iff.1 h.fibrant, h.segal, fun i hi => ?_⟩, fun h =>
    ⟨isInjectivelyFibrant_iff.2 h.isFibrant, h.isNFoldSegal, h.satisfiesCSS 1 le_rfl⟩⟩
  obtain rfl : i = 1 := by omega
  exact h.complete

end Published2.Links.NUpleSegal
