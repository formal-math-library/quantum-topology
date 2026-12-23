import Canon.Lemmas.Diagram.ComponentEquiv
import Canon.Lemmas.Diagram.MarkingLinking
import Canon.Lemmas.Knot.PolygonChain.Linking

/-!
# Linking numbers of integer polygons and of diagrams

For a link of integer polygons with a regular projection the signs of the crossings at which one
polygon passes over another one are added up edge by edge.  The sum is the official linking number
of the two components, read off any oriented diagram of the link.

## Main results

* `Published3.Links.PolygonLinking.exists_equiv_linking_eq_crossingSum`: the two counts agree.
-/

open scoped Manifold

open Diagram Knot Knot.PolygonChain PolyLink

namespace Published3.Links.PolygonLinking

/-- **The two linking numbers agree.**  Let the projection of an embedded link of integer polygons
be regular, and let `P` be an oriented diagram of the smooth links near it.  The components of `P`
correspond to the polygons in such a way that the linking number of two different components in `P`
is the sum of the signs of the crossings at which the first polygon passes over the second. -/
theorem exists_equiv_linking_eq_crossingSum {n : ℕ} {s : ℝ} (hs : 0 < s) {S : List (List Point)}
    (hlen : S.length = n) (hS : (polyLink n s S).Embedded) (hG : IsGeneric S)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hL : IsRoundedBy (polyLink n s S) L) {P : PD}
    {o : P.Orientation} (hP : P.IsDiagramOf o L) :
    ∃ e : P.Component ≃ Fin n, ∀ a b, a ≠ b →
      P.linking o a b = crossingSum (S.getD (e a) []) (S.getD (e b) []) := by
  obtain ⟨D, ⟨comp, par, hm⟩, L', hiso, hD⟩ := hP
  obtain ⟨e, he⟩ := hm.exists_componentEquiv
  refine ⟨e, fun a b hab => ?_⟩
  rw [hm.linking_eq hD e he hab, ← hiso.linkingNumber_eq]
  exact linkingNumber_eq_crossingSum hs hlen hS hG hL (e.injective.ne hab)

end Published3.Links.PolygonLinking
