import Canon.Lemmas.FloerAnalysis.HAT.CodeCount

/-!
# Domains of index one that are polygons

For the count of a nice diagram the proofs ask that every positive domain of index one be an empty
bigon or an empty square.  These are the official empty polygons.

## Main results

* `Published2.Links.FloerAnalysis.indexOneDomainsArePolygons_iff`
-/

open FloerAnalysis HeegaardFloer Set

namespace Published2.Links.FloerAnalysis

/-- The condition of the proofs on the domains of index one,
`FloerAnalysis.CodeCells.IndexOneDomainsArePolygons`, says that every positive domain of index one
that avoids the basepoints is an official empty polygon, `FloerAnalysis.IsEmptyPolygon`, with two or
four vertices. -/
theorem indexOneDomainsArePolygons_iff (D : PointedDiagram) :
    CodeCells.IndexOneDomainsArePolygons D ↔
      ∀ (x y : D.Generator)
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) f,
        IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
        IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
        (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p) →
        IsEmptyPolygon (range ∘ D.lower) (range ∘ D.upper) D.w 1 x.1 y.1 f ∨
          IsEmptyPolygon (range ∘ D.lower) (range ∘ D.upper) D.w 2 x.1 y.1 f := by
  refine forall₄_congr fun x y φ f => forall_congr' fun hd => forall_congr' fun hw =>
    forall₂_congr fun _ _ => ?_
  exact or_congr (and_iff_left ⟨φ, hd, hw⟩).symm (and_iff_left ⟨φ, hd, hw⟩).symm

end Published2.Links.FloerAnalysis
