/-
Every contact structure has a contact diagram of positive genus.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.Proofs.Books
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.DiagramAtPoint
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Frame.Proofs.PageGenus
import Canon.Lemmas.Surface.TypeGenus

/-!
# Contact diagrams of positive genus

A contact structure is supported by an open book whose page has positive genus and one boundary
circle.  The page is cut into a disc along twice as many arcs as its genus, and their number is the
genus of the contact diagram.

## Main result

* `FurtherProofs.ContactClass.exists_isContactDiagram_genus_pos`: a diagram of positive genus.
-/

open FloerAnalysis FarFloer.Contact HeegaardFloer Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- **Contact diagrams of positive genus.**  Every positive contact structure has a contact diagram
of positive genus with a given basepoint. -/
theorem exists_isContactDiagram_genus_pos {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hα : IsContactForm o α) (w : M) :
    ∃ (D : AnalyticDiagram (-o)) (x : D.Generator), 0 < D.genus ∧ D.inclusion D.basepoint = w ∧
      IsContactDiagram o α D x := by
  obtain ⟨K, ρ, g, hK, hg, hP, hw⟩ := exists_supportingOpenBook_off hα 1 w
  obtain ⟨hn, hB, -⟩ := id hK
  obtain ⟨hsm, -, T, hT, hρ⟩ := id hB
  obtain ⟨H, -, hHa, hH, hHT⟩ := exists_pageTurn hsm hρ
  obtain ⟨d, F, δ, Q, a, hF, hQ, g', hd, hg'⟩ := exists_arcBasis hn hT hsm hρ
  -- the number of strips is twice the genus of the page
  let X : BasedThreeManifold := ⟨M, o, w⟩
  obtain ⟨S⟩ := nonempty_bindingSurgery (X := X) hB hw
  obtain ⟨e, rfl, he⟩ := IsStripBook.exists_isOfType_fibration (X := X)
    ⟨hn, hB, hT, hρ, hF, ⟨Q, a, hQ⟩, g', hd, hg'⟩ S
  obtain rfl := (isOfType_fibration (X := X) hB hP S).genus_unique he
  -- the diagram of the strips
  obtain ⟨v, hv⟩ := exists_basepoint hF hQ
  obtain ⟨c, D, F', hD, -, hD'⟩ := exists_isBookDiagram o hn hsm hρ hHa hH hHT hF hQ hd hg' hv
  obtain ⟨x, -, hx, -, -⟩ := hD'.exists_isContactDiagram hK hH
  obtain ⟨D₁, x₁, h₁, hw₁, hx₁, -⟩ := exists_moved_isContactDiagram hx w
  exact ⟨D₁, x₁, by omega, hw₁, hx₁⟩

end FurtherProofs.ContactClass

end
