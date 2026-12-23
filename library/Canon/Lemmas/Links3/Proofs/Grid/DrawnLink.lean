/-
The links presented by a grid diagram are those isotopic to the link that it draws.
-/
import Canon.Lemmas.Links3.Proofs.Grid.Presents

/-!
# The link drawn by a grid diagram

`Canon.GridDiagram.link` is one link of `ℝ³` for every grid diagram, drawn by explicit curves.  The
official `Grid.Diagram.Presents` is a relation between grid diagrams and links of the 3-sphere.  It
holds exactly for the links that are isotopic to the image of the drawn link, with a suitable
numbering of the components.
-/

open scoped Manifold

namespace Published3.Links

variable {n l : ℕ} (G : Canon.GridDiagram n)

/-- A grid diagram presents a link of the 3-sphere if and only if the link is isotopic to the one
that the diagram draws, for some numbering `f` of its components. -/
theorem presents_iff_exists_isotopicB_link
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l} :
    (gridDiagram G).Presents K ↔ ∃ f : Fin l ≃ Fin G.link.numComponents,
      (Knot.Link.ofPeriodOne G.link f).toSphere.IsotopicB K := by
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := (presents_ofPeriodOne_link G (finCongr h.card_eq.symm)).equivalent h
    exact ⟨σ.trans (finCongr h.card_eq.symm), hσ⟩
  · rintro ⟨f, hf⟩
    exact (presents_ofPeriodOne_link G f).of_isotopic hf

end Published3.Links
