import Canon.Lemmas.Grid.GridCurve

/-!
# The link of a grid diagram and the links that the diagram presents

`Grid.Diagram.gridLink` is one particular link in `ℝ³` drawn by a grid diagram: its components are
standard curves through one chosen column each. `Grid.Diagram.PresentsAt` says of any link in the
3-sphere that the diagram presents it, with one marked column on each component. The presented
links are exactly the links isotopic to the particular one.

## Main results

* `Published.Links.GridLink.presentsAt_iff`: a grid diagram presents a link through given columns
  exactly when the link is isotopic to the standard link through these columns.
* `Published.Links.GridLink.presents_iff`: the same without marked columns.
-/

open scoped Manifold ContDiff

namespace Published.Links.GridLink

variable {n l : ℕ}

/-- **The standard link of a grid diagram is the link that the diagram presents**: a link `K` in the
3-sphere satisfies `Grid.Diagram.PresentsAt` for a grid diagram and marked columns if and only if
the columns mark every component of the diagram once and `K` is isotopic to the image in the
3-sphere of the link `Grid.Diagram.gridLink` through these columns. -/
theorem presentsAt_iff (G : Grid.Diagram n) (start : Fin l → Fin n)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l) :
    G.PresentsAt start K ↔ ∃ h : Function.Injective (G.comp ∘ start),
      Function.Surjective (G.comp ∘ start) ∧ (G.gridLink start h).toSphere.IsotopicB K :=
  ⟨fun h => ⟨h.bijective.1, h.bijective.2, h.isotopic_gridLink⟩, fun ⟨h₁, h₂, h⟩ =>
    (Grid.Diagram.presentsAt_iff_isotopic_gridLink ⟨h₁, h₂⟩).2 h⟩

/-- A grid diagram presents the image of its standard link in the 3-sphere, whenever the chosen
columns lie on different components and on every component. -/
theorem presentsAt_gridLink (G : Grid.Diagram n) (start : Fin l → Fin n)
    (h : Function.Bijective (G.comp ∘ start)) :
    G.PresentsAt start (G.gridLink start h.1).toSphere :=
  (presentsAt_iff G start _).2 ⟨h.1, h.2, .refl _⟩

/-- A link in the 3-sphere satisfies `Grid.Diagram.Presents` for a grid diagram if and only if it
is isotopic to a link `Grid.Diagram.gridLink` of the diagram, for some choice of one column on each
component. -/
theorem presents_iff (G : Grid.Diagram n)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l) :
    G.Presents K ↔ ∃ (start : Fin l → Fin n) (h : Function.Bijective (G.comp ∘ start)),
      (G.gridLink start h.1).toSphere.IsotopicB K := by
  rw [Grid.Diagram.presents_iff_exists_presentsAt]
  exact exists_congr fun start => (presentsAt_iff G start K).trans
    ⟨fun ⟨h₁, h₂, h⟩ => ⟨⟨h₁, h₂⟩, h⟩, fun ⟨h, h'⟩ => ⟨h.1, h.2, h'⟩⟩

end Published.Links.GridLink
