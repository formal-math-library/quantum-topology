import Canon.Lemmas.FloerAnalysis.Grid.TorusDiagram

/-!
# A point off the circles and basepoints of a pointed diagram

## Main statements

* `Published2.Links.exists_notMem_pointedDiagram`.
-/

namespace Published2.Links

open Set FloerAnalysis

/-- Some pointed diagram, here that of a grid diagram with two rows, has a point off its circles and
basepoints. -/
theorem exists_notMem_pointedDiagram : ∃ (D : PointedDiagram) (p : D.Surface),
    p ∉ (⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w := by
  refine ⟨FloerAnalysis.Grid.torusDiagram ⟨1, Equiv.swap (0 : Fin 2) 1, by decide⟩ two_ne_zero,
    FloerAnalysis.Grid.squareCentre 2 0 1, ?_⟩
  rintro (h | ⟨m, h⟩)
  · exact FloerAnalysis.Grid.squareCentre_notMem (0 : Fin 2) 1 h
  · obtain ⟨rfl, h1⟩ := FloerAnalysis.Grid.squareCentre_inj h
    exact absurd h1 (by decide)

end Published2.Links
