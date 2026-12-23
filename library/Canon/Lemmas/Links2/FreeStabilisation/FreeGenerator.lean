import Canon.Lemmas.FloerAnalysis.Grid.TorusDiagram
import Canon.Lemmas.FloerAnalysis.Grid.TorusStates
import Canon.Lemmas.Links2.FreeStabilisation.Pair
import Canon.Published2.FreeStabilisation.Basic

/-!
# A free pair of circles on a diagram with a generator

## Main statements

* `Published2.Links.exists_isFree_generator`.
-/

namespace Published2.Links

open Set FloerAnalysis Published2.FreeStabilisation

/-- Some pointed diagram with a generator, here that of a grid diagram with two rows, has a free new
pair of circles. -/
theorem exists_isFree_generator :
    ∃ (D : PointedDiagram) (P : NewPair D), P.IsFree ∧ Nonempty D.Generator := by
  let D := FloerAnalysis.Grid.torusDiagram ⟨1, Equiv.swap (0 : Fin 2) 1, by decide⟩ two_ne_zero
  have hp : FloerAnalysis.Grid.squareCentre 2 0 1 ∉
      (⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w := by
    rintro (h | ⟨m, h⟩)
    · exact FloerAnalysis.Grid.squareCentre_notMem (0 : Fin 2) 1 h
    · obtain ⟨rfl, h1⟩ := FloerAnalysis.Grid.squareCentre_inj h
      exact absurd h1 (by decide)
  obtain ⟨a, b, ha, hb, hab, h2, hφ⟩ := exists_freePair D hp
  exact ⟨D, ⟨a, b, _, ha, hb, hab⟩, ⟨h2, hφ⟩, ⟨FloerAnalysis.Grid.gridGenerators 2 1⟩⟩

end Published2.Links
