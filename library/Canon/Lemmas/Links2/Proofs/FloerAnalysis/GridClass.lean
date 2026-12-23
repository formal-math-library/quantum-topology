import Canon.Lemmas.FloerAnalysis.Grid.RectangleDiskCount
import Canon.Lemmas.FloerAnalysis.Grid.TorusDiagram
import Canon.Lemmas.FloerAnalysis.Grid.TorusStates

/-!
# Classes of discs between grid states

The proofs about holomorphic discs on the torus of a grid diagram write
`FloerAnalysis.Grid.GridClass` for the classes of discs between two grid states.  These are the
official classes of Whitney disks `HeegaardFloer.WhitneyClass` between two points of the symmetric
product of the torus.

## Main results

* `gridClass_eq`: the two notions agree for the tori of the grid circles and the tuples of points of
  the states.
* `gridClass_eq_torusDiagram`: they agree for the pointed diagram of a grid diagram, whose
  generators are the grid states.
-/

open HeegaardFloer Set

namespace Published2.Links.GridClass

variable {n : ℕ} (x y : _root_.Grid.State n)

/-- The classes of discs from a grid state to another are the official homotopy classes of Whitney
disks from the unordered tuple of points of the first to that of the second, for the torus of the
horizontal and the torus of the vertical grid circles, for all grid numbers and states. -/
theorem gridClass_eq :
    FloerAnalysis.Grid.GridClass n x y =
      WhitneyClass (torus (range ∘ FloerAnalysis.Grid.horizontal n))
        (torus (range ∘ FloerAnalysis.Grid.vertical n))
        (SymmetricProductSpace.mk (FloerAnalysis.Grid.stateTuple n x))
        (SymmetricProductSpace.mk (FloerAnalysis.Grid.stateTuple n y)) :=
  rfl

/-- The classes of discs between two grid states are the official classes of Whitney disks between
the corresponding generators of the pointed diagram of any grid diagram of this grid number. -/
theorem gridClass_eq_torusDiagram (G : _root_.Grid.Diagram n) (hn : n ≠ 0) :
    FloerAnalysis.Grid.GridClass n x y =
      WhitneyClass (torus (range ∘ (FloerAnalysis.Grid.torusDiagram G hn).lower))
        (torus (range ∘ (FloerAnalysis.Grid.torusDiagram G hn).upper))
        (FloerAnalysis.Grid.gridGenerators n x).1 (FloerAnalysis.Grid.gridGenerators n y).1 :=
  rfl

end Published2.Links.GridClass
