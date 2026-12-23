/-
The Heegaard diagram of a grid diagram: the notion of the proofs and the official one.
-/
import Canon.Lemmas.FloerAnalysis.Grid.HatComplexTilde
import Canon.Published2.Grid.HeegaardDiagram

/-!
# The Heegaard diagram and the black dots of a grid diagram

The proofs build the pointed Heegaard diagram of a grid diagram on the torus of two angles,
`FloerAnalysis.Grid.torusDiagram`, and collect the middles of the squares with an `X` in the set
`FloerAnalysis.Grid.blackPoints`.

## Main results

* `Published2.Links.GridTorusDiagram.torusDiagram_eq`: the Heegaard diagrams agree.
* `Published2.Links.GridTorusDiagram.coe_blackPoints`: the set consists of the official black dots.
-/

namespace Published2.Links.GridTorusDiagram

variable {n : ℕ} (G : Grid.Diagram n)

/-- **The Heegaard diagrams of a grid diagram agree**, for every grid number other than zero: the
torus, the horizontal and vertical circles and the basepoints are the same. -/
theorem torusDiagram_eq [NeZero n] :
    FloerAnalysis.Grid.torusDiagram G (NeZero.ne n) = ToroidalGrid.torusDiagram G :=
  rfl

/-- The set `blackPoints G` of the proofs consists of the official black dots of `G`, for every grid
diagram. -/
theorem coe_blackPoints :
    (FloerAnalysis.Grid.blackPoints G : Set HeegaardFloer.AngleTorus) =
      Set.range (ToroidalGrid.blackDot G) := by
  classical
  rw [FloerAnalysis.Grid.blackPoints, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rfl

end Published2.Links.GridTorusDiagram
