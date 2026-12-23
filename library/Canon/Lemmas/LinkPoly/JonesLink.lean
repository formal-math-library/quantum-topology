/-
The Jones polynomial of a link does not depend on the diagram.
-/
import Canon.Lemmas.LinkPoly.JonesInvariance
import Canon.Lemmas.Reidemeister.Assembly
import Canon.Lemmas.Diagram.Presents

/-!
# The Jones polynomial of a link

Two oriented diagrams of one link in `ℝ³` are related by relabellings and oriented Reidemeister
moves, and the Jones polynomial of a diagram does not change under these.  Hence the Jones
polynomial of a diagram of a link depends only on the link, and only on its isotopy class.

* `LinkPoly.jones_eq_of_isDiagramOf`: two diagrams of a link have the same Jones polynomial.
* `LinkPoly.jones_eq_of_isDiagramOf_of_isotopic`: so have diagrams of isotopic links.
* `LinkPoly.jonesAt_eq_of_isDiagramOf`: two diagrams of a link have the same value of the Jones
  polynomial at a unit of a commutative ring.
-/

open scoped Manifold

namespace LinkPoly

open Diagram

variable {n : ℕ} {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {D D' : PD} {o : D.Orientation} {o' : D'.Orientation}

/-- The value of the Jones polynomial at a unit of a commutative ring is the same on two oriented
diagrams of one link. -/
theorem jonesAt_eq_of_isDiagramOf {R : Type*} [CommRing R] (x : Rˣ) (h : D.IsDiagramOf o L)
    (h' : D'.IsDiagramOf o' L) : jonesAt x D o = jonesAt x D' o' :=
  jonesAt_eq_of_orientedReidemeisterEquivalent x (X := ⟨D, o⟩) (Y := ⟨D', o'⟩)
    (h.orientedReidemeisterEquivalent h')

/-- **The Jones polynomial is an invariant of oriented links.**  Two oriented diagrams of one link
in `ℝ³` have the same Jones polynomial. -/
theorem jones_eq_of_isDiagramOf (h : D.IsDiagramOf o L) (h' : D'.IsDiagramOf o' L) :
    jones D o = jones D' o' :=
  jones_eq_of_orientedReidemeisterEquivalent (X := ⟨D, o⟩) (Y := ⟨D', o'⟩)
    (h.orientedReidemeisterEquivalent h')

/-- Oriented diagrams of isotopic links in `ℝ³` have the same Jones polynomial. -/
theorem jones_eq_of_isDiagramOf_of_isotopic (hi : L.IsotopicB L') (h : D.IsDiagramOf o L)
    (h' : D'.IsDiagramOf o' L') : jones D o = jones D' o' :=
  jones_eq_of_isDiagramOf (h.of_isotopic hi) h'

end LinkPoly
