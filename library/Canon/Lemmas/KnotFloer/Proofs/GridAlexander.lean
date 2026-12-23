/-
The Euler characteristic of the grid homology of a link and its Alexander–Conway polynomial.
-/
import Canon.Grid.Moves.Proofs
import Canon.Lemmas.Burau.Rep
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Grid.BraidWordParity
import Canon.Lemmas.Grid.ConwayBraidWord
import Canon.Lemmas.Grid.SpinSign
import Canon.Lemmas.Grid.StateSumAlexander
import Canon.Lemmas.Supplements.KnotFloer.LinkAlexander
import Canon.Lemmas.KnotFloer.EulerAlgebra
import Canon.Lemmas.KnotFloer.EulerCharacteristic

/-!
# The Euler characteristic of grid homology

The graded Euler characteristic `χ` of the hat grid homology of a grid diagram `G` of grid number
`n`, whose link has `l` components, satisfies `χ(t) (1 - t⁻¹)^(n - l) = (-1)^(l - 1) Z(t)`, where
`Z` is the sum of `(-1)^M(x) t^A(x)` over the grid states.  The state sum is a determinant, and up
to a unit and a power of `t^(1/2) - t^(-1/2)` it is the Alexander determinant of the Burau matrix
of the braid that is read off the grid diagram.  The link is the closure of this braid, so the
Conway polynomial of every diagram of the link is the one that the Burau matrix gives.

## Main statements

* `KnotFloer.mapDomain_gradedEulerChar_eq_symmetrizedAlexander`: `χ` is `(T^(-1/2) - T^(1/2))^(l - 1)`
  times the Alexander–Conway polynomial.
-/

noncomputable section

open scoped Manifold

open LaurentPolynomial

namespace KnotFloer

/-- **The Euler characteristic of grid homology** is `(T^(-1/2) - T^(1/2))^(l - 1)` times the
Alexander–Conway polynomial of the link. -/
theorem mapDomain_gradedEulerChar_eq_symmetrizedAlexander {l n : ℕ} (hl : 1 ≤ l)
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l} {G : Grid.Diagram n}
    (hG : G.Presents L) (S : Grid.SignAssignment n)
    (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c}) {D : Diagram.PD} {o : D.Orientation}
    (hD : D.IsDiagramOfSphere o L) :
    AddMonoidAlgebra.mapDomain (fun i : ℤ => 2 * i) (Module.gradedEulerChar ℤ fun e i : ℤ =>
        hatHomology G S u ((e : ℚ) - ((l : ℚ) - 1) / 2) i) =
      (T (-1) - T 1 : ℤ[T;T⁻¹]) ^ (l - 1) * LinkPoly.symmetrizedAlexander D o :=
  Supplements.KnotFloer.mapDomain_gradedEulerChar_hatHomology hl hG S u hD

end KnotFloer

end
