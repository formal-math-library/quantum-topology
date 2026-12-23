/-
The Gauss sum of the Tutte polynomial at `(-1, -1)`, in polynomial time.
-/
import Canon.Lemmas.Graph.TutteNegOne
import Canon.Lemmas.JonesCounting.GaussFourPolyTime

/-!
# The Gauss sum of the point `(-1, -1)` in polynomial time

The value of the Tutte polynomial of an edge list at `(-1, -1)` is read from the code
`Graph.negOneGauss` (`Graph.intCast_mul_two_pow_eq_codeVal_negOneGauss`). This file shows that
the list of the doubled edges and the code are computed in polynomial time from the number of
the vertices in unary and the list of the edges.
-/

namespace Graph

open Complexity JonesCounting

/-- The doubled edges are computed in polynomial time from the number of the vertices in unary
and the list of the edges. -/
theorem polyTime_doubledEdges :
    PolyTime fun p : List Unit × List (ℕ × ℕ) => doubledEdges p.1.length p.2 := by
  unfold doubledEdges doubledEdge
  fun_prop

/-- The code of the Gauss sum of the point `(-1, -1)` is computed in polynomial time from the
number of the vertices in unary and the list of the edges. -/
theorem polyTime_negOneGauss :
    PolyTime fun p : List Unit × List (ℕ × ℕ) => negOneGauss p.1.length p.2 := by
  have h : PolyTime fun p : List Unit × List (ℕ × ℕ) =>
      (doubledEdges p.1.length p.2, p.1 ++ p.1) :=
    polyTime_doubledEdges.prodMk (PolyTime.fst'.append PolyTime.fst')
  exact (polyTime_gaussFour.comp (polyTime_lapFour.comp h)).congr fun p => by
    simp only [negOneGauss, List.length_append]

end Graph
