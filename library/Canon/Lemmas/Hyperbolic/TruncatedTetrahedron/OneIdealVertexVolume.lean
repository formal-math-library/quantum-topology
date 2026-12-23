/-
The volume expression of a truncated tetrahedron with one ideal vertex.
-/
import Canon.Lemmas.Hyperbolic.Lobachevsky.Concavity

/-!
# The volume expression of a tetrahedron with one ideal vertex

A tetrahedron with one ideal and three hyperideal vertices, truncated at the latter, has its
ideal vertex at `∞` in the upper half-space model.  It then has dihedral angles `a i` at the three
edges through the ideal vertex, with sum `π`, and `b i` at the edges opposite to them.  Its volume
is a sum of one expression for each of the three vertical edges, a combination of five values of
the Lobachevsky function.

* `Hyperbolic.verticalEdgeTerm`: the expression of one vertical edge.
* `Hyperbolic.oneIdealVertexVolume`: the sum of the three expressions.
-/

noncomputable section

open Real

namespace Hyperbolic

/-- The part of the volume that belongs to a vertical edge with dihedral angle `a`, whose lower
end is a hyperideal vertex with dihedral angles `b` and `c` at the two other edges:
`Λ(a)/2 + ½ ∑ Λ((π - a ± b ± c)/2)`. -/
def verticalEdgeTerm (a b c : ℝ) : ℝ :=
  (lobachevsky a + (lobachevsky ((π - a + b + c) / 2) + lobachevsky ((π - a + b - c) / 2) +
    lobachevsky ((π - a - b + c) / 2) + lobachevsky ((π - a - b - c) / 2))) / 2

/-- The volume expression of a tetrahedron with one ideal vertex and three truncated ones:
`a i` is the angle at the `i`-th edge through the ideal vertex, `b i` the angle at the edge
opposite to it. -/
def oneIdealVertexVolume (a b : Fin 3 → ℝ) : ℝ :=
  verticalEdgeTerm (a 0) (b 1) (b 2) + verticalEdgeTerm (a 1) (b 2) (b 0) +
    verticalEdgeTerm (a 2) (b 0) (b 1)

/-- The expression of a vertical edge is continuous in its three angles. -/
theorem continuous_verticalEdgeTerm {X : Type*} [TopologicalSpace X] {a b c : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous fun x => verticalEdgeTerm (a x) (b x) (c x) := by
  have hΛ := lobachevsky_continuous
  unfold verticalEdgeTerm
  fun_prop

/-- The volume expression is continuous in the angles. -/
theorem continuous_oneIdealVertexVolume {X : Type*} [TopologicalSpace X] {a b : X → Fin 3 → ℝ}
    (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x => oneIdealVertexVolume (a x) (b x) := by
  have h : ∀ {f : X → Fin 3 → ℝ}, Continuous f → ∀ i, Continuous fun x => f x i :=
    fun hf i => (continuous_apply i).comp hf
  exact ((continuous_verticalEdgeTerm (h ha 0) (h hb 1) (h hb 2)).add
    (continuous_verticalEdgeTerm (h ha 1) (h hb 2) (h hb 0))).add
    (continuous_verticalEdgeTerm (h ha 2) (h hb 0) (h hb 1))

end Hyperbolic
