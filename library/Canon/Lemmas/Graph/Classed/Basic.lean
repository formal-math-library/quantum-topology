import Canon.Complexity.Encoding
import Canon.Graph.EdgeList
import Canon.Graph.Planar
import Canon.Lemmas.Graph.EdgeListComponents
import Mathlib.Data.Sym.Sym2.Order

/-!
# Multigraphs with classes of edges, and the Tutte sum with two weights on every edge

The reductions along a hyperbola of the Tutte plane replace every edge of a graph by several
parallel edges or by a path, the number depending on a class of the edge. This file holds the
definitions: edge lists whose edges carry a class, the two single steps (a second edge beside
an edge, an edge cut in two by a new vertex), their iterations, and the rank-nullity sum with a
pair of weights on every edge, in which the two steps compose the weights of the two edges.

* `Graph.Classed r`: a multigraph on `Fin n` given by a list of edges with classes in `Fin r`.
* `Graph.Classed.double`, `Graph.Classed.subdivide`: the two steps.
* `Graph.Classed.thicken`, `Graph.Classed.stretch`, `Graph.Classed.move`: their iterations.
* `Graph.tutteSum`: the Tutte sum with two weights on every edge.
* `Graph.parWeight`, `Graph.serWeight`, `Graph.moveWeight`: the weights of composed edges.
* `Graph.Classed.pottsConn`, `Graph.Classed.pottsForest`: the cluster sums of a multigraph
  with weights of the classes, normalised by the components and by the nullity.
* `Graph.IsPlanarInstance`: the planar instances of the evaluation problem.
-/

namespace Graph

open Complexity Computability

/-- A multigraph on the vertices `Fin n` given by the list of its edges, each with its two ends
and a class in `Fin r`. -/
abbrev Classed (r : ℕ) : Type := Σ n : ℕ, List ((Fin n × Fin n) × Fin r)

namespace Classed

variable {r : ℕ}

/-- The list of the pairs of ends of the edges. -/
def edges (G : Classed r) : List (Fin G.1 × Fin G.1) := G.2.map Prod.fst

/-- The multigraph without the classes, as a list of unordered pairs. -/
def toSym (G : Classed r) : Σ n : ℕ, List (Sym2 (Fin n)) :=
  ⟨G.1, G.2.map fun e => s(e.1.1, e.1.2)⟩

/-- The word of a multigraph with classes: the number of vertices, then for each edge its two
ends and its class, as a list of natural numbers. -/
def code (G : Classed r) : List Γ' :=
  natListCode (G.1 :: G.2.flatMap fun e => [(e.1.1 : ℕ), (e.1.2 : ℕ), (e.2 : ℕ)])

/-- The value of a function of the classes at the class of the `i`-th edge, and `1` when the
list has no `i`-th edge. -/
def weight {R : Type*} [One R] (G : Classed r) (v : Fin r → R) (i : ℕ) : R :=
  (G.2[i]?.map fun e => v e.2).getD 1

/-- A second edge beside the `i`-th edge, with the same ends and the same class, put at the
end of the list. -/
def double (i : ℕ) (G : Classed r) : Classed r :=
  ⟨G.1, G.2 ++ (G.2[i]?).toList⟩

/-- The `i`-th edge `(u, v)` is cut in two by a new vertex `n`: it becomes `(u, n)`, and the
edge `(v, n)` of the same class is put at the end of the list. -/
def subdivide (i : ℕ) (G : Classed r) : Classed r :=
  match G.2[i]? with
  | none => G
  | some e =>
    ⟨G.1 + 1, (G.2.map fun e' => ((e'.1.1.castSucc, e'.1.2.castSucc), e'.2)).set i
        ((e.1.1.castSucc, Fin.last G.1), e.2) ++ [((e.1.2.castSucc, Fin.last G.1), e.2)]⟩

/-- Every edge of class `c` is replaced by `k c` parallel edges (by itself when `k c = 0`). -/
def thicken (k : Fin r → ℕ) (G : Classed r) : Classed r :=
  (List.range G.2.length).foldl (fun H i => (double i)^[G.weight k i - 1] H) G

/-- Every edge of class `c` is replaced by a path of `k c` edges (by itself when
`k c = 0`). -/
def stretch (k : Fin r → ℕ) (G : Classed r) : Classed r :=
  (List.range G.2.length).foldl (fun H i => (subdivide i)^[G.weight k i - 1] H) G

/-- A list of uniform moves applied in order: `(false, k)` replaces every edge by `k` parallel
edges, `(true, k)` by a path of `k` edges. -/
def move (L : List (Bool × ℕ)) (G : Classed r) : Classed r :=
  L.foldl (fun H op => if op.1 then H.stretch fun _ => op.2 else H.thicken fun _ => op.2) G

end Classed

section Sum

variable {R : Type*} [CommRing R]

/-- The Tutte sum of an edge list on `n` vertices with a pair of weights `w i = (p, f)` on the
`i`-th edge: the sum over the sets `A` of edges of
`(a - 1) ^ (r(E) - r(A)) * (b - 1) ^ (|A| - r(A))` times the weights `p` of the edges in `A`
and the weights `f` of the other edges. With all weights `(1, 1)` it is the value at `(a, b)`
of the Tutte polynomial of the multigraph of the list. -/
def tutteSum (a b : R) {n : ℕ} (es : List (Fin n × Fin n)) (w : ℕ → R × R) : R :=
  ∑ A : Finset (Fin es.length),
    (a - 1) ^ ((n - edgeListComponents es Finset.univ) - (n - edgeListComponents es A)) *
      (b - 1) ^ (A.card - (n - edgeListComponents es A)) *
        ((∏ i ∈ A, (w i).1) * ∏ i ∈ Aᶜ, (w i).2)

/-- The pair of weights of two parallel edges taken as one edge. -/
def parWeight (b : R) (w w' : R × R) : R × R :=
  (w.1 * w'.2 + w.2 * w'.1 + (b - 1) * w.1 * w'.1, w.2 * w'.2)

/-- The pair of weights of two edges in series taken as one edge. -/
def serWeight (a : R) (w w' : R × R) : R × R :=
  (w.1 * w'.1, w.1 * w'.2 + w.2 * w'.1 + (a - 1) * w.2 * w'.2)

/-- The pair of weights that a list of uniform moves gives to an edge: the move `(false, k)`
replaces every edge by `k` parallel edges, the move `(true, k)` by a path of `k` edges; the
moves are applied to the graph in the order of the list (`Graph.Classed.move`), so the last
move acts first on the weights `(1, 1)`. -/
def moveWeight (a b : R) (L : List (Bool × ℕ)) : R × R :=
  L.foldr (fun op w => if op.1 then (serWeight a w)^[op.2 - 1] w else (parWeight b w)^[op.2 - 1] w)
    (1, 1)

variable {r : ℕ}

/-- The cluster sum of a multigraph with classes, normalised by the number of components of the
whole graph: the sum over the sets `A` of edges of `q ^ (k(A) - k(E))` times the weights of the
classes of the edges in `A`. At `q = 0` it is the sum over the sets `A` with as many
components as the whole graph. -/
def Classed.pottsConn (q : R) (v : Fin r → R) (G : Classed r) : R :=
  ∑ A : Finset (Fin G.edges.length),
    q ^ (edgeListComponents G.edges A - edgeListComponents G.edges Finset.univ) *
      ∏ i ∈ A, G.weight v i

/-- The cluster sum of a multigraph with classes in its nullity form: the sum over the sets `A`
of edges of `q ^ (|A| - r(A))` times the weights of the classes of the edges in `A`. At `q = 0`
it is the sum over the forests. -/
def Classed.pottsForest (q : R) (w : Fin r → R) (G : Classed r) : R :=
  ∑ A : Finset (Fin G.edges.length),
    q ^ (A.card - (G.1 - edgeListComponents G.edges A)) * ∏ i ∈ A, G.weight w i

end Sum

/-- A multigraph given by a list of unordered pairs is a planar instance when the multigraph of
the list of its pairs, the ends of each in increasing order, is planar. -/
def IsPlanarInstance (G : Σ n : ℕ, List (Sym2 (Fin n))) : Prop :=
  (Code.toGraph (G.2.map fun e => (e.inf, e.sup))).IsPlanar

end Graph
