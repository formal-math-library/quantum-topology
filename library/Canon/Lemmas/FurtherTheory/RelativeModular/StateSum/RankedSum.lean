/-
The scalar state sum of a complex with ordered vertices.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Complex
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Symbols
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Pi

/-!
# The scalar state sum of a complex with ordered vertices

An order of the vertices directs every edge from its higher end to its lower one and lists the
vertices of every tetrahedron increasingly. The state sum is then a sum of products of scalars.

## Main definitions

* `SpineCalculus.TetComplex.rankOrder`: the increasing listing of the vertices of a tetrahedron.
* `SpineCalculus.TetComplex.rankedStates`: a label of the degree of each edge seen from its
  higher end.
* `SpineCalculus.TetComplex.rankedSum`: the scalar state sum.
-/

open scoped Classical

namespace SpineCalculus

namespace TetComplex

variable (K : TetComplex) (rk : K.Vertex ↪ ℕ)

/-- The listing of the vertices of a tetrahedron by increasing rank. -/
def rankOrder (t : K.Tet) : Equiv.Perm (Fin 4) :=
  Tuple.sort (rk ∘ K.vertex t)

/-- The ranks along the listing increase strictly. -/
theorem strictMono_rankOrder (t : K.Tet) :
    StrictMono (rk ∘ K.vertex t ∘ K.rankOrder rk t) :=
  (Tuple.monotone_sort (rk ∘ K.vertex t)).strictMono_of_injective
    ((rk.injective.comp (K.vertex_injective t)).comp (K.rankOrder rk t).injective)

/-- A listing with increasing ranks is the listing by rank. -/
theorem rankOrder_eq {t : K.Tet} {σ : Equiv.Perm (Fin 4)}
    (h : StrictMono (rk ∘ K.vertex t ∘ σ)) : K.rankOrder rk t = σ :=
  (Tuple.eq_sort_iff.2 ⟨h.monotone, fun _ _ hij he => ((h hij).ne he).elim⟩).symm

/-- The end of higher rank of an edge. -/
def topEnd (e : K.Edge) : K.Vertex :=
  Sym2.lift ⟨fun u v => if rk u ≤ rk v then v else u, fun u v => by
    rcases lt_trichotomy (rk u) (rk v) with h | h | h
    · simp [h.le, h.not_ge]
    · simp [rk.injective h]
    · simp [h.le, h.not_ge]⟩ (K.ends e)

/-- The top end of an edge with given ends, the second of higher rank. -/
theorem topEnd_eq {e : K.Edge} {u v : K.Vertex} (h : K.ends e = s(u, v)) (huv : rk u ≤ rk v) :
    K.topEnd rk e = v := by
  simp [topEnd, h, huv]

/-- The three vertices of the side opposite to the vertex `a`, by increasing rank. -/
def sideVertex (t : K.Tet) (a : Fin 4) (q : Fin 3) : Fin 4 :=
  K.rankOrder rk t (((K.rankOrder rk t).symm a).succAbove q)

/-- The face of a side. -/
def faceOf (t : K.Tet) (a : Fin 4) : K.Face :=
  (K.side.symm (t, a)).1

/-- The edge of a tetrahedron between the vertices in two places of the listing by rank. -/
def rankEdge (t : K.Tet) (p q : Fin 4) : K.Edge :=
  K.edge t (K.rankOrder rk t p) (K.rankOrder rk t q)

/-- The face of a tetrahedron opposite to the vertex in a place of the listing by rank. -/
def rankFace (t : K.Tet) (p : Fin 4) : K.Face :=
  K.faceOf t (K.rankOrder rk t p)

variable {G : Type*} [AddCommGroup G] {X : Set G} {k : Type*} [Field k] {Λ : Type*} [DecidableEq Λ]
  (S : SymbolSystem G X k Λ) (Φ : K.Colouring G)

/-- The states: a label for each edge of its degree seen from the higher end. -/
noncomputable def rankedStates : Finset (K.Edge → Λ) :=
  Fintype.piFinset fun e => S.label (Φ.value e (K.topEnd rk e))

/-- The number of indices of a side in a state, its vertices `a < b < c` giving the edges
`ac`, `ab`, `bc`. -/
def sideMult (c : K.Edge → Λ) (t : K.Tet) (a : Fin 4) : ℕ :=
  S.mult (c (K.edge t (K.sideVertex rk t a 0) (K.sideVertex rk t a 2)))
    (c (K.edge t (K.sideVertex rk t a 0) (K.sideVertex rk t a 1)))
    (c (K.edge t (K.sideVertex rk t a 1) (K.sideVertex rk t a 2)))

/-- The indices of the faces in a state. -/
noncomputable def faceIndices (c : K.Edge → Λ) : Finset (K.Face → ℕ) :=
  Fintype.piFinset fun f =>
    Finset.range (K.sideMult rk S c (K.side (f, false)).1 (K.side (f, false)).2)

/-- The weight of a label on an edge. -/
noncomputable def labelWeight (e : K.Edge) (x : Λ) : k :=
  if e ∈ K.link then S.weight x else S.dim x

/-- The scalar symbol of a tetrahedron in a state with indices on the faces. -/
def tetSymbol (c : K.Edge → Λ) (r : K.Face → ℕ) (t : K.Tet) : k :=
  S.sixJ (decide (Equiv.Perm.sign (K.rankOrder rk t) = 1))
    (c (K.rankEdge rk t 0 1)) (c (K.rankEdge rk t 1 2)) (c (K.rankEdge rk t 0 2))
    (c (K.rankEdge rk t 2 3)) (c (K.rankEdge rk t 0 3)) (c (K.rankEdge rk t 1 3))
    (r (K.rankFace rk t 1)) (r (K.rankFace rk t 3))
    (r (K.rankFace rk t 0)) (r (K.rankFace rk t 2))

/-- The scalar state sum of a complex whose vertices are ordered by `rk`. -/
noncomputable def rankedSum : k :=
  ∑ c ∈ K.rankedStates rk S Φ, (∏ e, K.labelWeight S e (c e)) *
    ∑ r ∈ K.faceIndices rk S c, ∏ t, K.tetSymbol rk S c r t

end TetComplex

end SpineCalculus
