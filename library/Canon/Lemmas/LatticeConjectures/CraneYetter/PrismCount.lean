/-
The edges of the prism over a triangulation, and the power of `D` in its state sum.
-/
import Canon.Lemmas.Triangulation.Prism
import Canon.CraneYetter.StateSpace
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The edges of the prism over a triangulation

Over an edge `a < b` of `T` the prism has the edges `a⁰b⁰`, `a¹b¹` and `a⁰b¹`, and over a vertex
`a` the edge `a⁰a¹`.  So it has `3 E + V` edges and the power of `D` in the Crane–Yetter state
sum of the prism is `-2 E`: each edge of `T` contributes two plaquette projectors.

## Main results

* `LatticeConjectures.ordEdgePrismEquiv`: the edges of the prism.
* `LatticeConjectures.natCard_ordEdge_prism`: their number.
* `LatticeConjectures.prism_exponent`: the power of `D`.
-/

open PreAbstractSimplicialComplex TriangulationB

namespace LatticeConjectures

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X)

/-- The set over an edge of the prism with given end points. -/
theorem image_prismProj_pair (x y : Fin (T.numVertices + T.numVertices)) :
    ({x, y} : Finset _).image (prismProj T.numVertices) =
      {prismProj T.numVertices x, prismProj T.numVertices y} := by
  rw [Finset.image_insert, Finset.image_singleton]

/-- A bottom copy comes before a top copy. -/
theorem castAdd_lt_natAdd {n : ℕ} (a b : Fin n) : Fin.castAdd n a < Fin.natAdd n b :=
  Fin.lt_def.2 (lt_of_lt_of_le a.isLt (Nat.le_add_right n b))

/-- The bottom copy of `a` and the top copy of `b` span a simplex of the prism when `a ≤ b` and
`{a, b}` is a simplex of `T`. -/
theorem pair_mem_prism {a b : Fin T.numVertices} (hab : a ≤ b) (h : {a, b} ∈ T.faces) :
    ({Fin.castAdd T.numVertices a, Fin.natAdd T.numVertices b} : Finset _) ∈
      T.prism.toTriangulationB.faces := by
  refine T.mem_prism_faces_iff.2 ⟨?_, fun c d hc hd => ?_⟩
  · rw [image_prismProj_pair T, prismProj_castAdd, prismProj_natAdd]
    exact h
  · rw [Finset.mem_insert, Finset.mem_singleton] at hc hd
    rcases hc with hc | hc
    · exact absurd hc (castAdd_lt_natAdd _ _).ne'
    · rcases hd with hd | hd
      · rwa [Fin.natAdd_injective _ _ hc, Fin.castAdd_injective _ _ hd]
      · exact absurd hd (castAdd_lt_natAdd _ _).ne

/-- The edges of the prism: the bottom copy, the top copy and the diagonal of each edge of `T`,
and the vertical edge over each vertex. -/
def prismEdge :
    (T.complex.toPreAbstractSimplicialComplex.OrdEdge ⊕
      T.complex.toPreAbstractSimplicialComplex.OrdEdge) ⊕
      (T.complex.toPreAbstractSimplicialComplex.OrdEdge ⊕ Fin T.numVertices) →
      T.prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdEdge
  | .inl (.inl e) => ⟨(Fin.castAdd T.numVertices e.1.1, Fin.castAdd T.numVertices e.1.2),
      (Fin.castAddOrderEmb T.numVertices).strictMono e.2.1, by
      have h := T.map_castAdd_mem_prismFaces e.2.2
      rw [Finset.map_insert, Finset.map_singleton] at h
      exact h⟩
  | .inl (.inr e) => ⟨(Fin.natAdd T.numVertices e.1.1, Fin.natAdd T.numVertices e.1.2),
      (Fin.natAddOrderEmb T.numVertices).strictMono e.2.1, by
      have h := T.map_natAdd_mem_prismFaces e.2.2
      rw [Finset.map_insert, Finset.map_singleton] at h
      exact h⟩
  | .inr (.inl e) => ⟨(Fin.castAdd T.numVertices e.1.1, Fin.natAdd T.numVertices e.1.2),
      castAdd_lt_natAdd _ _, pair_mem_prism T e.2.1.le e.2.2⟩
  | .inr (.inr v) => ⟨(Fin.castAdd T.numVertices v, Fin.natAdd T.numVertices v),
      castAdd_lt_natAdd _ _, pair_mem_prism T le_rfl
        (by rw [Finset.pair_eq_singleton]; exact T.singleton_mem v)⟩

/-- The numbers of the two end points of the edge of the prism with a given index. -/
def prismEdgeEnds :
    (T.complex.toPreAbstractSimplicialComplex.OrdEdge ⊕
      T.complex.toPreAbstractSimplicialComplex.OrdEdge) ⊕
      (T.complex.toPreAbstractSimplicialComplex.OrdEdge ⊕ Fin T.numVertices) → ℕ × ℕ
  | .inl (.inl e) => (e.1.1, e.1.2)
  | .inl (.inr e) => (T.numVertices + e.1.1, T.numVertices + e.1.2)
  | .inr (.inl e) => (e.1.1, T.numVertices + e.1.2)
  | .inr (.inr v) => (v, T.numVertices + v)

/-- The numbers of the end points of an edge of the prism. -/
theorem val_prismEdge (p) :
    (((prismEdge T p).1.1 : ℕ), ((prismEdge T p).1.2 : ℕ)) = prismEdgeEnds T p := by
  obtain (_ | _) | (_ | _) := p <;> rfl

/-- Different indices give different edges of the prism. -/
theorem prismEdge_injective : Function.Injective (prismEdge T) := by
  intro p q h
  have h' : prismEdgeEnds T p = prismEdgeEnds T q := by rw [← val_prismEdge, ← val_prismEdge, h]
  have hlt : ∀ e : T.complex.toPreAbstractSimplicialComplex.OrdEdge,
      (e.1.1 : ℕ) < (e.1.2 : ℕ) ∧ (e.1.2 : ℕ) < T.numVertices := fun e => ⟨e.2.1, e.1.2.isLt⟩
  obtain (e | e) | (e | v) := p <;> obtain (f | f) | (f | w) := q <;>
    simp only [prismEdgeEnds, Prod.ext_iff] at h' <;> obtain ⟨h1, h2⟩ := h'
  all_goals first
    | (simp only [Sum.inl.injEq, Sum.inr.injEq]
       exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
    | (simp only [Sum.inr.injEq]; exact Fin.ext (by omega))
    | (have := hlt e; have := hlt f; omega)
    | (have := hlt e; have := w.isLt; omega)
    | (have := hlt f; have := v.isLt; omega)

/-- An increasing pair that spans a simplex of the prism has the end points of one of these
edges. -/
theorem exists_prismEdgeEnds_eq {x y : Fin (T.numVertices + T.numVertices)} (hxy : x < y)
    (h : ({x, y} : Finset _) ∈ T.prismFaces) : ∃ p, prismEdgeEnds T p = ((x : ℕ), (y : ℕ)) := by
  obtain ⟨himg, hord⟩ := h
  rw [image_prismProj_pair T] at himg
  induction x using Fin.addCases with
  | left a =>
    induction y using Fin.addCases with
    | left b =>
      rw [prismProj_castAdd, prismProj_castAdd] at himg
      exact ⟨.inl (.inl ⟨(a, b), (Fin.castAddOrderEmb T.numVertices).lt_iff_lt.1 hxy, himg⟩), rfl⟩
    | right b =>
      rw [prismProj_castAdd, prismProj_natAdd] at himg
      have hle : a ≤ b := hord b a (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        (Finset.mem_insert_self _ _)
      rcases hle.lt_or_eq with h | h
      · exact ⟨.inr (.inl ⟨(a, b), h, himg⟩), rfl⟩
      · subst h
        exact ⟨.inr (.inr a), rfl⟩
  | right a =>
    induction y using Fin.addCases with
    | left b => exact absurd hxy (castAdd_lt_natAdd b a).not_gt
    | right b =>
      rw [prismProj_natAdd, prismProj_natAdd] at himg
      exact ⟨.inl (.inr ⟨(a, b), (Fin.natAddOrderEmb T.numVertices).lt_iff_lt.1 hxy, himg⟩), rfl⟩

/-- Every edge of the prism is one of them. -/
theorem prismEdge_surjective : Function.Surjective (prismEdge T) := by
  intro e
  obtain ⟨p, hp⟩ := exists_prismEdgeEnds_eq T e.2.1 e.2.2
  rw [← val_prismEdge, Prod.mk.injEq] at hp
  exact ⟨p, Subtype.ext (Prod.ext (Fin.ext hp.1) (Fin.ext hp.2))⟩

/-- The edges of the prism are three copies of those of `T` and one vertical edge for each
vertex. -/
noncomputable def ordEdgePrismEquiv :
    (T.complex.toPreAbstractSimplicialComplex.OrdEdge ⊕
      T.complex.toPreAbstractSimplicialComplex.OrdEdge) ⊕
      (T.complex.toPreAbstractSimplicialComplex.OrdEdge ⊕ Fin T.numVertices) ≃
      T.prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdEdge :=
  Equiv.ofBijective (prismEdge T) ⟨prismEdge_injective T, prismEdge_surjective T⟩

/-- The prism over a triangulation with `V` vertices and `E` edges has `3 E + V` edges. -/
theorem natCard_ordEdge_prism :
    Nat.card T.prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdEdge =
      3 * Nat.card T.complex.toPreAbstractSimplicialComplex.OrdEdge + T.numVertices := by
  have : Finite T.complex.toPreAbstractSimplicialComplex.OrdEdge := Subtype.finite
  rw [← Nat.card_congr (ordEdgePrismEquiv T), Nat.card_sum, Nat.card_sum, Nat.card_sum,
    Nat.card_fin]
  omega

/-- The power of `D` in the state sum of the prism is minus twice the number of edges of `T`. -/
theorem prism_exponent :
    ((T.prism.toTriangulationB.numVertices : ℤ) - T.numVertices) -
      ((Nat.card T.prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdEdge : ℤ) -
        Nat.card T.complex.toPreAbstractSimplicialComplex.OrdEdge) =
      -2 * (Nat.card T.complex.toPreAbstractSimplicialComplex.OrdEdge : ℤ) := by
  rw [natCard_ordEdge_prism]
  change ((T.numVertices + T.numVertices : ℕ) : ℤ) - T.numVertices - _ = _
  push_cast
  ring

end LatticeConjectures
