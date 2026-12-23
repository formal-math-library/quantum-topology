import Canon.Lemmas.Links2.OrientedEdge
import Canon.Lemmas.Topology.TetrahedralGluing.OffRoots
import Canon.Topology.ThreeManifold.IdealTriangulation

/-!
# End pairs and oriented edges of a gluing of tetrahedra

The proofs about gluings of tetrahedra use the classes of ordered pairs of vertices of the
tetrahedra under the face pairings, where the two vertices may be equal.  These classes are the
vertices of the glued space together with its official oriented edges.

## Main results

* `Published2.Links.EndPair.pairGlued_iff`: the identifications of ordered pairs of vertices.
* `Published2.Links.EndPair.equiv`: the classes are the vertices and the oriented edges.
* `Published2.Links.EndPair.hasNoReversedEdge_iff`: gluings without reversed edges.
-/

noncomputable section

namespace Published2.Links.EndPair

variable {τ : Type} {K : TetrahedralGluing τ}

/-- Two ordered pairs of vertices are identified across a face in the sense of the proofs exactly
when a face pairing identifies them officially. -/
theorem pairGlued_iff {x y : τ × Fin 4 × Fin 4} :
    K.PairGlued x y ↔ Published2.OrientedEdge.Glued K x y := by
  refine exists_congr fun a => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [Prod.ext_iff, Prod.ext_iff]

/-- The relation of the proofs is the official one. -/
theorem pairGlued_eq : K.PairGlued = Published2.OrientedEdge.Glued K :=
  funext fun _ => funext fun _ => propext pairGlued_iff

/-- Two ordered pairs of vertices have one class exactly when a chain of face pairings carries one
to the other. -/
theorem endPair_eq_iff {x y : τ × Fin 4 × Fin 4} :
    K.endPair x = K.endPair y ↔ Relation.EqvGen (Published2.OrientedEdge.Glued K) x y := by
  rw [← pairGlued_eq]
  exact Quot.eq

/-- **No reversed edges.**  No edge is glued to itself with its ends exchanged in the sense of the
proofs exactly when no oriented edge of the glued space is its own reverse. -/
theorem hasNoReversedEdge_iff :
    K.HasNoReversedEdge ↔ Published2.OrientedEdge.NoneReversed K := by
  rw [Published2.OrientedEdge.noneReversed_iff_eqvGen]
  exact forall₄_congr fun t i j _ => not_congr endPair_eq_iff

open Classical in
/-- The vertex of the glued space, or the oriented edge, given by an ordered pair of vertices of a
tetrahedron. -/
def ofPair (K : TetrahedralGluing τ) (x : τ × Fin 4 × Fin 4) :
    K.idealVertices ⊕ Published2.OrientedEdge K :=
  if h : x.2.1 = x.2.2 then .inl ⟨K.vertex x.1 x.2.1, (x.1, x.2.1), rfl⟩
  else .inr (Published2.OrientedEdge.of K x.1 h)

/-- Two ordered pairs of vertices give one vertex or one oriented edge exactly when they have one
class. -/
theorem ofPair_eq_iff {x y : τ × Fin 4 × Fin 4} :
    ofPair K x = ofPair K y ↔ K.endPair x = K.endPair y := by
  obtain ⟨t, i, j⟩ := x
  obtain ⟨t', i', j'⟩ := y
  by_cases h : i = j <;> by_cases h' : i' = j'
  · subst h h'
    rw [ofPair, ofPair, dif_pos rfl, dif_pos rfl, Sum.inl_injective.eq_iff]
    exact Subtype.ext_iff.trans (K.vertex_eq_vertex_iff (t, i) (t', i'))
  · rw [ofPair, ofPair, dif_pos h, dif_neg h']
    exact iff_of_false Sum.inl_ne_inr fun e => h' ((K.isVertexPair_iff_of_eq e).1 h)
  · rw [ofPair, ofPair, dif_neg h, dif_pos h']
    exact iff_of_false Sum.inr_ne_inl fun e => h ((K.isVertexPair_iff_of_eq e).2 h')
  · rw [ofPair, ofPair, dif_neg h, dif_neg h', Sum.inr_injective.eq_iff, endPair_eq_iff]
    exact Published2.OrientedEdge.of_eq_of_iff h h'

/-- **Classes of end pairs.**  The classes of ordered pairs of vertices of the tetrahedra are the
vertices of the glued space, for pairs of equal vertices, and the official oriented edges, for pairs
of different vertices. -/
def equiv (K : TetrahedralGluing τ) : K.EndPair ≃ K.idealVertices ⊕ Published2.OrientedEdge K :=
  Equiv.ofBijective
    (Quot.lift (ofPair K) fun _ _ h => ofPair_eq_iff.2 (Quot.sound h)) <| by
    constructor
    · intro u v
      obtain ⟨x, rfl⟩ := K.exists_endPair u
      obtain ⟨y, rfl⟩ := K.exists_endPair v
      exact ofPair_eq_iff.1
    · rintro (⟨_, c, rfl⟩ | e)
      · exact ⟨K.endPair (c.1, c.2, c.2), dif_pos rfl⟩
      · obtain ⟨x, rfl⟩ := Quot.exists_rep e
        exact ⟨K.endPair x, dif_neg x.2⟩

/-- The class of a pair of equal vertices of a tetrahedron is their vertex of the glued space. -/
theorem equiv_endPair_self (t : τ) (i : Fin 4) :
    equiv K (K.endPair (t, i, i)) = .inl ⟨K.vertex t i, (t, i), rfl⟩ :=
  dif_pos rfl

/-- The class of a pair of different vertices of a tetrahedron is the image of the edge that points
from the first one to the second one. -/
theorem equiv_endPair_of_ne (t : τ) {i j : Fin 4} (h : i ≠ j) :
    equiv K (K.endPair (t, i, j)) = .inr (Published2.OrientedEdge.of K t h) :=
  dif_neg h

/-- The class with its ends exchanged is the vertex itself, or the reversed oriented edge. -/
theorem equiv_reverse (v : K.EndPair) :
    equiv K (K.reverse v) = (equiv K v).map id Published2.OrientedEdge.reverse := by
  obtain ⟨⟨t, i, j⟩, rfl⟩ := K.exists_endPair v
  by_cases h : i = j
  · subst h
    rw [K.reverse_endPair, equiv_endPair_self]
    rfl
  · rw [K.reverse_endPair, equiv_endPair_of_ne t h, equiv_endPair_of_ne t (Ne.symm h)]
    rfl

end Published2.Links.EndPair
