/-
The vertices, the sides and the Euler characteristic of a polygon gluing.
-/
import Canon.Lemmas.Links2.Proofs.CombinatorialMap.Basic
import Canon.Lemmas.Links2.Proofs.PolygonGluing.CombinatorialMap
import Canon.Published2.FatGraph.Face
import Canon.Published2.RibbonGraph.Permutations

/-!
# Cells and Euler characteristic of polygon gluings

In the official combinatorial map of a polygon gluing, going on to the next side of a polygon is the
rotation of the dual map, and turning about a vertex is the inverse of the rotation.  The vertices
are those of the official ribbon graph, and the Euler characteristic is that of the official fat
graph of the map.

## Main statements

* `Published2.Links.PolygonGluing.rot_dual_toMap`: the next side of a polygon.
* `Published2.Links.PolygonGluing.rot_toMap`: turning about a vertex.
* `Published2.Links.PolygonGluing.vertexEquiv`: the vertices.
* `Published2.Links.PolygonGluing.eulerChar_eq`: the Euler characteristic.
-/

open Equiv.Perm

namespace Published2.Links.PolygonGluing

section FatGraph

variable {D V E F : Type} [Finite D] (M : CombinatorialMapB D V E F)

/-- The fat graph of a combinatorial map.  A dart is the link that runs along its edge to its
vertex. -/
def fatGraph : FatGraph V D where
  reverse := M.flip
  reverse_reverse := M.flip_flip
  reverse_ne := M.flip_ne
  target := M.vert
  next := M.rot⁻¹
  target_next _ := (M.vert_eq_iff _ _).2 (sameCycle_symm_apply_left.2 (SameCycle.refl _ _))
  sameCycle _ _ h := ((M.vert_eq_iff _ _).1 h).inv
  finite_links := inferInstance
  finite_vertices := Finite.of_surjective _ M.vert_surjective
  marked := ∅
  marked_face _ := Iff.rfl
  markedVertices := ∅
  target_ne_markedVertices _ _ h := h.elim

/-- The faces of a combinatorial map are the plaquettes of its fat graph. -/
theorem exists_plaquette_equiv : ∃ e : F ≃ (fatGraph M).Plaquette,
    ∀ d, e (M.face (M.flip d)) = (fatGraph M).plaquetteOf d := by
  refine CombinatorialMap.exists_equiv_of_eq_iff (fun p => ?_) ?_ fun d d' => ?_
  · obtain ⟨d, rfl⟩ := M.face_surjective p
    exact ⟨M.flip d, congrArg M.face (M.flip_flip d)⟩
  · rintro (q | ⟨v, hv⟩)
    · obtain ⟨d, rfl⟩ := Quotient.exists_rep q
      exact ⟨d, rfl⟩
    · obtain ⟨d, rfl⟩ := M.vert_surjective v
      exact (hv d rfl).elim
  · have h : M.flip⁻¹ = M.flip := Equiv.ext fun d => M.flip.symm_apply_eq.2 (M.flip_flip d).symm
    have h' : (fatGraph M).facePerm = M.flip * (M.rot⁻¹ * M.flip) * M.flip⁻¹ := by
      rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
      exact Equiv.ext fun _ => rfl
    refine Iff.trans ?_ (Sum.inl_injective.eq_iff.trans Quotient.eq).symm
    change _ ↔ (fatGraph M).facePerm.SameCycle d d'
    rw [h', sameCycle_conj, h, M.face_eq_iff]

/-- The Euler characteristic of the fat graph of a combinatorial map is counted by the vertices,
edges and faces of the map. -/
theorem eulerChar_fatGraph : Published2.FatGraph.eulerChar (fatGraph M) =
    (Nat.card V : ℤ) - Nat.card E + Nat.card F := by
  obtain ⟨e, -⟩ := exists_plaquette_equiv M
  rw [Published2.FatGraph.eulerChar, _root_.FatGraph.eulerChar, Nat.card_congr e,
    Nat.card_congr (dartEquiv M), Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, Nat.mul_div_cancel _ two_pos]

end FatGraph

variable (G : Canon.PolygonGluing)

/-- Going on to the next side of a polygon is the rotation of the dual combinatorial map. -/
theorem rot_dual_toMap : (toMap G).dual.rot = G.next := by
  refine Equiv.ext fun d => ?_
  change G.next (G.reverse (G.reverse d)) = G.next d
  exact congrArg G.next ((toMap G).flip_flip d)

/-- Turning clockwise about a vertex of a polygon gluing is the inverse of the rotation of its
combinatorial map, which turns counterclockwise. -/
theorem rot_toMap : (toMap G).rot = G.aroundVertex⁻¹ := rfl

/-- The vertices of a polygon gluing with an edge are those of the official ribbon graph given by
the rotation and the involution of its combinatorial map. -/
def vertexEquiv [Nonempty G.Edge] : G.Vertex ≃ Published2.RibbonGraph.Vertex (toMap G).rot :=
  have : IsEmpty (PLift (IsEmpty (G.Edge × Bool))) := ⟨fun h => not_isEmpty_of_nonempty _ h.down⟩
  (Quotient.congrRight fun _ _ => sameCycle_inv.symm).trans (Equiv.sumEmpty _ _).symm

/-- The initial point of an oriented edge is the official vertex of the half-edge. -/
theorem vertexEquiv_origin [Nonempty G.Edge] (d : G.Edge × Bool) :
    vertexEquiv G (G.origin d) = Published2.RibbonGraph.vertexOf (toMap G).rot d := rfl

/-- A polygon gluing without edges has no vertices. -/
theorem isEmpty_vertex [IsEmpty G.Edge] : IsEmpty G.Vertex :=
  Quotient.instIsEmpty

/-- The Euler characteristic of a polygon gluing is that of the official fat graph of its
combinatorial map. -/
theorem eulerChar_eq : G.eulerChar = Published2.FatGraph.eulerChar (fatGraph (toMap G)) := by
  rw [eulerChar_fatGraph, Canon.PolygonGluing.eulerChar, Nat.card_eq_fintype_card (α := G.Edge),
    Nat.card_eq_fintype_card (α := G.Face)]

end Published2.Links.PolygonGluing
