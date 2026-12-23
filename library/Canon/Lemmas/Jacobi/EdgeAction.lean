import Canon.Lemmas.Jacobi.EdgeInsertFuse
import Canon.Lemmas.Jacobi.VogelOpen
import Canon.Lemmas.Jacobi.DegreeOnePart
import Canon.Jacobi.TangleLift
import Canon.Jacobi.ConnectedSum

/-!
# The edge insertion of a trivalent graph into the diagrams on a skeleton

For a connected trivalent graph `G` without legs and a diagram `D` on a skeleton, inserting `G`
into an edge of the graph of `D` gives a diagram whose class depends only on the component of the
edge. The average of these classes over all vertices of `D`, trivalent and univalent, respects
the STU relation: merging two legs replaces two univalent vertices by one trivalent and one
univalent vertex in the same component. This gives an operator on the space of diagrams which
sends the class of a diagram with connected graph to the class of the diagram with `G` inserted
into any of its edges, and which is linear in the class of `G` modulo AS and IHX. It keeps the
span of the classes of the diagrams with connected graph, and on this span the connected sum of
two graphs acts as the composite of the two graphs.
-/

noncomputable section

namespace Jacobi

open Equiv Diagram

namespace Diagram

variable {V W L : Type*} [DecidableEq V] [DecidableEq W] [DecidableEq L] [Fintype V] [Fintype W]
variable {R : Type*} [CommRing R] [Invertible (2 : R)] {p q : L} (hpq : p ≠ q)

omit [Invertible (2 : R)] in
/-- The class of the insertion into the graph with two legs merged is the class of the insertion
with the two legs merged. -/
theorem edgeInsCls_fuseGraph (G : Diagram W Empty) (a : HalfEdge W Empty) (Γ : Diagram V L)
    (h : HalfEdge V L) :
    edgeInsCls R G a (Γ.fuseGraph p q hpq) (fuseEquiv p q hpq (Sum.inl h))
      = (((connSum G Γ a h).relabelLegs (Equiv.emptySum Empty L)).fuseGraph p q hpq).cls R := by
  rw [edgeInsCls, ← cls_relabelLegs, relabelLegs_connSum_fuseGraph, cls_relabel]

/-- The sum of the insertions into the graph with two legs merged, over its vertices and legs, is
the sum over the vertices and legs of the old graph of the insertions at the corresponding
half-edges: the new vertex and the remaining leg stand for the two legs that were merged. -/
theorem edgeInsSum_fuseGraph [Fintype L] [Fintype {l : L // l ≠ q}] (G : Diagram W Empty)
    (a : HalfEdge W Empty) (Γ : Diagram V L) :
    edgeInsSum R G a (Γ.fuseGraph p q hpq) = ∑ x : V ⊕ L,
      edgeInsCls R G a (Γ.fuseGraph p q hpq) (fuseEquiv p q hpq (Sum.inl (halfEdgeAt x))) := by
  rw [edgeInsSum_eq_sum]
  refine Fintype.sum_equiv (fuseNode q) _ _ fun x' => ?_
  rcases x' with (_ | v) | ⟨l, hl⟩
  · refine edgeInsCls_eq_of_linked G _ (Linked.refl _ _) (Linked.of_eq ?_)
    rw [fuseNode_none]
    change _ = vertexOf (fuseEquiv p q hpq (Sum.inl (Sum.inr q)))
    rw [fuseEquiv_inl_inr_right]
    rfl
  · rfl
  · by_cases hp : l = p
    · subst hp
      refine edgeInsCls_eq_of_linked G _ (Linked.refl _ _) ?_
      have h1 := (Γ.fuseGraph l q hpq).linked_pair (Sum.inl (none, 0))
      rw [fuseGraph_pair_none_zero] at h1
      change (Γ.fuseGraph l q hpq).Linked (Sum.inr ⟨l, hl⟩)
        (vertexOf (fuseEquiv l q hpq (Sum.inl (Sum.inr l))))
      rw [fuseEquiv_inl_inr_left]
      exact h1.symm
    · change _ = edgeInsCls R G a (Γ.fuseGraph p q hpq) (fuseEquiv p q hpq (Sum.inl (Sum.inr l)))
      rw [fuseEquiv_inl_inr_of_ne p q hpq hl hp]
      rfl

section assoc

variable {U W₁ W₂ N : Type*} [DecidableEq U] [DecidableEq W₁] [DecidableEq W₂] [DecidableEq N]
  [Fintype U] [Fintype W₁] [Fintype W₂] {A : Type*} [CommRing A]

/-- Inserting a graph into an edge that comes from a second inserted graph is inserting the
connected sum of the two graphs. -/
theorem edgeInsCls_connSum (G₁ : Diagram W₁ Empty) (G₂ : Diagram W₂ Empty) (Γ : Diagram U N)
    (a : HalfEdge W₁ Empty) {b b' : HalfEdge W₂ Empty} (hb : b ≠ b') (h : HalfEdge U N) :
    edgeInsCls A G₁ a ((connSum G₂ Γ b' h).relabelLegs (Equiv.emptySum Empty N))
        (legEquiv _ (Equiv.emptySum Empty N) (sumEquiv _ _ _ _ (Sum.inl b))) =
      edgeInsCls A ((connSum G₁ G₂ a b).relabelLegs (Equiv.sumEmpty Empty Empty))
        (legEquiv _ (Equiv.sumEmpty Empty Empty) (sumEquiv _ _ _ _ (Sum.inr b'))) Γ h := by
  rw [edgeInsCls, edgeInsCls, connSum_relabelLegs_left, connSum_relabelLegs_right,
    cls_relabelLegs, cls_relabelLegs, connSum_assoc G₁ G₂ Γ a hb h, map_sumAssocEquiv,
    cls_relabelLegs, cls_relabel, Space.relabelLegs_relabelLegs, Space.relabelLegs_relabelLegs,
    Space.relabelLegs_relabelLegs]
  have he : (Equiv.sumAssoc Empty Empty N).trans
      (((Equiv.refl Empty).sumCongr (Equiv.emptySum Empty N)).trans (Equiv.emptySum Empty N)) =
      ((Equiv.sumEmpty Empty Empty).sumCongr (Equiv.refl N)).trans (Equiv.emptySum Empty N) := by
    ext x
    rcases x with (x | x) | l
    · exact x.elim
    · exact x.elim
    · rfl
  rw [he]

end assoc

end Diagram

namespace TangleSpace

open TangleDiagram

section stu

variable {k : Type*} [CommRing k] {S : Type} (κ : S → SiteKind)

/-- A graph on the legs of a diagram, placed on the diagram, minus the same graph placed on the
diagram in which the legs `p` and `q` are exchanged: the right-hand side of STU. -/
def stuDiff (D : TangleDiagram S) (p q : D.L) : Space k D.L →ₗ[k] TangleSpace k κ :=
  ofGraph κ D - ofGraph κ (D.permLegs (Equiv.swap p q))

/-- The map `stuDiff κ D p q` sends a graph on the legs of `D` to its class on `D` minus its class
on the diagram in which the legs `p` and `q` are exchanged. -/
theorem stuDiff_apply (D : TangleDiagram S) (p q : D.L) (x : Space k D.L) :
    stuDiff κ D p q x = ofGraph κ D x - ofGraph κ (D.permLegs (Equiv.swap p q)) x :=
  rfl

/-- STU for a graph on the legs of a diagram: the graph with two neighbouring legs merged, on
the diagram with these legs merged, is the difference of the graph on the diagram and on the
diagram with the two legs exchanged. -/
theorem ofGraph_fuseGraph_cls (D : TangleDiagram S) {s : S} {l₁ l₂ : List D.L} {p q : D.L}
    (hpq : p ≠ q) (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (hl : D.legs s = l₁ ++ p :: q :: l₂) {V : Type} [Fintype V] [DecidableEq V]
    (Γ : Diagram V D.L) :
    ofGraph (k := k) κ (D.fuse p q hpq)
        (Diagram.cls k (Γ.fuseGraph p q hpq) : Space k (D.fuse p q hpq).L) =
      stuDiff κ D p q (Γ.cls k) := by
  rw [stuDiff_apply]
  by_cases hL : Γ.LegLinked
  · have hL' : (Γ.fuseGraph p q hpq).LegLinked := (fuseGraph_legLinked_iff Γ p q hpq).mpr hL
    have h3 : ofGraph (k := k) κ (D.permLegs (Equiv.swap p q)) (Γ.cls k) =
        of k κ ((D.permLegs (Equiv.swap p q)).withGraph Γ hL) :=
      ofGraph_cls κ (D.permLegs (Equiv.swap p q)) Γ hL
    rw [ofGraph_cls κ (D.fuse p q hpq) _ hL', ofGraph_cls κ D Γ hL, h3]
    exact of_stu (D.withGraph Γ hL) hpq hs hl
  · have hL' : ¬ (Γ.fuseGraph p q hpq).LegLinked :=
      fun h => hL ((fuseGraph_legLinked_iff Γ p q hpq).mp h)
    have h3 : ofGraph (k := k) κ (D.permLegs (Equiv.swap p q)) (Γ.cls k) = 0 :=
      ofGraph_cls_of_not κ (D.permLegs (Equiv.swap p q)) Γ hL
    rw [ofGraph_cls_of_not κ (D.fuse p q hpq) _ hL', ofGraph_cls_of_not κ D Γ hL, h3, sub_zero]

variable [Invertible (2 : k)]

/-- STU for the sum of the insertions of a graph into the edges of a diagram. -/
theorem ofGraph_edgeInsSum_fuse (D : TangleDiagram S) {s : S} {l₁ l₂ : List D.L} {p q : D.L}
    (hpq : p ≠ q) (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (hl : D.legs s = l₁ ++ p :: q :: l₂) {W : Type} [Fintype W] [DecidableEq W]
    (G : Diagram W Empty) (a : HalfEdge W Empty) :
    ofGraph (k := k) κ (D.fuse p q hpq) (edgeInsSum k G a (D.fuse p q hpq).graph) =
      stuDiff κ D p q (edgeInsSum k G a D.graph) := by
  have key : edgeInsSum k G a (D.fuse p q hpq).graph = ∑ x : D.V ⊕ D.L,
      edgeInsCls k G a (D.fuse p q hpq).graph (fuseEquiv p q hpq (Sum.inl (halfEdgeAt x))) :=
    edgeInsSum_fuseGraph hpq G a D.graph
  have term : ∀ h : HalfEdge D.V D.L,
      edgeInsCls k G a (D.fuse p q hpq).graph (fuseEquiv p q hpq (Sum.inl h)) =
        (Diagram.cls k (((Diagram.connSum G D.graph a h).relabelLegs
          (Equiv.emptySum Empty D.L)).fuseGraph p q hpq) : Space k (D.fuse p q hpq).L) :=
    fun h => edgeInsCls_fuseGraph hpq G a D.graph h
  rw [key, map_sum, edgeInsSum_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [term, ofGraph_fuseGraph_cls κ D hpq hs hl, edgeInsCls, cls_relabelLegs]

end stu

section lift

variable {k : Type*} [Field k] [CharZero k] {S : Type} (κ : S → SiteKind)
variable {W : Type} [Fintype W] [DecidableEq W] (G : Diagram W Empty) (a : HalfEdge W Empty)

/-- The average, over the trivalent vertices and the legs of a diagram, of the classes of the
diagrams obtained by inserting the graph `G`, cut open at the edge of `a`, into an edge at that
vertex or leg. -/
def edgeInsOf (D : TangleDiagram S) : TangleSpace k κ :=
  ((Fintype.card D.V + Fintype.card D.L : ℕ) : k)⁻¹ • ofGraph κ D (edgeInsSum k G a D.graph)

omit [CharZero k] in
/-- The average of the insertions takes equal values on identified diagrams. -/
theorem edgeInsOf_iso {D E : TangleDiagram S} (h : Iso κ D E) :
    edgeInsOf κ G a E = edgeInsOf (k := k) κ G a D := by
  obtain ⟨f, g, hgraph, hlegs⟩ := h
  rw [edgeInsOf, edgeInsOf, hgraph, map_sumCongr_eq, edgeInsSum_relabel_right,
    edgeInsSum_relabelLegs_right, ofGraph_relabelLegs κ g hlegs, Fintype.card_congr f,
    Fintype.card_congr g]

/-- The average of the insertions respects AS. -/
theorem edgeInsOf_swapSlots (D : TangleDiagram S) (v : D.V) {i j : Fin 3} (hij : i ≠ j) :
    edgeInsOf κ G a (D.swapSlots v i j) = - edgeInsOf (k := k) κ G a D := by
  change ((Fintype.card D.V + Fintype.card D.L : ℕ) : k)⁻¹ • ofGraph κ D (edgeInsSum k G a
    (D.graph.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))))) = _
  rw [edgeInsSum_swap_slots_right _ _ _ _ hij, map_neg, smul_neg]
  rfl

/-- The average of the insertions respects IHX. -/
theorem edgeInsOf_ihx (D : TangleDiagram S) (v w : D.V)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    edgeInsOf (k := k) κ G a D = edgeInsOf κ G a (D.ihxSwap v w 1 hD (by decide))
      + edgeInsOf κ G a (D.ihxSwap v w 2 hD (by decide)) := by
  change _ = ((Fintype.card D.V + Fintype.card D.L : ℕ) : k)⁻¹ • ofGraph κ D (edgeInsSum k G a
      (D.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))))
    + ((Fintype.card D.V + Fintype.card D.L : ℕ) : k)⁻¹ • ofGraph κ D (edgeInsSum k G a
      (D.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))))
  rw [← smul_add, ← map_add, ← edgeInsSum_ihx_right _ _ _ hvw hD]
  rfl

/-- The average of the insertions respects STU: merging two legs keeps the number of vertices,
trivalent and univalent together. -/
theorem edgeInsOf_fuse (D : TangleDiagram S) {s : S} {l₁ l₂ : List D.L} {p q : D.L}
    (hpq : p ≠ q) (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (hl : D.legs s = l₁ ++ p :: q :: l₂) :
    edgeInsOf (k := k) κ G a (D.fuse p q hpq) =
      edgeInsOf κ G a D - edgeInsOf κ G a (D.permLegs (Equiv.swap p q)) := by
  have hcard : Fintype.card (D.fuse p q hpq).V + Fintype.card (D.fuse p q hpq).L
      = Fintype.card D.V + Fintype.card D.L := by
    have h1 : Fintype.card {l : D.L // l ≠ q} = Fintype.card D.L - 1 := by
      rw [Fintype.card_subtype_compl (· = q), Fintype.card_subtype_eq]
    have h2 : 0 < Fintype.card D.L := Fintype.card_pos_iff.mpr ⟨q⟩
    change Fintype.card (Option D.V) + Fintype.card {l : D.L // l ≠ q} = _
    rw [Fintype.card_option, h1]
    omega
  rw [edgeInsOf, hcard, ofGraph_edgeInsSum_fuse κ D hpq hs hl G a, stuDiff_apply, smul_sub]
  rfl

variable (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk)

/-- The operator of edge insertion of the graph `G`, cut open at the edge of `a`, on the space of
diagrams on a skeleton without link relations: a diagram goes to the average, over its trivalent
vertices and its legs, of the diagrams with `G` inserted into an edge at that vertex or leg. -/
def edgeInsLift : TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  lift (fun D => ((Fintype.card D.V + Fintype.card D.L : ℕ) : k)⁻¹ •
      ofGraph κ D (edgeInsSum k G a D.graph))
    (fun _ _ h => edgeInsOf_iso κ G a h)
    (fun D v _ _ hij => edgeInsOf_swapSlots κ G a D v hij)
    (fun D v w hD hvw => edgeInsOf_ihx κ G a D v w hD hvw)
    (fun D _ _ _ _ _ hpq hs hl => edgeInsOf_fuse κ G a D hpq hs hl)
    (fun _ s _ hs _ => absurd hs (hκ s))

/-- The operator of edge insertion of `G` sends the class of a diagram `D` to `edgeInsOf κ G a D`,
the average of the insertions of `G` into `D`. -/
theorem edgeInsLift_of (D : TangleDiagram S) :
    edgeInsLift κ G a hκ (of k κ D) = edgeInsOf κ G a D :=
  lift_of _ _ _ _ _ _ D

variable {G} in
/-- The operator of edge insertion of a connected graph does not depend on the edge at which the
graph is cut open. -/
theorem edgeInsLift_eq (hG : G.Connected) (a a' : HalfEdge W Empty) :
    edgeInsLift (k := k) κ G a hκ = edgeInsLift κ G a' hκ := by
  refine hom_ext fun D => ?_
  rw [edgeInsLift_of, edgeInsLift_of, edgeInsOf, edgeInsOf]
  congr 2
  exact Finset.sum_congr rfl fun x _ => edgeInsCls_eq hG _ a a' _

end lift

section graph

variable {k : Type*} [Field k] [CharZero k] {S : Type} (κ : S → SiteKind)
  (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk)

open Classical in
/-- The operator of edge insertion of a connected graph without legs on a standard vertex set,
cut open at one of its edges; zero when the graph is not connected. -/
def edgeOpOf (n : ℕ) (G : Diagram (Fin n) Empty) : TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  if h : G.Connected then edgeInsLift κ G (Classical.choice h.nonempty_halfEdge) hκ else 0

/-- For a connected graph `G` the operator `edgeOpOf κ hκ n G` is the operator of edge insertion of
`G` cut open at any half-edge `a`. -/
theorem edgeOpOf_of_connected {n : ℕ} {G : Diagram (Fin n) Empty} (hG : G.Connected)
    (a : HalfEdge (Fin n) Empty) : edgeOpOf (k := k) κ hκ n G = edgeInsLift κ G a hκ := by
  rw [edgeOpOf, dif_pos hG]
  exact edgeInsLift_eq κ hκ hG _ _

/-- For a graph `G` that is not connected the operator `edgeOpOf κ hκ n G` is zero. -/
theorem edgeOpOf_of_not {n : ℕ} {G : Diagram (Fin n) Empty} (hG : ¬ G.Connected) :
    edgeOpOf (k := k) κ hκ n G = 0 := by
  rw [edgeOpOf, dif_neg hG]

/-- The operator of edge insertion of a graph does not change when the vertices of the graph are
renumbered. -/
theorem edgeOpOf_relabel (n : ℕ) (G : Diagram (Fin n) Empty) (f : Equiv.Perm (Fin n)) :
    edgeOpOf (k := k) κ hκ n (G.relabel f) = edgeOpOf κ hκ n G := by
  by_cases hG : G.Connected
  · obtain ⟨a⟩ := hG.nonempty_halfEdge
    rw [edgeOpOf_of_connected κ hκ (hG.relabel f) a, edgeOpOf_of_connected κ hκ hG a]
    refine hom_ext fun D => ?_
    rw [edgeInsLift_of, edgeInsLift_of, edgeInsOf, edgeInsOf,
      edgeInsSum_relabel_left hG _ f a a]
  · rw [edgeOpOf_of_not κ hκ hG, edgeOpOf_of_not]
    rwa [connected_relabel_iff]

/-- Exchanging two of the three slots at a vertex of a graph changes the sign of its operator of
edge insertion. -/
theorem edgeOpOf_swap_slots (n : ℕ) (G : Diagram (Fin n) Empty) (v : Fin n) {i j : Fin 3}
    (hij : i ≠ j) :
    edgeOpOf (k := k) κ hκ n (G.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) =
      - edgeOpOf κ hκ n G := by
  by_cases hG : G.Connected
  · obtain ⟨a⟩ := hG.nonempty_halfEdge
    rw [edgeOpOf_of_connected κ hκ (hG.conj_swap_slots v i j) a, edgeOpOf_of_connected κ hκ hG a]
    refine hom_ext fun D => ?_
    rw [LinearMap.neg_apply, edgeInsLift_of, edgeInsLift_of, edgeInsOf, edgeInsOf,
      edgeInsSum_swap_slots_left hG _ v hij a, map_neg, smul_neg]
  · rw [edgeOpOf_of_not κ hκ hG, edgeOpOf_of_not, neg_zero]
    rwa [connected_conj_swap_slots_iff]

/-- The operators of edge insertion satisfy the IHX relation: for a graph `G` with an edge that
joins the slots `0` of two distinct vertices `v` and `w`, the operator of `G` is the sum of the
operators of the two graphs obtained from `G` by exchanging the slot `2` of `v` with the slot `1`,
respectively with the slot `2`, of `w`. -/
theorem edgeOpOf_ihx (n : ℕ) (G : Diagram (Fin n) Empty) {v w : Fin n} (hvw : v ≠ w)
    (hp : G.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    edgeOpOf (k := k) κ hκ n G =
      edgeOpOf κ hκ n (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) +
        edgeOpOf κ hκ n (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) := by
  by_cases hG : G.Connected
  · obtain ⟨a⟩ := hG.nonempty_halfEdge
    rw [edgeOpOf_of_connected κ hκ (hG.conj_swap_ihx hp (by decide) (by decide)) a,
      edgeOpOf_of_connected κ hκ (hG.conj_swap_ihx hp (by decide) (by decide)) a,
      edgeOpOf_of_connected κ hκ hG a]
    refine hom_ext fun D => ?_
    rw [LinearMap.add_apply, edgeInsLift_of, edgeInsLift_of, edgeInsLift_of, edgeInsOf,
      edgeInsOf, edgeInsOf, edgeInsSum_ihx_left hG _ hvw hp a, map_add, smul_add]
  · rw [edgeOpOf_of_not κ hκ hG, edgeOpOf_of_not, edgeOpOf_of_not, add_zero]
    · rwa [connected_conj_swap_ihx_iff hp (by decide) (by decide)]
    · rwa [connected_conj_swap_ihx_iff hp (by decide) (by decide)]

/-- The edge insertion as a bilinear map: the class of a connected trivalent graph without legs,
modulo AS and IHX, acts on the space of diagrams on a skeleton without link relations by the
operator of edge insertion of the graph; the class of a graph that is not connected acts by
zero. -/
def edgeOp : Space k Empty →ₗ[k] TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  Space.lift (fun n G => edgeOpOf κ hκ n G) (edgeOpOf_relabel κ hκ)
    (fun n G v _ _ hij => edgeOpOf_swap_slots κ hκ n G v hij)
    (fun n G _ _ hvw hp => edgeOpOf_ihx κ hκ n G hvw hp)

variable {W : Type} [Fintype W] [DecidableEq W] {G : Diagram W Empty}

/-- The class of a connected graph acts by the operator of edge insertion of the graph. -/
theorem edgeOp_cls (hG : G.Connected) (a : HalfEdge W Empty) :
    edgeOp (k := k) κ hκ (G.cls k) = edgeInsLift κ G a hκ := by
  obtain ⟨a0, rfl⟩ := (vertexEquiv Empty (Fintype.equivFin W)).symm.surjective a
  rw [Diagram.cls, edgeOp, Space.lift_of,
    edgeOpOf_of_connected κ hκ (hG.relabel _) a0]
  refine hom_ext fun D => ?_
  rw [edgeInsLift_of, edgeInsLift_of, edgeInsOf, edgeInsOf,
    edgeInsSum_relabel_left hG _ (Fintype.equivFin W) a0 _]

/-- The class of a connected graph sends the class of a diagram with connected graph to the
class of the graph of the diagram with the connected graph inserted into any edge, placed on the
diagram. -/
theorem edgeOp_cls_of_connected (hG : G.Connected) {D : TangleDiagram S}
    (hD : D.graph.Connected) (a : HalfEdge W Empty) (h : HalfEdge D.V D.L) :
    edgeOp κ hκ (G.cls k) (of k κ D) = ofGraph κ D (edgeInsCls k G a D.graph h) := by
  have hN : ((Fintype.card D.V + Fintype.card D.L : ℕ) : k) ≠ 0 := by
    rw [Nat.cast_ne_zero, ← Fintype.card_sum]
    have := hD.1
    exact Fintype.card_ne_zero
  rw [edgeOp_cls κ hκ hG a, edgeInsLift_of, edgeInsOf, edgeInsSum_eq_of_connected G a hD h,
    map_nsmul, ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hN, one_smul]

/-- The class of a connected graph sends the class of a diagram with connected graph into the
span of the classes of the diagrams with connected graph whose degree is that of the diagram plus
half the number of the vertices of the graph. -/
theorem edgeOp_cls_of_mem (hG : G.Connected) {D : TangleDiagram S} (hD : D.graph.Connected) :
    edgeOp κ hκ (G.cls k) (of k κ D) ∈ Submodule.span k {x | ∃ E : TangleDiagram S,
      E.graph.Connected ∧ E.degree = Fintype.card W / 2 + D.degree ∧ x = of k κ E} := by
  obtain ⟨a⟩ := hG.nonempty_halfEdge
  obtain ⟨h⟩ := hD.nonempty_halfEdge
  by_cases hC : (Diagram.connSum G D.graph a h).Connected
  · have hC' := hC.relabelLegs (Equiv.emptySum Empty D.L)
    obtain ⟨l⟩ : Nonempty D.L := by
      rcases h with ⟨v, -⟩ | l
      · exact (D.linked_leg v).nonempty
      · exact ⟨l⟩
    rw [edgeOp_cls_of_connected κ hκ hG hD a h, edgeInsCls, ← cls_relabelLegs,
      ofGraph_cls κ D _ (hC'.legLinked l)]
    refine Submodule.subset_span ⟨_, hC', ?_, rfl⟩
    have h1 := (D.withGraph _ (hC'.legLinked l)).even_card_halfEdge
    have h2 := D.even_card_halfEdge
    change Even (Fintype.card (W ⊕ D.V) * 3 + Fintype.card D.L) at h1
    change (Fintype.card (W ⊕ D.V) + Fintype.card D.L) / 2 =
      Fintype.card W / 2 + (Fintype.card D.V + Fintype.card D.L) / 2
    rw [Fintype.card_sum] at h1 ⊢
    rw [Nat.even_iff] at h1 h2
    omega
  · rw [cls_eq_zero_of_connSum_not_connected hG hD a h hC, map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _

/-- The edge insertion of an element of the connected part of the space of trivalent graphs
without legs keeps the span of the classes of the diagrams with connected graph. -/
theorem edgeOp_mem {x : Space k Empty} (hx : x ∈ connSubmodule k Empty) {d : TangleSpace k κ}
    (hd : d ∈ Submodule.span k {y | ∃ D : TangleDiagram S, D.graph.Connected ∧ y = of k κ D}) :
    edgeOp κ hκ x d ∈
      Submodule.span k {y | ∃ D : TangleDiagram S, D.graph.Connected ∧ y = of k κ D} := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨n, G, hG, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hd
    · rintro _ ⟨D, hD, rfl⟩
      rw [← cls_fin]
      exact Submodule.span_mono (fun _ hy => hy.imp fun _ hE => ⟨hE.1, hE.2.2⟩)
        (edgeOp_cls_of_mem κ hκ hG hD)
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
    · intro r a _ ha; rw [map_smul]; exact Submodule.smul_mem _ r ha
  · rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ ha hb
  · intro r a _ ha; rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r ha

variable {W₂ : Type} [Fintype W₂] [DecidableEq W₂] {G₂ : Diagram W₂ Empty}

/-- On the class of a diagram with connected graph, the class of the connected sum of two
connected graphs acts as the composite of the two classes. -/
theorem edgeOp_connSumMap_cls (hG : G.Connected) (hG₂ : G₂.Connected) {D : TangleDiagram S}
    (hD : D.graph.Connected) :
    edgeOp κ hκ (connSumMap k (G.cls k) (G₂.cls k)) (of k κ D) =
      edgeOp κ hκ (G.cls k) (edgeOp κ hκ (G₂.cls k) (of k κ D)) := by
  obtain ⟨a⟩ := hG.nonempty_halfEdge
  obtain ⟨b⟩ := hG₂.nonempty_halfEdge
  obtain ⟨h⟩ := hD.nonempty_halfEdge
  by_cases hC : (Diagram.connSum G G₂ a b).Connected
  swap
  · have h0 : G.cls k = 0 := cls_eq_zero_of_connSum_not_connected hG hG₂ a b hC
    simp only [h0, map_zero, LinearMap.zero_apply]
  by_cases hC' : (Diagram.connSum G₂ D.graph (G₂.pair b) h).Connected
  swap
  · have h0 : G₂.cls k = 0 := cls_eq_zero_of_connSum_not_connected hG₂ hD (G₂.pair b) h hC'
    simp only [h0, map_zero, LinearMap.zero_apply]
  have hb : b ≠ G₂.pair b := (G₂.pair_ne b).symm
  obtain ⟨l⟩ : Nonempty D.L := by
    rcases h with ⟨v, -⟩ | l
    · exact (D.linked_leg v).nonempty
    · exact ⟨l⟩
  have hC₂ := hC'.relabelLegs (Equiv.emptySum Empty D.L)
  have hI : edgeOp κ hκ (G₂.cls k) (of k κ D) = of k κ (D.withGraph _ (hC₂.legLinked l)) := by
    rw [edgeOp_cls_of_connected κ hκ hG₂ hD (G₂.pair b) h, edgeInsCls, ← cls_relabelLegs,
      ofGraph_cls κ D _ (hC₂.legLinked l)]
  have hR := edgeOp_cls_of_connected (k := k) κ hκ hG (D := D.withGraph _ (hC₂.legLinked l)) hC₂ a
    (legEquiv _ (Equiv.emptySum Empty D.L) (sumEquiv _ _ _ _ (Sum.inl b)))
  rw [hI, hR, connSumMap_cls_cls k hG hG₂ a b, ← cls_relabelLegs,
    edgeOp_cls_of_connected κ hκ (hC.relabelLegs _) hD
      (legEquiv _ (Equiv.sumEmpty Empty Empty) (sumEquiv _ _ _ _ (Sum.inr (G₂.pair b)))) h,
    ← edgeInsCls_connSum G G₂ D.graph a hb h]
  rfl

/-- On the span of the classes of the diagrams with connected graph, the connected sum of two
elements of the connected part of the space of trivalent graphs without legs acts as the
composite of the two elements. -/
theorem edgeOp_connSumMap {x y : Space k Empty} (hx : x ∈ connSubmodule k Empty)
    (hy : y ∈ connSubmodule k Empty) {d : TangleSpace k κ}
    (hd : d ∈ Submodule.span k {z | ∃ D : TangleDiagram S, D.graph.Connected ∧ z = of k κ D}) :
    edgeOp κ hκ (connSumMap k x y) d = edgeOp κ hκ x (edgeOp κ hκ y d) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨n, G, hG, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨m, G₂, hG₂, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hd
      · rintro _ ⟨D, hD, rfl⟩
        rw [← cls_fin n G, ← cls_fin m G₂]
        exact edgeOp_connSumMap_cls κ hκ hG hG₂ hD
      · simp only [map_zero]
      · intro a b _ _ ha hb; simp only [map_add, ha, hb]
      · intro r a _ ha; simp only [map_smul, ha]
    · simp only [map_zero, LinearMap.zero_apply]
    · intro a b _ _ ha hb; simp only [map_add, LinearMap.add_apply, ha, hb]
    · intro r a _ ha; simp only [map_smul, LinearMap.smul_apply, ha]
  · simp only [map_zero, LinearMap.zero_apply]
  · intro a b _ _ ha hb; simp only [map_add, LinearMap.add_apply, ha, hb]
  · intro r a _ ha; simp only [map_smul, LinearMap.smul_apply, ha]

end graph

end TangleSpace

end Jacobi

end
