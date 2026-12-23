import Canon.Lemmas.Jacobi.EdgeSlide
import Canon.Lemmas.Jacobi.ConnSum

/-!
# Inserting a graph without legs into an edge of a graph with legs

The connected sum of a graph `G` without legs and a graph `Γ` that may have legs, along a
half-edge of each, inserts `G`, cut open at an edge, into an edge of `Γ`. Its class modulo AS and
IHX depends only on the components of the two half-edges, and it is compatible with the AS and
IHX relations in both graphs. The sum of these classes over all trivalent vertices and legs of
`Γ` is the operation that is compatible with the STU relation.
-/

noncomputable section

namespace Jacobi

open Equiv

namespace Diagram

variable {V W L M V' W' : Type*}

/-- A half-edge at a trivalent vertex or at a leg: slot `0` of the vertex, or the half-edge of the
leg. -/
def halfEdgeAt : V ⊕ L → HalfEdge V L
  | Sum.inl v => Sum.inl (v, 0)
  | Sum.inr l => Sum.inr l

section cls

variable [DecidableEq V] [DecidableEq W] [DecidableEq L] [Fintype V] [Fintype W]
variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- The class of the connected sum of a graph without legs and a graph that may have legs
depends only on the components of the two half-edges along which it is taken. -/
theorem cls_connSum_eq_of_linked_legs (G : Diagram W Empty) (Γ : Diagram V L)
    {a a' : HalfEdge W Empty} {h h' : HalfEdge V L}
    (ha : G.Linked (vertexOf a) (vertexOf a')) (hh : Γ.Linked (vertexOf h) (vertexOf h')) :
    (connSum G Γ a h).cls R = (connSum G Γ a' h').cls R := by
  rw [connSum, connSum]
  refine cls_conj_swap_eq_of_linked_of_closed (G.sum Γ)
    (Finset.univ.map ⟨(Sum.inl : W → W ⊕ V), Sum.inl_injective⟩)
    (sum_pair_mem_slotsOf_inl G Γ) ?_ ?_ ?_ ?_
  · obtain ⟨u, i, rfl⟩ := exists_eq_inl a
    exact mem_slotsOf.mpr ⟨Sum.inl u, Finset.mem_map.mpr ⟨u, Finset.mem_univ _, rfl⟩, i, rfl⟩
  · intro hmem
    obtain ⟨v', hv', i, hi⟩ := mem_slotsOf.mp hmem
    obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hv'
    rcases h with ⟨v, j⟩ | l <;> simp at hi
  · rw [vertexOf_sumEquiv_inl, vertexOf_sumEquiv_inl]
    exact Linked.sum_inl Γ ha
  · rw [vertexOf_sumEquiv_inr, vertexOf_sumEquiv_inr]
    exact Linked.sum_inr G hh

variable (R) in
/-- The class, among the graphs on the legs of `Γ`, of the graph obtained by inserting the graph
`G` without legs, cut open at the edge of its half-edge `a`, into the edge of the half-edge `h`
of `Γ`. -/
def edgeInsCls (G : Diagram W Empty) (a : HalfEdge W Empty) (Γ : Diagram V L)
    (h : HalfEdge V L) : Space R L :=
  Space.relabelLegs R (Equiv.emptySum Empty L) ((connSum G Γ a h).cls R)

/-- The class of an insertion depends only on the components of the two half-edges. -/
theorem edgeInsCls_eq_of_linked (G : Diagram W Empty) (Γ : Diagram V L)
    {a a' : HalfEdge W Empty} {h h' : HalfEdge V L}
    (ha : G.Linked (vertexOf a) (vertexOf a')) (hh : Γ.Linked (vertexOf h) (vertexOf h')) :
    edgeInsCls R G a Γ h = edgeInsCls R G a' Γ h' := by
  rw [edgeInsCls, edgeInsCls, cls_connSum_eq_of_linked_legs G Γ ha hh]

/-- The class of an insertion of a connected graph does not depend on the edge at which it is
cut open. -/
theorem edgeInsCls_eq {G : Diagram W Empty} (hG : G.Connected) (Γ : Diagram V L)
    (a a' : HalfEdge W Empty) (h : HalfEdge V L) :
    edgeInsCls R G a Γ h = edgeInsCls R G a' Γ h :=
  edgeInsCls_eq_of_linked G Γ (hG.2 _ _) (Linked.refl _ _)

section left

variable [Fintype W'] [DecidableEq W']

/-- Renaming the vertices of the inserted graph does not change the class of an insertion. -/
theorem edgeInsCls_relabel_left {G : Diagram W Empty} (hG : G.Connected) (Γ : Diagram V L)
    (f : W ≃ W') (a' : HalfEdge W' Empty) (a : HalfEdge W Empty) (h : HalfEdge V L) :
    edgeInsCls R (G.relabel f) a' Γ h = edgeInsCls R G a Γ h := by
  obtain ⟨a0, rfl⟩ := (vertexEquiv Empty f).surjective a'
  rw [edgeInsCls, connSum_relabel_left, cls_relabel]
  exact edgeInsCls_eq hG Γ a0 a h

/-- AS in the inserted graph. -/
theorem edgeInsCls_swap_slots_left {G : Diagram W Empty} (hG : G.Connected) (Γ : Diagram V L)
    (v : W) {i j : Fin 3} (hij : i ≠ j) (a : HalfEdge W Empty) (h : HalfEdge V L) :
    edgeInsCls R (G.conj (swap (Sum.inl (v, i)) (Sum.inl (v, j)))) a Γ h =
      - edgeInsCls R G a Γ h := by
  obtain ⟨k, hki, hkj⟩ := exists_slot_ne i j
  rw [edgeInsCls_eq (hG.conj_swap_slots v i j) Γ a (Sum.inl (v, k)) h,
    edgeInsCls_eq hG Γ a (Sum.inl (v, k)) h, edgeInsCls, edgeInsCls,
    connSum_conj_swap_left G Γ (by simp [hki]) (by simp [hkj]), ← map_neg]
  congr 1
  exact cls_swap_slots _ (Sum.inl v) hij

/-- IHX in the inserted graph. -/
theorem edgeInsCls_ihx_left {G : Diagram W Empty} (hG : G.Connected) (Γ : Diagram V L)
    {v w : W} (hvw : v ≠ w) (hp : G.pair (Sum.inl (v, 0)) = Sum.inl (w, 0))
    (a : HalfEdge W Empty) (h : HalfEdge V L) :
    edgeInsCls R G a Γ h =
      edgeInsCls R (G.conj (swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) a Γ h +
        edgeInsCls R (G.conj (swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) a Γ h := by
  rw [edgeInsCls_eq hG Γ a (Sum.inl (v, 1)) h,
    edgeInsCls_eq (hG.conj_swap_ihx hp (by decide) (by decide)) Γ a (Sum.inl (v, 1)) h,
    edgeInsCls_eq (hG.conj_swap_ihx hp (by decide) (by decide)) Γ a (Sum.inl (v, 1)) h,
    edgeInsCls, edgeInsCls, edgeInsCls,
    connSum_conj_swap_left G Γ (by simp) (by simp [hvw]),
    connSum_conj_swap_left G Γ (by simp) (by simp [hvw]), ← map_add]
  congr 1
  refine cls_ihx _ (fun h' => hvw (Sum.inl_injective h')) ?_
  have h1 := connSum_pair_inl_of_ne G Γ (Sum.inl (v, 1)) h (z := Sum.inl (v, 0)) (by simp)
    (fun h' => by
      rw [h', G.pair_pair] at hp
      simp at hp)
  rw [hp] at h1
  exact h1

end left

section right

variable [Fintype V'] [DecidableEq V']

omit [Invertible (2 : R)] in
/-- Renaming the vertices of the graph into which the insertion is made. -/
theorem edgeInsCls_relabel_right (G : Diagram W Empty) (a : HalfEdge W Empty) (Γ : Diagram V L)
    (f : V ≃ V') (h : HalfEdge V L) :
    edgeInsCls R G a (Γ.relabel f) (vertexEquiv L f h) = edgeInsCls R G a Γ h := by
  rw [edgeInsCls, connSum_relabel_right, cls_relabel, edgeInsCls]

/-- AS in the graph into which the insertion is made. -/
theorem edgeInsCls_swap_slots_right (G : Diagram W Empty) (a : HalfEdge W Empty)
    (Γ : Diagram V L) (v : V) {i j : Fin 3} (hij : i ≠ j) (h : HalfEdge V L) :
    edgeInsCls R G a (Γ.conj (swap (Sum.inl (v, i)) (Sum.inl (v, j)))) h =
      - edgeInsCls R G a Γ h := by
  obtain ⟨k, hki, hkj⟩ := exists_slot_ne i j
  -- a half-edge at the vertex of `h` that is not exchanged
  obtain ⟨h', hh', h1, h2⟩ : ∃ h' : HalfEdge V L, vertexOf h = vertexOf h' ∧
      h' ≠ Sum.inl (v, i) ∧ h' ≠ Sum.inl (v, j) := by
    by_cases hv : vertexOf h = Sum.inl v
    · exact ⟨Sum.inl (v, k), hv, by simp [hki], by simp [hkj]⟩
    · refine ⟨h, rfl, ?_, ?_⟩ <;> · rintro rfl; exact hv rfl
  rw [edgeInsCls_eq_of_linked G _ (Linked.refl _ _) (Linked.of_eq hh'),
    edgeInsCls_eq_of_linked G Γ (Linked.refl _ _) (Linked.of_eq hh'), edgeInsCls, edgeInsCls,
    connSum_conj_swap_right G Γ a h1 h2, ← map_neg]
  congr 1
  exact cls_swap_slots _ (Sum.inr v) hij

/-- IHX in the graph into which the insertion is made. -/
theorem edgeInsCls_ihx_right (G : Diagram W Empty) (a : HalfEdge W Empty) (Γ : Diagram V L)
    {v w : V} (hvw : v ≠ w) (hp : Γ.pair (Sum.inl (v, 0)) = Sum.inl (w, 0))
    (h : HalfEdge V L) :
    edgeInsCls R G a Γ h =
      edgeInsCls R G a (Γ.conj (swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) h +
        edgeInsCls R G a (Γ.conj (swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) h := by
  -- a half-edge in the component of `h`, in all three graphs, away from the edges that move
  obtain ⟨h', hl, hl1, hl2, h1, h2, h3, h4, h5⟩ : ∃ h' : HalfEdge V L,
      Γ.Linked (vertexOf h) (vertexOf h') ∧
      (Γ.conj (swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))).Linked (vertexOf h) (vertexOf h') ∧
      (Γ.conj (swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))).Linked (vertexOf h) (vertexOf h') ∧
      h' ≠ Sum.inl (v, 2) ∧ h' ≠ Sum.inl (w, 1) ∧ h' ≠ Sum.inl (w, 2) ∧
      h' ≠ Sum.inl (v, 0) ∧ h' ≠ Sum.inl (w, 0) := by
    have key : ∀ E : Diagram V L, E.pair (Sum.inl (v, 0)) = Sum.inl (w, 0) →
        E.Linked (Sum.inl w) (Sum.inl v) := fun E hE => by
      have := E.linked_pair (Sum.inl (v, 0))
      rw [hE] at this
      exact this.symm
    by_cases hv : vertexOf h = Sum.inl v
    · refine ⟨Sum.inl (v, 1), ?_, ?_, ?_, by simp, by simp [hvw], by simp [hvw], by simp,
        by simp [hvw]⟩ <;> exact Linked.of_eq hv
    by_cases hw : vertexOf h = Sum.inl w
    · refine ⟨Sum.inl (v, 1), ?_, ?_, ?_, by simp, by simp [hvw], by simp [hvw], by simp,
        by simp [hvw]⟩
      · rw [hw]; exact key Γ hp
      · rw [hw]; exact key _ (conj_swap_pair_zero hp (by decide) (by decide))
      · rw [hw]; exact key _ (conj_swap_pair_zero hp (by decide) (by decide))
    · refine ⟨h, Linked.refl _ _, Linked.refl _ _, Linked.refl _ _, ?_, ?_, ?_, ?_, ?_⟩ <;>
        · rintro rfl
          first | exact hv rfl | exact hw rfl
  rw [edgeInsCls_eq_of_linked G Γ (Linked.refl _ _) hl,
    edgeInsCls_eq_of_linked G _ (Linked.refl _ _) hl1,
    edgeInsCls_eq_of_linked G _ (Linked.refl _ _) hl2, edgeInsCls, edgeInsCls, edgeInsCls,
    connSum_conj_swap_right G Γ a h1 h2, connSum_conj_swap_right G Γ a h1 h3, ← map_add]
  congr 1
  refine cls_ihx _ (fun h' => hvw (Sum.inr_injective h')) ?_
  have h6 := connSum_pair_inr_of_ne G Γ a h' (z := Sum.inl (v, 0)) (Ne.symm h4)
    (fun h'' => h5 (by rw [← hp, h'', Γ.pair_pair]))
  rw [hp] at h6
  exact h6

omit [Invertible (2 : R)] in
/-- Renaming the legs of the graph into which the insertion is made. -/
theorem edgeInsCls_relabelLegs_right [DecidableEq M] (G : Diagram W Empty)
    (a : HalfEdge W Empty) (Γ : Diagram V L) (e : L ≃ M) (h : HalfEdge V L) :
    edgeInsCls R G a (Γ.relabelLegs e) (legEquiv V e h) =
      Space.relabelLegs R e (edgeInsCls R G a Γ h) := by
  rw [edgeInsCls, edgeInsCls, connSum_relabelLegs_right, cls_relabelLegs,
    Space.relabelLegs_relabelLegs, Space.relabelLegs_relabelLegs]
  congr 2
  ext x
  rcases x with x | x
  · exact x.elim
  · rfl

end right

end cls

section sum

variable [DecidableEq V] [DecidableEq W] [DecidableEq L] [Fintype V] [Fintype W] [Fintype L]
variable {R : Type*} [CommRing R] [Invertible (2 : R)]

variable (R) in
/-- The sum, over the trivalent vertices and the legs of `Γ`, of the classes of the graphs
obtained by inserting `G`, cut open at the edge of `a`, into an edge at that vertex or leg. -/
def edgeInsSum (G : Diagram W Empty) (a : HalfEdge W Empty) (Γ : Diagram V L) : Space R L :=
  ∑ x : V ⊕ L, Space.relabelLegs R (Equiv.emptySum Empty L)
    ((connSum G Γ a (x.elim (fun v => Sum.inl (v, 0)) Sum.inr)).cls R)

omit [Invertible (2 : R)] in
/-- The sum of the insertions is the sum of the classes of the insertions at the half-edges
chosen at the trivalent vertices and at the legs. -/
theorem edgeInsSum_eq_sum (G : Diagram W Empty) (a : HalfEdge W Empty) (Γ : Diagram V L) :
    edgeInsSum R G a Γ = ∑ x : V ⊕ L, edgeInsCls R G a Γ (halfEdgeAt x) := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases x with v | l <;> rfl

/-- In a connected graph all the insertions have the same class, so their sum is a multiple of
any one of them. -/
theorem edgeInsSum_eq_of_connected (G : Diagram W Empty) (a : HalfEdge W Empty)
    {Γ : Diagram V L} (hΓ : Γ.Connected) (h : HalfEdge V L) :
    edgeInsSum R G a Γ = (Fintype.card V + Fintype.card L) • edgeInsCls R G a Γ h := by
  rw [edgeInsSum_eq_sum, Finset.sum_congr rfl fun x _ =>
    edgeInsCls_eq_of_linked (R := R) G Γ (Linked.refl _ (vertexOf a))
      (hΓ.2 (vertexOf (halfEdgeAt x)) (vertexOf h)),
    Finset.sum_const, Finset.card_univ, Fintype.card_sum]

section left

variable [Fintype W'] [DecidableEq W']

/-- Renaming the vertices of the inserted graph does not change the sum of the insertions. -/
theorem edgeInsSum_relabel_left {G : Diagram W Empty} (hG : G.Connected) (Γ : Diagram V L)
    (f : W ≃ W') (a' : HalfEdge W' Empty) (a : HalfEdge W Empty) :
    edgeInsSum R (G.relabel f) a' Γ = edgeInsSum R G a Γ :=
  Finset.sum_congr rfl fun _ _ => edgeInsCls_relabel_left hG Γ f a' a _

/-- AS in the inserted graph, for the sum of the insertions. -/
theorem edgeInsSum_swap_slots_left {G : Diagram W Empty} (hG : G.Connected) (Γ : Diagram V L)
    (v : W) {i j : Fin 3} (hij : i ≠ j) (a : HalfEdge W Empty) :
    edgeInsSum R (G.conj (swap (Sum.inl (v, i)) (Sum.inl (v, j)))) a Γ =
      - edgeInsSum R G a Γ := by
  rw [edgeInsSum_eq_sum, edgeInsSum_eq_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => edgeInsCls_swap_slots_left hG Γ v hij a _

/-- IHX in the inserted graph, for the sum of the insertions. -/
theorem edgeInsSum_ihx_left {G : Diagram W Empty} (hG : G.Connected) (Γ : Diagram V L)
    {v w : W} (hvw : v ≠ w) (hp : G.pair (Sum.inl (v, 0)) = Sum.inl (w, 0))
    (a : HalfEdge W Empty) :
    edgeInsSum R G a Γ =
      edgeInsSum R (G.conj (swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) a Γ +
        edgeInsSum R (G.conj (swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) a Γ := by
  rw [edgeInsSum_eq_sum, edgeInsSum_eq_sum, edgeInsSum_eq_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => edgeInsCls_ihx_left hG Γ hvw hp a _

end left

omit [Invertible (2 : R)] in
/-- Renaming the vertices of the graph into which the insertions are made. -/
theorem edgeInsSum_relabel_right [Fintype V'] [DecidableEq V'] (G : Diagram W Empty)
    (a : HalfEdge W Empty) (Γ : Diagram V L) (f : V ≃ V') :
    edgeInsSum R G a (Γ.relabel f) = edgeInsSum R G a Γ := by
  rw [edgeInsSum_eq_sum, edgeInsSum_eq_sum]
  refine (Fintype.sum_equiv (Equiv.sumCongr f (Equiv.refl L)) _ _ fun x => ?_).symm
  rw [← edgeInsCls_relabel_right G a Γ f (halfEdgeAt x)]
  congr 1
  rcases x with v | l <;> rfl

/-- AS in the graph into which the insertions are made. -/
theorem edgeInsSum_swap_slots_right (G : Diagram W Empty) (a : HalfEdge W Empty)
    (Γ : Diagram V L) (v : V) {i j : Fin 3} (hij : i ≠ j) :
    edgeInsSum R G a (Γ.conj (swap (Sum.inl (v, i)) (Sum.inl (v, j)))) =
      - edgeInsSum R G a Γ := by
  rw [edgeInsSum_eq_sum, edgeInsSum_eq_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => edgeInsCls_swap_slots_right G a Γ v hij _

/-- IHX in the graph into which the insertions are made. -/
theorem edgeInsSum_ihx_right (G : Diagram W Empty) (a : HalfEdge W Empty) (Γ : Diagram V L)
    {v w : V} (hvw : v ≠ w) (hp : Γ.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    edgeInsSum R G a Γ =
      edgeInsSum R G a (Γ.conj (swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) +
        edgeInsSum R G a (Γ.conj (swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) := by
  rw [edgeInsSum_eq_sum, edgeInsSum_eq_sum, edgeInsSum_eq_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => edgeInsCls_ihx_right G a Γ hvw hp _

omit [Invertible (2 : R)] in
/-- Renaming the legs of the graph into which the insertions are made. -/
theorem edgeInsSum_relabelLegs_right [DecidableEq M] [Fintype M] (G : Diagram W Empty)
    (a : HalfEdge W Empty) (Γ : Diagram V L) (e : L ≃ M) :
    edgeInsSum R G a (Γ.relabelLegs e) = Space.relabelLegs R e (edgeInsSum R G a Γ) := by
  rw [edgeInsSum_eq_sum, edgeInsSum_eq_sum, map_sum]
  refine (Fintype.sum_equiv (Equiv.sumCongr (Equiv.refl V) e) _ _ fun x => ?_).symm
  rw [← edgeInsCls_relabelLegs_right G a Γ e (halfEdgeAt x)]
  congr 1
  rcases x with v | l <;> rfl

end sum

end Diagram

end Jacobi

end
