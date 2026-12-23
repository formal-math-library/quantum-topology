import Canon.Lemmas.Jacobi.EdgeAction

/-!
# The sum of the edge insertions without the average

For a connected trivalent graph `G` without legs and a diagram `D` on a skeleton, the sum over
the trivalent vertices and the legs of `D` of the classes of the diagrams with `G` inserted into
an edge there respects AS, IHX and STU, just as the average does. The operator so obtained
multiplies the operator of edge insertion by the number of the vertices of the diagram,
trivalent and univalent together: on the chord diagram with one chord it is twice the edge
insertion.
-/

noncomputable section

namespace Jacobi

open Equiv Diagram

namespace TangleSpace

open TangleDiagram

section lift

variable {k : Type*} [Field k] [CharZero k] {S : Type} (κ : S → SiteKind)
variable {W : Type} [Fintype W] [DecidableEq W] (G : Diagram W Empty) (a : HalfEdge W Empty)

omit [CharZero k] in
/-- The sum of the insertions takes equal values on identified diagrams. -/
theorem ofGraph_edgeInsSum_iso {D E : TangleDiagram S} (h : Iso κ D E) :
    ofGraph κ E (edgeInsSum k G a E.graph) = ofGraph κ D (edgeInsSum k G a D.graph) := by
  obtain ⟨f, g, hgraph, hlegs⟩ := h
  rw [hgraph, map_sumCongr_eq, edgeInsSum_relabel_right, edgeInsSum_relabelLegs_right,
    ofGraph_relabelLegs κ g hlegs]

/-- The sum of the insertions respects AS. -/
theorem ofGraph_edgeInsSum_swapSlots (D : TangleDiagram S) (v : D.V) {i j : Fin 3}
    (hij : i ≠ j) :
    ofGraph κ (D.swapSlots v i j) (edgeInsSum k G a (D.swapSlots v i j).graph) =
      - ofGraph κ D (edgeInsSum k G a D.graph) := by
  change ofGraph κ D (edgeInsSum k G a
    (D.graph.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))))) = _
  rw [edgeInsSum_swap_slots_right _ _ _ _ hij, map_neg]

/-- The sum of the insertions respects IHX. -/
theorem ofGraph_edgeInsSum_ihx (D : TangleDiagram S) (v w : D.V)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    ofGraph κ D (edgeInsSum k G a D.graph) =
      ofGraph κ (D.ihxSwap v w 1 hD (by decide))
          (edgeInsSum k G a (D.ihxSwap v w 1 hD (by decide)).graph)
        + ofGraph κ (D.ihxSwap v w 2 hD (by decide))
          (edgeInsSum k G a (D.ihxSwap v w 2 hD (by decide)).graph) := by
  change _ = ofGraph κ D (edgeInsSum k G a
      (D.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))))
    + ofGraph κ D (edgeInsSum k G a
      (D.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))))
  rw [← map_add, ← edgeInsSum_ihx_right _ _ _ hvw hD]

/-- The sum of the insertions respects STU. -/
theorem ofGraph_edgeInsSum_stu (D : TangleDiagram S) {s : S} {l₁ l₂ : List D.L} {p q : D.L}
    (hpq : p ≠ q) (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (hl : D.legs s = l₁ ++ p :: q :: l₂) :
    ofGraph κ (D.fuse p q hpq) (edgeInsSum k G a (D.fuse p q hpq).graph) =
      ofGraph κ D (edgeInsSum k G a D.graph)
        - ofGraph κ (D.permLegs (Equiv.swap p q))
          (edgeInsSum k G a (D.permLegs (Equiv.swap p q)).graph) := by
  rw [ofGraph_edgeInsSum_fuse κ D hpq hs hl G a, stuDiff_apply]
  rfl

variable (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk)

/-- The operator on the space of diagrams on a skeleton without link relations that sends a
diagram to the sum, over its trivalent vertices and its legs, of the diagrams with `G`, cut open
at the edge of `a`, inserted into an edge at that vertex or leg. -/
def edgeSumLift : TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  lift (fun D => ofGraph κ D (edgeInsSum k G a D.graph))
    (fun _ _ h => ofGraph_edgeInsSum_iso κ G a h)
    (fun D v _ _ hij => ofGraph_edgeInsSum_swapSlots κ G a D v hij)
    (fun D v w hD hvw => ofGraph_edgeInsSum_ihx κ G a D v w hD hvw)
    (fun D _ _ _ _ _ hpq hs hl => ofGraph_edgeInsSum_stu κ G a D hpq hs hl)
    (fun _ s _ hs _ => absurd hs (hκ s))

theorem edgeSumLift_of (D : TangleDiagram S) :
    edgeSumLift κ G a hκ (of k κ D) = ofGraph κ D (edgeInsSum k G a D.graph) :=
  lift_of _ _ _ _ _ _ D

/-- The sum of the insertions is the average of the insertions, multiplied by the number of the
vertices of the diagram, trivalent and univalent together. -/
theorem edgeSumLift_of_eq_smul (D : TangleDiagram S) :
    edgeSumLift κ G a hκ (of k κ D) =
      ((Fintype.card D.V + Fintype.card D.L : ℕ) : k) • edgeInsLift κ G a hκ (of k κ D) := by
  rw [edgeSumLift_of, edgeInsLift_of, edgeInsOf, smul_smul]
  by_cases hN : ((Fintype.card D.V + Fintype.card D.L : ℕ) : k) = 0
  · have h0 : Fintype.card (D.V ⊕ D.L) = 0 := by
      rw [Fintype.card_sum]
      exact_mod_cast hN
    have : IsEmpty (D.V ⊕ D.L) := Fintype.card_eq_zero_iff.mp h0
    rw [hN, zero_mul, zero_smul, edgeInsSum_eq_sum, Finset.sum_of_isEmpty, map_zero]
  · rw [mul_inv_cancel₀ hN, one_smul]

variable {G} in
/-- The sum of the insertions of a connected graph does not depend on the edge at which the
graph is cut open. -/
theorem edgeSumLift_eq (hG : G.Connected) (a a' : HalfEdge W Empty) :
    edgeSumLift (k := k) κ G a hκ = edgeSumLift κ G a' hκ := by
  refine hom_ext fun D => ?_
  rw [edgeSumLift_of_eq_smul, edgeSumLift_of_eq_smul, edgeInsLift_eq κ hκ hG a a']

end lift

section graph

variable {k : Type*} [Field k] [CharZero k] {S : Type} (κ : S → SiteKind)
  (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk)

open Classical in
/-- The sum of the insertions of a connected graph without legs on a standard vertex set, cut
open at one of its edges; zero when the graph is not connected. -/
def edgeSumOpOf (n : ℕ) (G : Diagram (Fin n) Empty) : TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  if h : G.Connected then edgeSumLift κ G (Classical.choice h.nonempty_halfEdge) hκ else 0

/-- On a diagram, the sum of the insertions of a graph is the edge insertion of the graph,
multiplied by the number of the vertices of the diagram, trivalent and univalent together. -/
theorem edgeSumOpOf_of (n : ℕ) (G : Diagram (Fin n) Empty) (D : TangleDiagram S) :
    edgeSumOpOf κ hκ n G (of k κ D) =
      ((Fintype.card D.V + Fintype.card D.L : ℕ) : k) • edgeOpOf κ hκ n G (of k κ D) := by
  by_cases hG : G.Connected
  · rw [edgeSumOpOf, edgeOpOf, dif_pos hG, dif_pos hG, edgeSumLift_of_eq_smul]
  · rw [edgeSumOpOf, edgeOpOf, dif_neg hG, dif_neg hG, LinearMap.zero_apply, smul_zero]

theorem edgeSumOpOf_relabel (n : ℕ) (G : Diagram (Fin n) Empty) (f : Equiv.Perm (Fin n)) :
    edgeSumOpOf (k := k) κ hκ n (G.relabel f) = edgeSumOpOf κ hκ n G :=
  hom_ext fun D => by rw [edgeSumOpOf_of, edgeSumOpOf_of, edgeOpOf_relabel]

theorem edgeSumOpOf_swap_slots (n : ℕ) (G : Diagram (Fin n) Empty) (v : Fin n) {i j : Fin 3}
    (hij : i ≠ j) :
    edgeSumOpOf (k := k) κ hκ n (G.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) =
      - edgeSumOpOf κ hκ n G :=
  hom_ext fun D => by
    rw [LinearMap.neg_apply, edgeSumOpOf_of, edgeSumOpOf_of, edgeOpOf_swap_slots κ hκ n G v hij,
      LinearMap.neg_apply, smul_neg]

theorem edgeSumOpOf_ihx (n : ℕ) (G : Diagram (Fin n) Empty) {v w : Fin n} (hvw : v ≠ w)
    (hp : G.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    edgeSumOpOf (k := k) κ hκ n G =
      edgeSumOpOf κ hκ n (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) +
        edgeSumOpOf κ hκ n (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) :=
  hom_ext fun D => by
    rw [LinearMap.add_apply, edgeSumOpOf_of, edgeSumOpOf_of, edgeSumOpOf_of,
      edgeOpOf_ihx κ hκ n G hvw hp, LinearMap.add_apply, smul_add]

/-- The sum of the insertions as a bilinear map: the class of a connected trivalent graph
without legs, modulo AS and IHX, acts on the space of diagrams on a skeleton without link
relations by the sum of the insertions of the graph. -/
def edgeSumOp : Space k Empty →ₗ[k] TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  Space.lift (fun n G => edgeSumOpOf κ hκ n G) (edgeSumOpOf_relabel κ hκ)
    (fun n G v _ _ hij => edgeSumOpOf_swap_slots κ hκ n G v hij)
    (fun n G _ _ hvw hp => edgeSumOpOf_ihx κ hκ n G hvw hp)

/-- On a diagram, the sum of the insertions is the edge insertion, multiplied by the number of
the vertices of the diagram, trivalent and univalent together. -/
theorem edgeSumOp_of (x : Space k Empty) (D : TangleDiagram S) :
    edgeSumOp κ hκ x (of k κ D) =
      ((Fintype.card D.V + Fintype.card D.L : ℕ) : k) • edgeOp κ hκ x (of k κ D) := by
  induction x using Space.induction_on with
  | h0 => simp
  | hof n G => rw [edgeSumOp, edgeOp, Space.lift_of, Space.lift_of, edgeSumOpOf_of]
  | hadd x y hx hy => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hy,
      smul_add]
  | hsmul r x hx => rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hx,
      smul_comm]

/-- The sum of the insertions of an element of the connected part of the space of trivalent
graphs without legs keeps the span of the classes of the diagrams with connected graph. -/
theorem edgeSumOp_mem {x : Space k Empty} (hx : x ∈ connSubmodule k Empty) {d : TangleSpace k κ}
    (hd : d ∈ Submodule.span k {y | ∃ D : TangleDiagram S, D.graph.Connected ∧ y = of k κ D}) :
    edgeSumOp κ hκ x d ∈
      Submodule.span k {y | ∃ D : TangleDiagram S, D.graph.Connected ∧ y = of k κ D} := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hd
  · rintro _ ⟨D, hD, rfl⟩
    rw [edgeSumOp_of]
    exact Submodule.smul_mem _ _ (edgeOp_mem κ hκ hx (Submodule.subset_span ⟨D, hD, rfl⟩))
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro r a _ ha; rw [map_smul]; exact Submodule.smul_mem _ r ha

end graph

end TangleSpace

end Jacobi
