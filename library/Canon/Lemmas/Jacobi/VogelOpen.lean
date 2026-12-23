import Canon.Jacobi.VertexAction
import Canon.Jacobi.TangleInsertion
import Canon.Jacobi.TangleLift
import Canon.Lemmas.Jacobi.VogelRing
import Canon.Lemmas.Jacobi.LinkRelation

/-!
# The vertex action of Vogel's `Λ` on the graphs of diagrams on a skeleton

An operation on the spaces of graphs modulo AS and IHX that commutes with the renaming of the legs
can be applied to the graph of a diagram on a skeleton, the legs staying in place. The result
respects the identification of diagrams and the AS and IHX relations. For the vertex action of
`Λ` it is the insertion at any trivalent vertex of a connected diagram, it is multiplicative and
unital, and its values are combinations of connected diagrams with a trivalent vertex.
-/

noncomputable section

namespace Jacobi

open TangleDiagram Diagram

namespace Diagram

variable {V W L M : Type*}

/-- Transporting a graph along bijections of the vertices and of the legs is renaming the legs and
then the vertices. -/
theorem map_sumCongr_eq (G : Diagram V L) (f : V ≃ W) (g : L ≃ M) :
    G.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g) =
      (G.relabelLegs g).relabel f := by
  rw [relabelLegs, relabel, map_map]
  congr 1
  ext x
  rcases x with ⟨v, i⟩ | l <;> rfl

/-- A graph in which every trivalent vertex is joined to a leg by a chain of edges keeps this
property when its legs are renamed along a bijection. -/
theorem LegLinked.relabelLegs {G : Diagram V L} (h : G.LegLinked) (g : L ≃ M) :
    (G.relabelLegs g).LegLinked := by
  have h' := h.map_equiv (Equiv.refl V) g
  rwa [map_sumCongr_eq, relabel_refl] at h'

/-- A graph with its legs renamed along a bijection has every trivalent vertex joined to a leg by a
chain of edges exactly when the graph itself has. -/
theorem legLinked_relabelLegs_iff {G : Diagram V L} (g : L ≃ M) :
    (G.relabelLegs g).LegLinked ↔ G.LegLinked := by
  refine ⟨fun h => ?_, fun h => h.relabelLegs g⟩
  have h' := h.relabelLegs g.symm
  have e : (G.relabelLegs g).relabelLegs g.symm = G := by
    rw [Diagram.relabelLegs, Diagram.relabelLegs, map_map]
    ext x
    rcases x with ⟨v, i⟩ | l <;> simp [legEquiv]
  rwa [e] at h'

/-- In a connected graph with a leg, every trivalent vertex is joined to a leg. -/
theorem Connected.legLinked {G : Diagram V L} (hG : G.Connected) (l : L) : G.LegLinked :=
  fun _ => ⟨l, hG.2 _ _⟩

end Diagram

namespace TangleSpace

variable {k : Type*} [CommRing k] {S : Type} (κ : S → SiteKind)

/-- A graph with a trivalent vertex that is joined to no leg gives zero. -/
theorem ofGraph_cls_of_not (D : TangleDiagram S) {V : Type} [Fintype V] [DecidableEq V]
    (G : Diagram V D.L) (h : ¬ G.LegLinked) : ofGraph (k := k) κ D (G.cls k) = 0 := by
  have h' : ¬ (G.relabel (Fintype.equivFin V)).LegLinked :=
    fun h' => h ((legLinked_relabel_iff _).mp h')
  rw [Diagram.cls, ofGraph, Space.lift_of, dif_neg h']

/-- Replacing the graph of a diagram depends only on the places of its legs: for two diagrams
whose legs correspond by a bijection that respects their places at the sites, a graph on the legs
of the first and the same graph with its legs renamed give the same class. -/
theorem ofGraph_relabelLegs {D E : TangleDiagram S} (g : D.L ≃ E.L)
    (hlegs : ∀ s, (κ s).SameLegs (E.legs s) ((D.legs s).map g)) (x : Space k D.L) :
    ofGraph κ E (Space.relabelLegs k g x) = ofGraph (k := k) κ D x := by
  have h : (ofGraph (k := k) κ E).comp (Space.relabelLegs k g) = ofGraph κ D :=
    Space.hom_ext fun n G => by
      rw [LinearMap.comp_apply, Space.relabelLegs_of, ← Diagram.cls_fin, ← Diagram.cls_fin]
      by_cases hG : G.LegLinked
      · have hG' : (G.relabelLegs g).LegLinked := (legLinked_relabelLegs_iff g).mpr hG
        rw [ofGraph_cls κ E _ hG', ofGraph_cls κ D _ hG]
        have e : G.relabelLegs g = G.map (Equiv.sumCongr
            (Equiv.prodCongr (Equiv.refl (Fin n)) (Equiv.refl (Fin 3))) g) := by
          rw [map_sumCongr_eq, relabel_refl]
        exact of_iso ⟨Equiv.refl _, g, e, hlegs⟩
      · have hG' : ¬ (G.relabelLegs g).LegLinked :=
          fun h' => hG ((legLinked_relabelLegs_iff g).mp h')
        rw [ofGraph_cls_of_not κ E _ hG', ofGraph_cls_of_not κ D _ hG]
  exact LinearMap.congr_fun h x

/-- A linear map on the space of diagrams whose values on the classes of the diagrams lie in a
submodule takes all its values in that submodule. -/
theorem apply_mem_of_forall_of {M : Type*} [AddCommGroup M] [Module k M]
    (F : TangleSpace k κ →ₗ[k] M) (q : Submodule k M) (h : ∀ D, F (of k κ D) ∈ q)
    (x : TangleSpace k κ) : F x ∈ q := by
  induction x using induction_on with
  | h0 => rw [map_zero]; exact q.zero_mem
  | hof D => exact h D
  | hadd x y hx hy => rw [map_add]; exact q.add_mem hx hy
  | hsmul r x hx => rw [map_smul]; exact q.smul_mem r hx

section natural

variable (φ : ∀ (L : Type) [DecidableEq L], Space k L →ₗ[k] Space k L)

/-- An operation on graphs that commutes with the renaming of the legs takes equal values on the
graphs of identified diagrams. -/
theorem ofGraph_apply_cls_iso
    (hφ : ∀ (L M : Type) [DecidableEq L] [DecidableEq M] (e : L ≃ M) (x : Space k L),
      Space.relabelLegs k e (φ L x) = φ M (Space.relabelLegs k e x))
    {D E : TangleDiagram S} (h : TangleDiagram.Iso κ D E) :
    ofGraph κ E (φ E.L (E.graph.cls k)) = ofGraph κ D (φ D.L (D.graph.cls k)) := by
  obtain ⟨f, g, hgraph, hlegs⟩ := h
  rw [hgraph, map_sumCongr_eq, Diagram.cls_relabel, Diagram.cls_relabelLegs, ← hφ,
    ofGraph_relabelLegs κ g hlegs]

/-- An operation on graphs applied to the graph of a diagram respects AS. -/
theorem ofGraph_apply_cls_swapSlots (D : TangleDiagram S) (v : D.V) {i j : Fin 3} (hij : i ≠ j) :
    ofGraph κ (D.swapSlots v i j) (φ (D.swapSlots v i j).L ((D.swapSlots v i j).graph.cls k)) =
      - ofGraph κ D (φ D.L (D.graph.cls k)) := by
  change ofGraph κ D (φ D.L
    ((D.graph.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).cls k)) = _
  rw [Diagram.cls_swap_slots _ _ hij, map_neg, map_neg]

/-- An operation on graphs applied to the graph of a diagram respects IHX. -/
theorem ofGraph_apply_cls_ihx (D : TangleDiagram S) (v w : D.V)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    ofGraph κ D (φ D.L (D.graph.cls k)) =
      ofGraph κ (D.ihxSwap v w 1 hD (by decide))
          (φ (D.ihxSwap v w 1 hD (by decide)).L ((D.ihxSwap v w 1 hD (by decide)).graph.cls k)) +
        ofGraph κ (D.ihxSwap v w 2 hD (by decide))
          (φ (D.ihxSwap v w 2 hD (by decide)).L
            ((D.ihxSwap v w 2 hD (by decide)).graph.cls k)) := by
  change _ = ofGraph κ D (φ D.L
      ((D.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))).cls k)) +
    ofGraph κ D (φ D.L ((D.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))).cls k))
  rw [← map_add, ← map_add, ← Diagram.cls_ihx _ hvw hD]

end natural

end TangleSpace

namespace Lambda

open TangleSpace

variable {S : Type} (κ : S → SiteKind)

/-- The vertex action on the graph of a connected diagram is the insertion at any of its
trivalent vertices. -/
theorem ofGraph_act_cls (u : Lambda) (D : TangleDiagram S) (hD : D.graph.Connected) (v : D.V) :
    ofGraph κ D (act D.L u (D.graph.cls ℚ)) = D.vertexAct (κ := κ) v u := by
  rw [act_cls u D.graph hD v]
  rfl

/-- The vertex action sends the graph of a diagram that is not connected to zero. -/
theorem ofGraph_act_cls_of_not_connected (u : Lambda) (D : TangleDiagram S)
    (hD : ¬ D.graph.Connected) : ofGraph κ D (act D.L u (D.graph.cls ℚ)) = 0 := by
  rw [Diagram.cls, act_of_not_connected u _ _ fun h => hD ((connected_relabel_iff _).mp h),
    map_zero]

/-- The vertex action sends the graph of a diagram without trivalent vertices to zero. -/
theorem ofGraph_act_cls_of_isEmpty (u : Lambda) (D : TangleDiagram S) [IsEmpty D.V] :
    ofGraph κ D (act D.L u (D.graph.cls ℚ)) = 0 := by
  rw [Diagram.cls_eq_of D.graph (Equiv.equivOfIsEmpty D.V (Fin 0)), act_of]
  exact map_zero _

/-- The insertion of an element of the connected part of the space of diagrams with three legs at
a trivalent vertex of a connected diagram is a combination of connected diagrams with a trivalent
vertex. -/
theorem insertAt_mem_span (D : TangleDiagram S) (hD : D.graph.Connected) (v : D.V)
    {x : Space ℚ (Fin 3)} (hx : x ∈ connSubmodule ℚ (Fin 3)) :
    TangleDiagram.insertAt ℚ (κ := κ) D v x ∈ Submodule.span ℚ
      {y | ∃ E : TangleDiagram S, E.graph.Connected ∧ Nonempty E.V ∧ y = of ℚ κ E} := by
  refine Submodule.span_induction (p := fun x _ => TangleDiagram.insertAt ℚ (κ := κ) D v x ∈
    Submodule.span ℚ {y | ∃ E : TangleDiagram S, E.graph.Connected ∧ Nonempty E.V ∧
      y = of ℚ κ E}) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨n, E, hE, rfl⟩
    obtain ⟨l, -⟩ := D.linked_leg v
    have hG : (D.graph.replaceVertex v E hE.legsOnVertices).Connected := hD.replaceVertex v hE
    have hl : (D.graph.replaceVertex v E hE.legsOnVertices).LegLinked := hG.legLinked l
    obtain ⟨w⟩ := nonempty_of_connected_three hE
    rw [TangleDiagram.insertAt, LinearMap.comp_apply, Diagram.insertAt_of,
      Diagram.insertCls_of_legsOnVertices _ _ hE.legsOnVertices, ofGraph_cls κ D _ hl]
    exact Submodule.subset_span ⟨_, hG, ⟨Sum.inl w⟩, rfl⟩
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro r a _ ha; rw [map_smul]; exact Submodule.smul_mem _ r ha

/-- The vertex action on the graph of a diagram is a combination of connected diagrams with a
trivalent vertex. -/
theorem ofGraph_act_cls_mem (u : Lambda) (D : TangleDiagram S) :
    ofGraph κ D (act D.L u (D.graph.cls ℚ)) ∈ Submodule.span ℚ
      {y | ∃ E : TangleDiagram S, E.graph.Connected ∧ Nonempty E.V ∧ y = of ℚ κ E} := by
  by_cases hD : D.graph.Connected
  · rcases isEmpty_or_nonempty D.V with hV | ⟨⟨v⟩⟩
    · rw [ofGraph_act_cls_of_isEmpty]; exact Submodule.zero_mem _
    · rw [ofGraph_act_cls κ u D hD v]
      exact insertAt_mem_span κ D hD v (val_mem_conn u)
  · rw [ofGraph_act_cls_of_not_connected κ u D hD]; exact Submodule.zero_mem _

/-- The unit of `Λ` fixes the class of a connected diagram with a trivalent vertex. -/
theorem ofGraph_act_one_cls (D : TangleDiagram S) (hD : D.graph.Connected) [Nonempty D.V] :
    ofGraph κ D (act D.L 1 (D.graph.cls ℚ)) = of ℚ κ D := by
  rw [act_one_cls D.graph hD, ofGraph_cls κ D D.graph D.linked_leg]
  rfl

/-- A linear map that applies the vertex action of `u` to the graph of every diagram commutes
with replacing the graph of a diagram, on the connected graphs. -/
theorem apply_ofGraph_of_mem_conn (u : Lambda) (F : TangleSpace ℚ κ →ₗ[ℚ] TangleSpace ℚ κ)
    (hF : ∀ E : TangleDiagram S, F (of ℚ κ E) = ofGraph κ E (act E.L u (E.graph.cls ℚ)))
    (D : TangleDiagram S) (l : D.L) {x : Space ℚ D.L} (hx : x ∈ connSubmodule ℚ D.L) :
    F (ofGraph κ D x) = ofGraph κ D (act D.L u x) := by
  refine Submodule.span_induction
    (p := fun x _ => F (ofGraph κ D x) = ofGraph κ D (act D.L u x)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨n, G, hG, rfl⟩
    rw [← Diagram.cls_fin, ofGraph_cls κ D G (hG.legLinked l), hF]
    rfl
  · simp
  · intro a b _ _ ha hb; rw [map_add, map_add, map_add, map_add, ha, hb]
  · intro r a _ ha; rw [map_smul, map_smul, map_smul, map_smul, ha]

/-- Applying the vertex action of `w` and then that of `u` to the graph of a diagram is applying
the vertex action of the product `u * w`. -/
theorem apply_ofGraph_act_cls (u w : Lambda) (F : TangleSpace ℚ κ →ₗ[ℚ] TangleSpace ℚ κ)
    (hF : ∀ E : TangleDiagram S, F (of ℚ κ E) = ofGraph κ E (act E.L u (E.graph.cls ℚ)))
    (D : TangleDiagram S) :
    F (ofGraph κ D (act D.L w (D.graph.cls ℚ))) =
      ofGraph κ D (act D.L (u * w) (D.graph.cls ℚ)) := by
  by_cases hD : D.graph.Connected
  · have hl : Nonempty D.L := by
      obtain ⟨v | l⟩ := hD.1
      · exact ⟨(D.linked_leg v).choose⟩
      · exact ⟨l⟩
    obtain ⟨l⟩ := hl
    rw [apply_ofGraph_of_mem_conn κ u F hF D l (act_mem_conn w _), act_mul]
  · rw [ofGraph_act_cls_of_not_connected κ w D hD, ofGraph_act_cls_of_not_connected κ _ D hD,
      map_zero]

end Lambda

end Jacobi
