import Canon.Lemmas.Links2.PrincipalGraphPair.Basic
import Canon.Lemmas.SmallIndexSubfactors.Duality.TwistedGraphs
import Canon.Lemmas.Subfactor.Gap.Graded

/-!
# The edges between the principal graphs of a λ-lattice and of its dual

The inclusions of the algebras of a λ-lattice join the vertices of the principal graph of the dual
lattice to vertices of the principal graph, and the proofs count these edges.  For a standard
λ-lattice the two principal graphs have a duality, and the edges are the vertical edges of the
4-partite graph of this pair.

The official pair has vertices in the lowest universe.  A principal graph has countably many
vertices, so that they can be named by the elements of such a type.

* `pair`: the two principal graphs with duality.
* `twistedAdj_eq_card_edge`: the edges are the vertical ones of the 4-partite graph.
* `exists_names`: names of the vertices.
-/

noncomputable section

open LambdaLattice SmallIndexSubfactors Published2.PointedGraph

namespace Published2.Links.TwistedEdges

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}
  (hst : L.IsStandard)

/-! ### Duality -/

/-- The dual of a vertex of the two principal graphs. -/
def dualVertex : L.PrincipalVertex ⊕ L.dual.PrincipalVertex →
    L.PrincipalVertex ⊕ L.dual.PrincipalVertex
  | .inl v => if h : Even v.1 then .inl (evenDual L hst h ⟨v, rfl⟩).1
      else .inr (oddDual L hst (Nat.not_even_iff_odd.1 h) ⟨v, rfl⟩).1
  | .inr w => if h : Even w.1 then .inr (evenDual L.dual (L.dual_isStandard hst) h ⟨w, rfl⟩).1
      else .inl ((oddDual L hst (Nat.not_even_iff_odd.1 h)).symm ⟨w, rfl⟩).1

variable {k : ℕ}

/-- The dual of a vertex of even depth of the principal graph. -/
theorem dualVertex_inl_of_even (hk : Even k) (v : {v : L.PrincipalVertex // v.1 = k}) :
    dualVertex hst (.inl v.1) = .inl (evenDual L hst hk v).1 := by
  obtain ⟨v, rfl⟩ := v
  exact dif_pos hk

/-- The dual of a vertex of odd depth of the principal graph. -/
theorem dualVertex_inl_of_odd (hk : Odd k) (v : {v : L.PrincipalVertex // v.1 = k}) :
    dualVertex hst (.inl v.1) = .inr (oddDual L hst hk v).1 := by
  obtain ⟨v, rfl⟩ := v
  exact dif_neg (Nat.not_even_iff_odd.2 hk)

/-- The dual of a vertex of even depth of the dual principal graph. -/
theorem dualVertex_inr_of_even (hk : Even k) (w : {w : L.dual.PrincipalVertex // w.1 = k}) :
    dualVertex hst (.inr w.1) = .inr (evenDual L.dual (L.dual_isStandard hst) hk w).1 := by
  obtain ⟨w, rfl⟩ := w
  exact dif_pos hk

/-- The dual of a vertex of odd depth of the dual principal graph. -/
theorem dualVertex_inr_of_odd (hk : Odd k) (w : {w : L.dual.PrincipalVertex // w.1 = k}) :
    dualVertex hst (.inr w.1) = .inl ((oddDual L hst hk).symm w).1 := by
  obtain ⟨w, rfl⟩ := w
  exact dif_neg (Nat.not_even_iff_odd.2 hk)

/-- The dual of the dual of a vertex is the vertex. -/
theorem dualVertex_dualVertex (x : L.PrincipalVertex ⊕ L.dual.PrincipalVertex) :
    dualVertex hst (dualVertex hst x) = x := by
  rcases x with v | w
  · rcases Nat.even_or_odd v.1 with h | h
    · rw [dualVertex_inl_of_even hst h ⟨v, rfl⟩, dualVertex_inl_of_even hst h, evenDual_evenDual]
    · rw [dualVertex_inl_of_odd hst h ⟨v, rfl⟩, dualVertex_inr_of_odd hst h,
        Equiv.symm_apply_apply]
  · rcases Nat.even_or_odd w.1 with h | h
    · rw [dualVertex_inr_of_even hst h ⟨w, rfl⟩, dualVertex_inr_of_even hst h, evenDual_evenDual]
    · rw [dualVertex_inr_of_odd hst h ⟨w, rfl⟩, dualVertex_inl_of_odd hst h,
        Equiv.apply_symm_apply]

/-- The depth of a vertex of the two graphs. -/
def level : L.PrincipalVertex ⊕ L.dual.PrincipalVertex → ℕ :=
  Sum.elim (fun v => v.1) fun w => w.1

/-- A vertex and its dual have the same depth. -/
theorem level_dualVertex (x : L.PrincipalVertex ⊕ L.dual.PrincipalVertex) :
    level (dualVertex hst x) = level x := by
  rcases x with v | w
  · rcases Nat.even_or_odd v.1 with h | h
    · rw [dualVertex_inl_of_even hst h ⟨v, rfl⟩]
      exact (evenDual L hst h ⟨v, rfl⟩).2
    · rw [dualVertex_inl_of_odd hst h ⟨v, rfl⟩]
      exact (oddDual L hst h ⟨v, rfl⟩).2
  · rcases Nat.even_or_odd w.1 with h | h
    · rw [dualVertex_inr_of_even hst h ⟨w, rfl⟩]
      exact (evenDual L.dual _ h ⟨w, rfl⟩).2
    · rw [dualVertex_inr_of_odd hst h ⟨w, rfl⟩]
      exact ((oddDual L hst h).symm ⟨w, rfl⟩).2

/-! ### The pair of graphs -/

/-- The principal graph, with its vertices named by the elements of another type. -/
def graph {𝔅 : Type*} [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅] {K : LambdaLattice 𝔅}
    {V : Type} (e : K.PrincipalVertex ≃ V) : PointedGraph V where
  adj v v' := K.principalGraph.adj (e.symm v) (e.symm v')
  adj_comm _ _ := K.principalGraph.adj_comm _ _
  base := e K.principalGraph.base

/-- The depths of the principal graph. -/
theorem isLevel_graph {𝔅 : Type*} [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
    {K : LambdaLattice 𝔅} (hK : K.IsStandard) {V : Type} (e : K.PrincipalVertex ≃ V) :
    IsLevel (graph e) fun v => (e.symm v).1 where
  base := by
    rw [graph, Equiv.symm_apply_apply]
    rfl
  adj v w h := by
    by_contra hc
    rw [not_or] at hc
    refine h ?_
    change (if (e.symm w).1 = (e.symm v).1 + 1 then _
      else if (e.symm v).1 = (e.symm w).1 + 1 then _ else 0) = 0
    rw [if_neg hc.2, if_neg hc.1]
  down v hv := by
    have hG := K.isGraded_wgraph hK
    obtain ⟨u, hu, hadj⟩ := hG.exists_parent (e.symm v) fun h =>
      hv ((e.apply_symm_apply v).symm.trans (congrArg e (hG.eq_base _ h)))
    refine ⟨e u, ?_, ?_⟩
    · change K.principalGraph.adj (e.symm v) (e.symm (e u)) ≠ 0
      rw [Equiv.symm_apply_apply, K.principalGraph.adj_comm]
      exact hadj
    · rw [Equiv.symm_apply_apply]
      exact hu.symm

variable {V W : Type} (e : L.PrincipalVertex ≃ V) (e' : L.dual.PrincipalVertex ≃ W)

include hst in
/-- The depths of the two graphs. -/
theorem depth_eq (x : V ⊕ W) : Sum.elim (depth (graph e)) (depth (graph e')) x =
    level ((Equiv.sumCongr e e').symm x) := by
  rcases x with v | w
  exacts [(isLevel_graph hst e).depth_eq v, (isLevel_graph (L.dual_isStandard hst) e').depth_eq w]

/-- The principal graphs of a standard λ-lattice and of its dual, with duality. -/
def pair : PrincipalGraphPair V W where
  principal := graph e
  dualPrincipal := graph e'
  isConnected_principal := (isLevel_graph hst e).isConnected
  isConnected_dualPrincipal := (isLevel_graph (L.dual_isStandard hst) e').isConnected
  depth_ne_principal _ _ := (isLevel_graph hst e).depth_ne
  depth_ne_dualPrincipal _ _ := (isLevel_graph (L.dual_isStandard hst) e').depth_ne
  dual x := Equiv.sumCongr e e' (dualVertex hst ((Equiv.sumCongr e e').symm x))
  dual_dual x := by
    rw [Equiv.symm_apply_apply, dualVertex_dualVertex, Equiv.apply_symm_apply]
  depth_dual x := by
    rw [depth_eq hst, depth_eq hst, Equiv.symm_apply_apply, level_dualVertex]
  isLeft_dual_inl v := by
    rw [(isLevel_graph hst e).mem_evenVertices]
    change (Equiv.sumCongr e e' (dualVertex hst (.inl (e.symm v)))).isLeft = true ↔ _
    rcases Nat.even_or_odd (e.symm v).1 with h | h
    · rw [dualVertex_inl_of_even hst h ⟨_, rfl⟩]
      exact iff_of_true rfl h
    · rw [dualVertex_inl_of_odd hst h ⟨_, rfl⟩]
      exact iff_of_false Bool.false_ne_true (Nat.not_even_iff_odd.2 h)
  isRight_dual_inr w := by
    rw [(isLevel_graph (L.dual_isStandard hst) e').mem_evenVertices]
    change (Equiv.sumCongr e e' (dualVertex hst (.inr (e'.symm w)))).isRight = true ↔ _
    rcases Nat.even_or_odd (e'.symm w).1 with h | h
    · rw [dualVertex_inr_of_even hst h ⟨_, rfl⟩]
      exact iff_of_true rfl h
    · rw [dualVertex_inr_of_odd hst h ⟨_, rfl⟩]
      exact iff_of_false Bool.false_ne_true (Nat.not_even_iff_odd.2 h)

/-- The edges between two vertices of the pair. -/
theorem adj_pair (x y : L.PrincipalVertex ⊕ L.dual.PrincipalVertex) :
    (pair hst e e').adj (Equiv.sumCongr e e' x) (Equiv.sumCongr e e' y) =
      match x, y with
      | .inl v, .inl v' => L.principalGraph.adj v v'
      | .inr w, .inr w' => L.dual.principalGraph.adj w w'
      | _, _ => 0 := by
  rcases x with v | w <;> rcases y with v' | w'
  · exact congrArg₂ L.principalGraph.adj (e.symm_apply_apply v) (e.symm_apply_apply v')
  · rfl
  · rfl
  · exact congrArg₂ L.dual.principalGraph.adj (e'.symm_apply_apply w) (e'.symm_apply_apply w')

/-- The number `SmallIndexSubfactors.twistedAdj` of edges between a vertex of the principal graph of
the dual lattice and a vertex of the principal graph is the number of vertical edges between the
two in the 4-partite graph `Published2.PrincipalGraphPair.fourGraphs` of the pair.  This holds for
every standard λ-lattice, all names of the vertices and all weights. -/
theorem twistedAdj_eq_card_edge {d : V ⊕ W → ℝ} (hd : ∀ x, 0 < d x) (v : L.dual.PrincipalVertex)
    (w : L.PrincipalVertex) :
    twistedAdj L v w = Fintype.card (((pair hst e e').fourGraphs d hd).Edge (e w) (e' v)) := by
  have h1 : (pair hst e e').dual (.inl (e w)) = Equiv.sumCongr e e' (dualVertex hst (.inl w)) :=
    congrArg (fun x => Equiv.sumCongr e e' (dualVertex hst x))
      ((Equiv.sumCongr e e').symm_apply_apply (.inl w))
  have h2 : (pair hst e e').dual (.inr (e' v)) = Equiv.sumCongr e e' (dualVertex hst (.inr v)) :=
    congrArg (fun x => Equiv.sumCongr e e' (dualVertex hst x))
      ((Equiv.sumCongr e e').symm_apply_apply (.inr v))
  rw [PrincipalGraphPair.card_edge_fourGraphs, h1, h2, adj_pair]
  rcases Nat.even_or_odd w.1 with hw | hw <;> rcases Nat.even_or_odd v.1 with hv | hv
  · rw [dualVertex_inl_of_even hst hw ⟨_, rfl⟩, dualVertex_inr_of_even hst hv ⟨_, rfl⟩]
    rw [Nat.even_iff] at hw hv
    exact twistedAdj_eq_zero L (by omega) (by omega)
  · rw [dualVertex_inl_of_even hst hw ⟨_, rfl⟩, dualVertex_inr_of_odd hst hv ⟨_, rfl⟩]
    exact (twistedAdj_eq_adj hst hv hw ⟨v, rfl⟩ ⟨w, rfl⟩).trans (L.principalGraph.adj_comm _ _)
  · rw [dualVertex_inl_of_odd hst hw ⟨_, rfl⟩, dualVertex_inr_of_even hst hv ⟨_, rfl⟩]
    exact (twistedAdj_eq_dual_adj hst hv hw ⟨v, rfl⟩ ⟨w, rfl⟩).trans
      (L.dual.principalGraph.adj_comm _ _)
  · rw [dualVertex_inl_of_odd hst hw ⟨_, rfl⟩, dualVertex_inr_of_odd hst hv ⟨_, rfl⟩]
    rw [Nat.odd_iff] at hw hv
    exact twistedAdj_eq_zero L (by omega) (by omega)

/-- The vertices of the principal graph of a λ-lattice can be named by a type of the lowest
universe. -/
theorem exists_names (L : LambdaLattice 𝔄) : ∃ V : Type, Nonempty (L.PrincipalVertex ≃ V) := by
  have h : (⋃ k, {v : L.PrincipalVertex | v.1 = k}).Countable :=
    Set.countable_iUnion fun k => (L.finite_setOf_fst_eq k).countable
  have := Set.countable_univ_iff.1 (h.mono fun v _ => Set.mem_iUnion.2 ⟨v.1, rfl⟩)
  exact ⟨Shrink.{0} L.PrincipalVertex, ⟨equivShrink _⟩⟩

end Published2.Links.TwistedEdges

end
