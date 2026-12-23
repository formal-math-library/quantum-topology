import Canon.Lemmas.Links2.Proofs.Subfactor.LevelGraph
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.RowFrame

/-!
# Graded shapes and pointed graphs

The proofs about small index compare λ-lattices along a `SmallIndexSubfactors.GradedShape`: a finite
simple graph with a base, a number for every vertex that changes by one along the edges, and
positive weights.  An official pointed graph that is finite and connected, without multiple edges
and without edges between vertices of the same depth, is such a shape with its depths and with any
dimension function.  The theorems below also say which shapes arise in this way.

## Main results

* `Published2.Links.GradedShape.depth_eq_iff`: when the numbers of a shape are the depths.
* `Published2.Links.GradedShape.isDimensionFunction_iff`: when its weights are a dimension function.
* `Published2.Links.GradedShape.exists_gradedShape`: the shape of a pointed graph.
-/

open SmallIndexSubfactors Published2.PointedGraph Published2.PrincipalGraph

namespace Published2.Links.GradedShape

section Shape

variable (G : GradedShape)

/-- The graph of a graded shape, as an official pointed graph. -/
def pointedGraph : PointedGraph G.V :=
  PointedGraph.ofSimpleGraph
    { Adj := G.adj
      symm := ⟨fun _ _ => G.adj_symm⟩
      loopless := ⟨fun a h => by have := G.depth_adj h; omega⟩ } G.base

theorem pointedGraph_adj (a b : G.V) :
    (pointedGraph G).adj a b = if G.adj a b then 1 else 0 :=
  SimpleGraph.adjMatrix_apply ..

theorem pointedGraph_adj_ne_zero {a b : G.V} : (pointedGraph G).adj a b ≠ 0 ↔ G.adj a b := by
  simp [pointedGraph_adj]

/-- The numbers of a graded shape are the depths of its vertices exactly when every vertex other
than the base has a neighbour whose number is smaller by one. -/
theorem depth_eq_iff : (∀ a, depth (pointedGraph G) a = G.depth a) ↔
    ∀ a, a ≠ G.base → ∃ b, G.adj a b ∧ G.depth a = G.depth b + 1 := by
  refine ⟨fun h a ha => ?_, fun h => IsLevel.depth_eq ⟨G.depth_base, fun a b hab => ?_,
    fun a ha => ?_⟩⟩
  · cases hk : G.depth a with
    | zero =>
      have h0 := h a
      rw [hk] at h0
      exact absurd (SimpleGraph.edist_eq_zero_iff.1 h0).symm ha
    | succ k =>
      obtain ⟨b, hb, hbk⟩ := LevelGraph.exists_depth_eq ((h a).trans (congrArg _ hk))
      refine ⟨b, G.adj_symm ((pointedGraph_adj_ne_zero G).1 hb), ?_⟩
      exact congrArg (· + 1) (by exact_mod_cast hbk.symm.trans (h b))
  · exact (G.depth_adj ((pointedGraph_adj_ne_zero G).1 hab)).symm
  · obtain ⟨b, hb⟩ := h a ha
    exact ⟨b, (pointedGraph_adj_ne_zero G).2 hb.1, hb.2⟩

/-- The weights of a graded shape are a dimension function with the eigenvalue `δ` exactly when the
weight of the base is one and the weights of the neighbours of every vertex add up to `δ` times its
own weight. -/
theorem isDimensionFunction_iff {δ : ℝ} : IsDimensionFunction (pointedGraph G) δ G.weight ↔
    G.weight G.base = 1 ∧ ∀ a, ∑ b with G.adj a b, G.weight b = δ * G.weight a := by
  have h a : ∑ b, ((pointedGraph G).adj a b : ℝ) * G.weight b = ∑ b with G.adj a b, G.weight b := by
    simp [pointedGraph_adj, Finset.sum_filter]
  refine ⟨fun hG => ⟨hG.base, fun a => ?_⟩, fun hG => ⟨hG.1, G.weight_pos, fun a => ?_⟩⟩
  · exact (h a).symm.trans ((hasSum_fintype _).unique (hG.eigen a))
  · exact hG.2 a ▸ h a ▸ hasSum_fintype _

end Shape

/-- Let `P` be a finite connected pointed graph without multiple edges, in which no edge joins two
vertices of the same depth.  With its depths and a dimension function it is a graded shape. -/
theorem exists_gradedShape {V : Type} [Finite V] {P : PointedGraph V} (hP : P.IsConnected)
    (h1 : ∀ v w, P.adj v w ≤ 1) (h : ∀ v w, P.adj v w ≠ 0 → depth P v ≠ depth P w) {δ : ℝ}
    {dim : V → ℝ} (hdim : IsDimensionFunction P δ dim) :
    ∃ (G : GradedShape) (e : G.V ≃ V), e G.base = P.base ∧
      (∀ a b, P.adj (e a) (e b) = (pointedGraph G).adj a b) ∧
        (∀ a, depth P (e a) = G.depth a) ∧ ∀ a, dim (e a) = G.weight a := by
  classical
  have := Fintype.ofFinite V
  have hl v : ∃ k : ℕ, depth P v = k :=
    (ENat.ne_top_iff_exists.1 (depth_ne_top hP v)).imp fun _ => Eq.symm
  choose l hl using hl
  refine ⟨{ V := V
            adj := fun v w => P.adj v w ≠ 0
            depth := l
            weight := dim
            base := P.base
            adj_symm := fun h => (P.adj_comm _ _).trans_ne h
            depth_adj := fun {v w} hvw => ?_
            depth_base := by exact_mod_cast (hl P.base).symm.trans (depth_base P)
            weight_pos := hdim.pos }, Equiv.refl V, rfl, fun v w => ?_, hl, fun _ => rfl⟩
  · have h2 := depth_le_depth_add_one hvw
    have h3 := depth_le_depth_add_one (v := w) (w := v) ((P.adj_comm _ _).trans_ne hvw)
    have h4 := h v w hvw
    rw [hl, hl] at h2 h3 h4
    norm_cast at h2 h3 h4
    omega
  · rw [pointedGraph_adj]
    split_ifs with hvw
    · exact le_antisymm (h1 v w) (Nat.one_le_iff_ne_zero.2 hvw)
    · exact not_not.1 hvw

end Published2.Links.GradedShape
