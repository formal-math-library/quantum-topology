import Canon.Published2.PrincipalGraphPair.Basic

/-!
# Finite pairs of principal graphs

For finite graphs the associativity constraint is an equation of finite sums. Weights that are
eigenvectors of both graphs, with the same eigenvalue, and that duality keeps satisfy the
Perron–Frobenius condition on all four sides of the 4-partite graph.

## Main results

* `Published2.PrincipalGraphPair.isAssociative_iff`
* `Published2.PrincipalGraphPair.isPerronFrobenius_fourGraphs`
-/

namespace Published2.PrincipalGraphPair

open Published2.PointedGraph

variable {V W : Type} (P : PrincipalGraphPair V W)

/-- Edges have no direction. -/
theorem adj_comm (x y : V ⊕ W) : P.adj x y = P.adj y x := by
  cases x <;> cases y <;> simp [adj, P.principal.adj_comm, P.dualPrincipal.adj_comm]

/-- No edge joins two even vertices or two odd ones. -/
private theorem adj_eq_zero {U : Type} {G : PointedGraph U} (hG : G.IsConnected)
    (h : ∀ v v', G.adj v v' ≠ 0 → depth G v ≠ depth G v') {v v' : U}
    (hv : v ∈ evenVertices G ↔ v' ∈ evenVertices G) : G.adj v v' = 0 := by
  by_contra h0
  have h1 := mem_evenVertices_iff_mem_oddVertices hG h0 (h v v' h0)
  have h2 := mem_oddVertices_iff_notMem (depth_ne_top hG v')
  tauto

/-- No edge joins the duals of two vertices of the principal graph. -/
theorem adj_dual_inl_inl (v v' : V) : P.adj (P.dual (.inl v)) (P.dual (.inl v')) = 0 := by
  have h1 := P.isLeft_dual_inl v
  have h2 := P.isLeft_dual_inl v'
  have h3 := P.depth_dual (.inl v)
  have h4 := P.depth_dual (.inl v')
  revert h1 h2 h3 h4
  cases P.dual (.inl v) <;> cases P.dual (.inl v') <;> intro h1 h2 h3 h4
  · refine adj_eq_zero P.isConnected_principal P.depth_ne_principal ?_
    simp only [evenVertices, Sum.elim_inl, Set.mem_ofPred_eq] at h1 h2 h3 h4 ⊢
    rw [h3, h4]
    exact h1.symm.trans h2
  · rfl
  · rfl
  · refine adj_eq_zero P.isConnected_dualPrincipal P.depth_ne_dualPrincipal ?_
    simp only [evenVertices, Sum.elim_inl, Sum.elim_inr, Set.mem_ofPred_eq] at h1 h2 h3 h4 ⊢
    rw [h3, h4]
    exact h1.symm.trans h2

/-- No edge joins the duals of two vertices of the dual principal graph. -/
theorem adj_dual_inr_inr (w w' : W) : P.adj (P.dual (.inr w)) (P.dual (.inr w')) = 0 := by
  have := P.swap.adj_dual_inl_inl w w'
  revert this
  simp only [swap, Sum.swap_inl]
  cases P.dual (.inr w) <;> cases P.dual (.inr w') <;> exact id

/-- For finite graphs the associativity constraint is an equation of finite sums. -/
theorem isAssociative_iff [Fintype V] [Fintype W] :
    P.IsAssociative ↔ ∀ x y, ∑ z, P.adj x z * P.adj (P.dual z) (P.dual y) =
      ∑ z, P.adj (P.dual x) (P.dual z) * P.adj z y := by
  refine forall₂_congr fun x y => ?_
  rw [← Fintype.card_eq]
  simp [Fintype.card_sigma]

/-- The number of vertical edges of the 4-partite graph. -/
theorem card_edge_fourGraphs {d : V ⊕ W → ℝ} (hd : ∀ x, 0 < d x) (v : V) (w : W) :
    Fintype.card ((P.fourGraphs d hd).Edge v w) = P.adj (P.dual (.inl v)) (P.dual (.inr w)) :=
  Fintype.card_fin _

/-- The weights satisfy the Perron–Frobenius condition on all four sides when they are eigenvectors
of both graphs with the same eigenvalue and equal at dual vertices. -/
theorem isPerronFrobenius_fourGraphs [Fintype V] [Fintype W] {d : V ⊕ W → ℝ} (hd : ∀ x, 0 < d x)
    {β : ℝ} (hβ : 0 < β) (hdual : ∀ x, d (P.dual x) = d x)
    (hV : ∀ v, ∑ v', P.principal.adj v v' * d (.inl v') = β * d (.inl v))
    (hW : ∀ w, ∑ w', P.dualPrincipal.adj w w' * d (.inr w') = β * d (.inr w)) :
    (P.fourGraphs d hd).IsPerronFrobenius β β := by
  have key : ∀ x, ∑ y, P.adj (P.dual x) (P.dual y) * d y = β * d x := by
    intro x
    have h1 : ∑ y, P.adj (P.dual x) (P.dual y) * d y = ∑ y, P.adj (P.dual x) y * d y := by
      refine Fintype.sum_equiv ⟨P.dual, P.dual, P.dual_dual, P.dual_dual⟩ _ _ fun y => ?_
      simp [hdual]
    rw [h1, ← hdual x, Fintype.sum_sum_type]
    cases P.dual x <;> simp [adj, hV, hW]
  refine ⟨⟨hβ, fun v => hd _, hV⟩, ⟨hβ, fun w => hd _, hW⟩, fun v => ?_, fun w => ?_⟩
  · have := key (.inl v)
    simp only [Fintype.sum_sum_type, adj_dual_inl_inl, Nat.cast_zero, zero_mul,
      Finset.sum_const_zero, zero_add] at this
    simp only [card_edge_fourGraphs]
    exact this
  · have := key (.inr w)
    simp only [Fintype.sum_sum_type, adj_dual_inr_inr, Nat.cast_zero, zero_mul,
      Finset.sum_const_zero, add_zero] at this
    simp only [card_edge_fourGraphs, P.adj_comm (P.dual (.inl _))]
    exact this

end Published2.PrincipalGraphPair
