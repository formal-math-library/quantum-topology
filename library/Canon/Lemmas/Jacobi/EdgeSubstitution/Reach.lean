/-
Through the loose edges of a cut graph.
-/
import Canon.Lemmas.Jacobi.EdgeSubstitution.Graph
import Canon.Lemmas.Jacobi.GlueReach

/-!
# Through the loose edges of a cut graph

If one may pass from one end of each loose edge to the other, the edges of a cut graph lead through
them from each half-edge to its old partner.
-/

noncomputable section

namespace Jacobi

namespace Diagram

variable {V L : Type*} {n : ℕ}

/-- The exchange of the two ends of each loose edge. -/
def turnEdges (L : Type*) (n : ℕ) : L ⊕ Fin n × Fin 2 → L ⊕ Fin n × Fin 2 :=
  Sum.map id fun p => (p.1, p.2.rev)

theorem legMap_turnEdges_new (i : Fin n) (b : Fin 2) :
    legMap (V := V) (turnEdges L n) (Sum.inr (Sum.inr (i, b))) = Sum.inr (Sum.inr (i, b.rev)) := rfl

variable [DecidableEq V] [DecidableEq L] (Γ : Diagram V L) (c : Fin n → HalfEdge V L)

/-- The cut at a loose edge makes no two half-edges separate. -/
theorem Reach.conj_swap_new {G : Diagram V (L ⊕ Fin n × Fin 2)} {i : Fin n}
    (hi : G.pair (Sum.inr (Sum.inr (i, 0))) = Sum.inr (Sum.inr (i, 1)))
    {h x y : HalfEdge V (L ⊕ Fin n × Fin 2)} (h1 : h ≠ Sum.inr (Sum.inr (i, 1)))
    (hxy : G.Reach (turnEdges L n) x y) :
    (G.conj (Equiv.swap h (Sum.inr (Sum.inr (i, 0))))).Reach (turnEdges L n) x y := by
  set a : HalfEdge V (L ⊕ Fin n × Fin 2) := Sum.inr (Sum.inr (i, 0)) with ha
  set b : HalfEdge V (L ⊕ Fin n × Fin 2) := Sum.inr (Sum.inr (i, 1)) with hb
  set G' := G.conj (Equiv.swap h a) with hG'
  have hab : b ≠ a := fun e => G.pair_ne a (hi.trans e)
  have key : ∀ z, G'.pair (Equiv.swap h a z) = Equiv.swap h a (G.pair z) :=
    fun z => map_pair_apply _ _ _
  have jab : G'.Reach (turnEdges L n) a b := G'.reach_legMap (turnEdges L n) a
  have jba : G'.Reach (turnEdges L n) b a := G'.reach_legMap (turnEdges L n) b
  have ehb : G'.pair h = b := by
    have e := key a
    rwa [Equiv.swap_apply_right, hi, Equiv.swap_apply_of_ne_of_ne h1.symm hab] at e
  have hp : G.pair h ≠ h := G.pair_ne h
  have hpa : G.pair h ≠ a := fun e => h1 (by rw [← hi, ← e, G.pair_pair])
  have eap : G'.pair a = G.pair h := by
    have e := key h
    rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hp hpa] at e
  have jhp : G'.Reach (turnEdges L n) h (G.pair h) := by
    have e1 := G'.reach_pair (turnEdges L n) h
    have e2 := G'.reach_pair (turnEdges L n) a
    rw [ehb] at e1
    rw [eap] at e2
    exact e1.trans (jba.trans e2)
  have jph : G'.Reach (turnEdges L n) (G.pair h) h := by
    have e1 := G'.reach_pair (turnEdges L n) (G'.pair a)
    have e2 := G'.reach_pair (turnEdges L n) (G'.pair h)
    rw [G'.pair_pair, eap] at e1
    rw [G'.pair_pair, ehb] at e2
    exact e1.trans (jab.trans e2)
  induction hxy with
  | refl => exact Reach.refl _ _ _
  | @tail z w _ hzw ih =>
    refine ih.trans ?_
    rcases hzw with rfl | rfl
    · by_cases hz : z = h
      · rw [hz]; exact jhp
      · by_cases hz' : z = a
        · rw [hz', hi]; exact jab
        · by_cases hw : G.pair z = h
          · have : z = G.pair h := by rw [← hw, G.pair_pair]
            rw [hw, this]
            exact jph
          · by_cases hw' : G.pair z = a
            · have : z = b := by rw [← hi, ← hw', G.pair_pair]
              rw [hw', this]
              exact jba
            · have e := key z
              rw [Equiv.swap_apply_of_ne_of_ne hz hz', Equiv.swap_apply_of_ne_of_ne hw hw'] at e
              rw [← e]
              exact G'.reach_pair _ _
    · exact G'.reach_legMap _ _

/-- Through the loose edges each half-edge leads to its old partner. -/
theorem reach_cut_old {l : List (Fin n)} (hl : l.Nodup) (x : HalfEdge V L) :
    (Γ.cut c l).Reach (turnEdges L n) (Sum.map id Sum.inl x) (Sum.map id Sum.inl (Γ.pair x)) := by
  induction l with
  | nil =>
    rw [cut_nil, ← addStruts_pair_old]
    exact reach_pair _ _ _
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rw [cut_cons]
    exact Reach.conj_swap_new (Γ.cut_pair_new c hl.1 0) (map_inl_ne_inr _ _) (ih hl.2)

/-- Each end of a loose edge that has been used leads to an old half-edge. -/
theorem reach_cut_new {l : List (Fin n)} (hl : l.Nodup) {i : Fin n} (hi : i ∈ l) (b : Fin 2) :
    ∃ x : HalfEdge V L,
      (Γ.cut c l).Reach (turnEdges L n) (Sum.inr (Sum.inr (i, b))) (Sum.map id Sum.inl x) := by
  induction l with
  | nil => exact absurd hi List.not_mem_nil
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    have hj := Γ.cut_pair_new c hl.1 0
    rw [cut_cons]
    rcases List.mem_cons.mp hi with rfl | hi
    · refine ⟨c i, ?_⟩
      set G' := (Γ.cut c l).conj (cutSwap c i) with hG'
      have e : G'.pair (Sum.map id Sum.inl (c i)) = Sum.inr (Sum.inr (i, 1)) := by
        have e := map_pair_apply (cutSwap c i) (Γ.cut c l) (Sum.inr (Sum.inr (i, 0)))
        rw [hj, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (map_inl_ne_inr _ _).symm (by simp)] at e
        exact e
      have h1 : G'.Reach (turnEdges L n) (Sum.inr (Sum.inr (i, 1))) (Sum.map id Sum.inl (c i)) := by
        rw [← e]
        have := G'.reach_pair (turnEdges L n) (G'.pair (Sum.map id Sum.inl (c i)))
        rwa [G'.pair_pair] at this
      fin_cases b
      · exact (G'.reach_legMap (turnEdges L n) (Sum.inr (Sum.inr (i, 0)))).trans h1
      · exact h1
    · obtain ⟨x, hx⟩ := ih hl.2 hi
      exact ⟨x, Reach.conj_swap_new hj (map_inl_ne_inr _ _) hx⟩

end Diagram

end Jacobi

end
