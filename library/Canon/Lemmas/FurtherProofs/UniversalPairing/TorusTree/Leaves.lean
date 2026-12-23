/-
Trees with additional leaves.
-/
import Mathlib.Algebra.Group.Action.Sum
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Trees with additional leaves

Every element of a set becomes a new vertex of a tree, joined to one old vertex.  The result is a
tree, and a group that acts on the tree and on the set acts on it.

## Main definitions

* `UniversalPairing.addLeaves`: the larger graph.

## Main results

* `UniversalPairing.isTree_addLeaves`: it is a tree if the old graph is one.
-/

open SimpleGraph

namespace UniversalPairing

variable {V B : Type*} {T : SimpleGraph V} {r : B → V}

/-- The graph with a new vertex for every element `b` of `B`, joined to the old vertex `r b`. -/
def addLeaves (T : SimpleGraph V) (r : B → V) : SimpleGraph (V ⊕ B) where
  Adj
    | .inl v, .inl w => T.Adj v w
    | .inl v, .inr b => r b = v
    | .inr b, .inl v => r b = v
    | .inr _, .inr _ => False
  symm := ⟨by rintro (v | b) (w | c) h <;> first | exact T.adj_symm h | exact h⟩
  loopless := ⟨by rintro (v | b) h <;> first | exact T.irrefl h | exact h⟩

@[simp]
theorem addLeaves_inl_inl {v w : V} : (addLeaves T r).Adj (.inl v) (.inl w) ↔ T.Adj v w := .rfl

@[simp]
theorem addLeaves_inl_inr {v : V} {b : B} : (addLeaves T r).Adj (.inl v) (.inr b) ↔ r b = v := .rfl

@[simp]
theorem addLeaves_inr_inl {v : V} {b : B} : (addLeaves T r).Adj (.inr b) (.inl v) ↔ r b = v := .rfl

@[simp]
theorem not_addLeaves_inr_inr {b c : B} : ¬ (addLeaves T r).Adj (.inr b) (.inr c) := id

/-- Points joined in a graph are joined in its image, when edges are collapsed or kept. -/
theorem reachable_of_collapse {W V : Type*} {H : SimpleGraph W} {K : SimpleGraph V} (c : W → V)
    (h : ∀ x y, H.Adj x y → c x = c y ∨ K.Adj (c x) (c y)) {x y : W} (hxy : H.Reachable x y) :
    K.Reachable (c x) (c y) := by
  obtain ⟨p⟩ := hxy
  induction p with
  | nil => exact .refl _
  | cons ha _ ih =>
    rcases h _ _ ha with h | h
    · exact h ▸ ih
    · exact h.reachable.trans ih

/-- **A tree with additional leaves is a tree.** -/
theorem isTree_addLeaves (hT : T.IsTree) : (addLeaves T r).IsTree := by
  have hold : ∀ v w, (addLeaves T r).Reachable (.inl v) (.inl w) := fun v w =>
    (hT.connected.preconnected v w).map (⟨Sum.inl, fun h => h⟩ : T →g addLeaves T r)
  have hnew : ∀ x : V ⊕ B, (addLeaves T r).Reachable x (.inl (x.elim id r)) := by
    rintro (v | b)
    · exact .refl _
    · exact Adj.reachable (addLeaves_inr_inl.2 rfl)
  obtain ⟨v₀⟩ := hT.connected.nonempty
  have : Nonempty (V ⊕ B) := ⟨.inl v₀⟩
  have hleaf : ∀ b, ¬ ((addLeaves T r).deleteEdges {s(.inr b, .inl (r b))}).Reachable (.inr b)
      (.inl (r b)) := fun b ⟨p⟩ => by
    obtain ⟨w, hw, -⟩ := Walk.exists_eq_cons_of_ne (by simp) p
    rw [deleteEdges_adj] at hw
    obtain ⟨h1, h2⟩ := hw
    rcases w with v | c
    · rw [addLeaves_inr_inl] at h1
      exact h2 (by rw [h1]; rfl)
    · exact h1
  refine ⟨⟨fun x y => ((hnew x).trans (hold _ _)).trans (hnew y).symm⟩, ?_⟩
  rw [isAcyclic_iff_forall_adj_isBridge]
  rintro (v | b) (w | c) h
  · rw [isBridge_iff]
    refine fun hr => isBridge_iff.1 (isAcyclic_iff_forall_adj_isBridge.1 hT.isAcyclic h) ?_
    refine reachable_of_collapse (Sum.elim id r) (fun x y hxy => ?_) hr
    rw [deleteEdges_adj] at hxy
    obtain ⟨h1, h2⟩ := hxy
    rcases x with x | x <;> rcases y with y | y
    · refine .inr (deleteEdges_adj.2 ⟨h1, fun h3 => h2 ?_⟩)
      simpa using h3
    · exact .inl ((addLeaves_inl_inr (T := T)).1 h1).symm
    · exact .inl ((addLeaves_inr_inl (T := T)).1 h1)
    · exact h1.elim
  · obtain rfl : r c = v := h
    rw [Sym2.eq_swap, isBridge_iff]
    exact hleaf c
  · obtain rfl : r b = w := h
    exact isBridge_iff.2 (hleaf b)
  · exact h.elim

variable {G : Type*} [Group G] [MulAction G V] [MulAction G B]

/-- The group acts on the larger graph. -/
theorem smul_addLeaves (hadj : ∀ (g : G) {v w : V}, T.Adj v w → T.Adj (g • v) (g • w))
    (hr : ∀ (g : G) b, r (g • b) = g • r b) (g : G) {x y : V ⊕ B} (h : (addLeaves T r).Adj x y) :
    (addLeaves T r).Adj (g • x) (g • y) := by
  rcases x with v | b <;> rcases y with w | c
  · exact hadj g h
  · exact (hr g c).trans (congrArg (g • ·) h)
  · exact (hr g b).trans (congrArg (g • ·) h)
  · exact h

/-- The action on the larger graph inverts no edge. -/
theorem smul_ne_addLeaves (hinv : ∀ (g : G) ⦃v w : V⦄, T.Adj v w → g • v = w → g • w ≠ v) (g : G)
    ⦃x y : V ⊕ B⦄ (h : (addLeaves T r).Adj x y) (hx : g • x = y) : g • y ≠ x := by
  rcases x with v | b <;> rcases y with w | c
  · exact fun hy => hinv g h (Sum.inl_injective hx) (Sum.inl_injective hy)
  · exact (Sum.inl_ne_inr hx).elim
  · exact (Sum.inr_ne_inl hx).elim
  · exact h.elim

/-- The larger graph has finitely many orbits of edges. -/
theorem exists_finite_addLeaves
    (hfin : ∃ s : Finset (V × V), ∀ v w, T.Adj v w → ∃ g : G, (g • v, g • w) ∈ s)
    (hB : ∃ s : Finset B, ∀ b, ∃ g : G, g • b ∈ s) (hr : ∀ (g : G) b, r (g • b) = g • r b) :
    ∃ s : Finset ((V ⊕ B) × (V ⊕ B)), ∀ x y, (addLeaves T r).Adj x y →
      ∃ g : G, (g • x, g • y) ∈ s := by
  classical
  obtain ⟨s, hs⟩ := hfin
  obtain ⟨t, ht⟩ := hB
  refine ⟨s.image (Prod.map .inl .inl) ∪ (t.image (fun b => (.inl (r b), .inr b)) ∪
    t.image (fun b => (.inr b, .inl (r b)))), ?_⟩
  rintro (v | b) (w | c) h
  · obtain ⟨g, hg⟩ := hs v w h
    exact ⟨g, Finset.mem_union_left _ (Finset.mem_image.2 ⟨_, hg, rfl⟩)⟩
  · obtain rfl : r c = v := h
    obtain ⟨g, hg⟩ := ht c
    exact ⟨g, Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.2
      ⟨_, hg, by rw [hr]; rfl⟩))⟩
  · obtain rfl : r b = w := h
    obtain ⟨g, hg⟩ := ht b
    exact ⟨g, Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.2
      ⟨_, hg, by rw [hr]; rfl⟩))⟩
  · exact h.elim

end UniversalPairing
