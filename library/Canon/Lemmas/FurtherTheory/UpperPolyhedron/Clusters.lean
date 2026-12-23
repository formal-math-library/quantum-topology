/-
The clusters of upper faces of a primed state system.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Clusters of the upper ball

The white faces of a state system whose lower balls are prime are the faces of the blocks of the
state graph, drawn in the plane.  An edge `a` of a white face is a corner at the circle `lo a`
followed by the band to the circle `next a`.  Below the plane it lies on the state disc of `lo a`.
Above the plane the corners of one coarse face at one circle make a node, and the band joins the
node of the edge to a node on the far side of the circle `next a`, its parent.  The upper faces are
the components of this graph of nodes.

The blocks and the circles form a forest, and so do, at each circle, the nodes and the blocks
beside them.  This is enough to say how an upper face meets a block.

## Main definitions

* `SkeinStructure.Guts.Clusters`: the data and their axioms.
* `SkeinStructure.Guts.Clusters.upper`: the graph of nodes, some blocks left out.
* `SkeinStructure.Guts.Clusters.UpRel`: two edges lie on one upper face.

## Main results

* `SkeinStructure.Guts.Clusters.next_eq_of_upRel`: edges of one block on one upper face end at
  one circle.
* `SkeinStructure.Guts.Clusters.exists_bridge`: the graph of nodes has no cycle.
-/

open SimpleGraph

namespace SkeinStructure.Guts

/-- The combinatorics of the white faces `φ` of the blocks `β` of a state graph with circles `γ`,
their edges `α` and the nodes `N` of the upper ball. -/
structure Clusters (α φ β γ N : Type*) where
  /-- The white face of an edge. -/
  disc : α → φ
  /-- The block of a white face. -/
  ball : φ → β
  /-- The following edge on the same white face. -/
  succ : Equiv.Perm α
  /-- The circle of the corner of an edge. -/
  lo : α → γ
  /-- The node of the corner of an edge. -/
  node : α → N
  /-- The node at the far end of the band of an edge. -/
  parent : α → N
  /-- The circle of a node. -/
  circ : N → γ
  /-- The side of a node at its circle. -/
  nodeSide : N → Bool
  /-- The side of a block at a circle. -/
  side : γ → β → Bool
  disc_succ (a : α) : disc (succ a) = disc a
  sameCycle_of_disc_eq {a b : α} : disc a = disc b → succ.SameCycle a b
  lo_inj {a b : α} : disc a = disc b → lo a = lo b → a = b
  lo_succ_ne (a : α) : lo (succ a) ≠ lo a
  circ_node (a : α) : circ (node a) = lo a
  nodeSide_node (a : α) : nodeSide (node a) = side (lo a) (ball (disc a))
  circ_parent (a : α) : circ (parent a) = lo (succ a)
  nodeSide_parent (a : α) : nodeSide (parent a) = !side (lo (succ a)) (ball (disc a))
  node_inj {a b : α} : node a = node b → ball (disc a) = ball (disc b) → a = b
  isAcyclic_tree : (SimpleGraph.fromRel fun u v : γ ⊕ β =>
    ∃ a, u = Sum.inl (lo a) ∧ v = Sum.inr (ball (disc a))).IsAcyclic
  isAcyclic_nodes (c : γ) : (SimpleGraph.fromRel fun u v : N ⊕ β =>
    ∃ a, lo a = c ∧ u = Sum.inl (node a) ∧ v = Sum.inr (ball (disc a))).IsAcyclic

namespace Clusters

variable {α φ β γ N : Type*} (C : Clusters α φ β γ N)

/-- The circle at the far end of the band of an edge. -/
def next (a : α) : γ :=
  C.lo (C.succ a)

/-- The block of an edge. -/
def block (a : α) : β :=
  C.ball (C.disc a)

/-- The forest of circles and blocks. -/
def tree : SimpleGraph (γ ⊕ β) :=
  SimpleGraph.fromRel fun u v => ∃ a, u = Sum.inl (C.lo a) ∧ v = Sum.inr (C.block a)

/-- The nodes at a circle and the blocks beside them, some blocks left out. -/
def beside (S : Set β) (c : γ) : SimpleGraph (N ⊕ β) :=
  SimpleGraph.fromRel fun u v =>
    ∃ a, C.block a ∉ S ∧ C.lo a = c ∧ u = Sum.inl (C.node a) ∧ v = Sum.inr (C.block a)

/-- The graph of nodes of the upper ball, the edges of some blocks left out. -/
def upper (S : Set β) : SimpleGraph N :=
  SimpleGraph.fromRel fun u v => ∃ a, C.block a ∉ S ∧ u = C.node a ∧ v = C.parent a

/-- Two edges lie on one upper face. -/
def UpRel (a b : α) : Prop :=
  (C.upper ∅).Reachable (C.node a) (C.node b)

/-- The node `x` is an end of the edge `a`. -/
def IsEnd (a : α) (x : N) : Prop :=
  x = C.node a ∨ x = C.parent a

/-- The node of an edge is at the circle of its corner. -/
theorem circ_node' (a : α) : C.circ (C.node a) = C.lo a :=
  C.circ_node a

/-- The parent of an edge is at the circle at the far end of its band. -/
theorem circ_parent' (a : α) : C.circ (C.parent a) = C.next a :=
  C.circ_parent a

/-- The band of an edge leads to another circle. -/
theorem next_ne_lo (a : α) : C.next a ≠ C.lo a :=
  C.lo_succ_ne a

/-- The following edge is in the same block. -/
theorem block_succ (a : α) : C.block (C.succ a) = C.block a :=
  congrArg C.ball (C.disc_succ a)

/-- The two nodes of an edge are different. -/
theorem node_ne_parent (a : α) : C.node a ≠ C.parent a := fun h =>
  C.next_ne_lo a (by rw [← C.circ_parent', ← h, C.circ_node'])

/-- The block of an edge is beside the circle of its corner. -/
theorem tree_adj_lo (a : α) :
    C.tree.Adj (Sum.inl (C.lo a)) (Sum.inr (C.block a)) := by
  rw [tree, fromRel_adj]
  exact ⟨Sum.inl_ne_inr, Or.inl ⟨a, rfl, rfl⟩⟩

/-- The block of an edge is beside the circle at the far end of its band. -/
theorem tree_adj_next (a : α) :
    C.tree.Adj (Sum.inl (C.next a)) (Sum.inr (C.block a)) := by
  simpa [C.block_succ, next] using C.tree_adj_lo (C.succ a)

variable {C}

/-- The block of an edge is beside the circles of both its ends. -/
theorem IsEnd.tree_adj {a : α} {x : N} (h : C.IsEnd a x) :
    C.tree.Adj (Sum.inl (C.circ x)) (Sum.inr (C.block a)) := by
  rcases h with rfl | rfl
  · rw [C.circ_node']; exact C.tree_adj_lo a
  · rw [C.circ_parent']; exact C.tree_adj_next a

/-- Adjacent nodes are the two ends of an edge of a block that is kept. -/
theorem exists_edge_of_adj {S : Set β} {x y : N} (h : (C.upper S).Adj x y) :
    ∃ a, C.block a ∉ S ∧ C.IsEnd a x ∧ C.IsEnd a y ∧
      (x = C.node a ∧ y = C.parent a ∨ x = C.parent a ∧ y = C.node a) := by
  rw [upper, fromRel_adj] at h
  obtain ⟨-, ⟨a, ha, rfl, rfl⟩ | ⟨a, ha, rfl, rfl⟩⟩ := h
  · exact ⟨a, ha, Or.inl rfl, Or.inr rfl, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨a, ha, Or.inr rfl, Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩

/-- An edge of a block that is kept joins its two nodes. -/
theorem adj_node_parent {S : Set β} {a : α} (ha : C.block a ∉ S) :
    (C.upper S).Adj (C.node a) (C.parent a) := by
  rw [upper, fromRel_adj]
  exact ⟨C.node_ne_parent a, Or.inl ⟨a, ha, rfl, rfl⟩⟩

/-- Adjacent nodes are at different circles. -/
theorem circ_ne_of_adj {S : Set β} {x y : N} (h : (C.upper S).Adj x y) :
    C.circ x ≠ C.circ y := by
  obtain ⟨a, -, -, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := exists_edge_of_adj h <;>
    rw [C.circ_node', C.circ_parent']
  · exact (C.next_ne_lo a).symm
  · exact C.next_ne_lo a

/-- Leaving out more blocks leaves fewer edges between nodes. -/
theorem upper_mono {S T : Set β} (h : S ⊆ T) : C.upper T ≤ C.upper S := by
  intro x y hxy
  rw [upper, fromRel_adj] at hxy ⊢
  exact ⟨hxy.1, hxy.2.imp (fun ⟨a, ha, e⟩ => ⟨a, fun hs => ha (h hs), e⟩)
    (fun ⟨a, ha, e⟩ => ⟨a, fun hs => ha (h hs), e⟩)⟩

/-- A walk of nodes moves through the forest of circles and blocks without meeting the circles
and blocks it avoids. -/
theorem exists_treeWalk {S : Set β} : ∀ {x y : N} (p : (C.upper S).Walk x y),
    ∃ q : C.tree.Walk (Sum.inl (C.circ x)) (Sum.inl (C.circ y)),
      ∀ v ∈ q.support, (∃ z ∈ p.support, v = Sum.inl (C.circ z)) ∨
        ∃ V ∉ S, v = Sum.inr V
  | x, _, .nil => ⟨.nil, by simp⟩
  | x, _, .cons (v := z) h p => by
    obtain ⟨q, hq⟩ := exists_treeWalk p
    obtain ⟨a, ha, hx, hz, -⟩ := exists_edge_of_adj h
    refine ⟨.cons hx.tree_adj (.cons hz.tree_adj.symm q), fun v hv => ?_⟩
    simp only [Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | rfl | hv
    · exact Or.inl ⟨x, by simp, rfl⟩
    · exact Or.inr ⟨_, ha, rfl⟩
    · exact (hq v hv).imp (fun ⟨w, hw, e⟩ => ⟨w, by simp [hw], e⟩) id

/-- In a forest two neighbours of a vertex joined by a walk that avoids it are equal. -/
theorem eq_of_walk_avoiding {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) {v a b : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (p : G.Walk a b) (hp : v ∉ p.support) : a = b := by
  classical
  by_contra hab
  have h1 : ((Walk.cons hb Walk.nil : G.Walk v b)).IsPath := by simp [hb.ne]
  have h2 : (Walk.cons ha p.bypass).IsPath :=
    p.bypass_isPath.cons fun h => hp (p.support_bypass_subset_support h)
  have h3 := congrArg (fun q : G.Path v b => q.1.support)
    ((hG.subsingleton_path v b).elim ⟨_, h1⟩ ⟨_, h2⟩)
  simp only [Walk.support_cons, Walk.support_nil] at h3
  have h4 : [b] = p.bypass.support := List.cons_inj_right v |>.1 h3
  have h5 := p.bypass.start_mem_support
  rw [← h4] at h5
  exact hab (by simpa using h5)

/-- Nodes at one block whose circles are joined avoiding the block are at one circle. -/
theorem circ_eq_of_walk {S : Set β} {a b : α} {x y : N} (ha : C.IsEnd a x) (hb : C.IsEnd b y)
    (hab : C.block a = C.block b) (hS : C.block a ∈ S) (p : (C.upper S).Walk x y) :
    C.circ x = C.circ y := by
  obtain ⟨q, hq⟩ := exists_treeWalk p
  refine Sum.inl_injective (eq_of_walk_avoiding C.isAcyclic_tree (ha.tree_adj).symm
    (hab ▸ hb.tree_adj).symm q fun h => ?_)
  rcases hq _ h with ⟨z, -, e⟩ | ⟨V, hV, e⟩
  · exact Sum.inr_ne_inl e
  · exact hV (Sum.inr_injective e ▸ hS)

/-- A walk that leaves a circle and returns to it first at its end leaves and enters by edges of
one block. -/
theorem block_eq_of_walk {S : Set β} {a b : α} {x y : N} {c : γ} (ha : C.IsEnd a x)
    (hb : C.IsEnd b y) (hca : C.tree.Adj (Sum.inl c) (Sum.inr (C.block a)))
    (hcb : C.tree.Adj (Sum.inl c) (Sum.inr (C.block b))) (p : (C.upper S).Walk x y)
    (hp : ∀ z ∈ p.support, C.circ z ≠ c) : C.block a = C.block b := by
  obtain ⟨q, hq⟩ := exists_treeWalk p
  refine Sum.inr_injective (eq_of_walk_avoiding C.isAcyclic_tree hca hcb
    (.cons ha.tree_adj.symm (q.concat hb.tree_adj)) fun h => ?_)
  replace h : Sum.inl c ∈ Sum.inr (C.block a) :: (q.concat hb.tree_adj).support := h
  rw [Walk.support_concat] at h
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, reduceCtorEq,
    false_or, or_false] at h
  rcases hq _ h with ⟨z, hz, e⟩ | ⟨V, -, e⟩
  · exact hp z hz (Sum.inl_injective e).symm
  · exact Sum.inl_ne_inr e

/-- The graph of nodes and blocks at a circle is a forest. -/
theorem isAcyclic_beside (S : Set β) (c : γ) : (C.beside S c).IsAcyclic :=
  (C.isAcyclic_nodes c).anti fun u v h => by
    rw [beside, fromRel_adj] at h
    rw [fromRel_adj]
    exact ⟨h.1, h.2.imp (fun ⟨a, _, e⟩ => ⟨a, e⟩) (fun ⟨a, _, e⟩ => ⟨a, e⟩)⟩

/-- A block that is kept is beside the node of each of its edges. -/
theorem beside_adj {S : Set β} {a : α} (ha : C.block a ∉ S) :
    (C.beside S (C.lo a)).Adj (Sum.inl (C.node a)) (Sum.inr (C.block a)) := by
  rw [beside, fromRel_adj]
  exact ⟨Sum.inl_ne_inr, Or.inl ⟨a, ha, rfl, rfl, rfl⟩⟩

/-- Leaving out more blocks leaves fewer edges at a circle. -/
theorem beside_mono {S T : Set β} (h : S ⊆ T) (c : γ) : C.beside T c ≤ C.beside S c := by
  intro x y hxy
  rw [beside, fromRel_adj] at hxy ⊢
  exact ⟨hxy.1, hxy.2.imp (fun ⟨a, ha, e⟩ => ⟨a, fun hs => ha (h hs), e⟩)
    (fun ⟨a, ha, e⟩ => ⟨a, fun hs => ha (h hs), e⟩)⟩

/-- Edges of one block whose nodes are joined beside the circle without passing the block are
equal. -/
theorem eq_of_reachable_beside {S : Set β} {a b : α} (hab : C.block a = C.block b)
    (hS : C.block a ∈ S) (hlo : C.lo a = C.lo b)
    (h : (C.beside S (C.lo a)).Reachable (Sum.inl (C.node a)) (Sum.inl (C.node b))) : a = b := by
  classical
  obtain ⟨p⟩ := h
  have hnotmem : Sum.inr (C.block a) ∉ p.support := by
    intro h
    have hne : (Sum.inr (C.block a) : N ⊕ β) ≠ Sum.inl (C.node a) := Sum.inr_ne_inl
    obtain ⟨y, hy, -, -⟩ := Walk.exists_eq_cons_of_ne hne (p.takeUntil _ h).reverse
    rw [beside, fromRel_adj] at hy
    rcases hy.2 with ⟨e, -, -, h1, -⟩ | ⟨e, he, -, -, h2⟩
    · exact Sum.inr_ne_inl h1
    · exact he (Sum.inr_injective h2 ▸ hS)
  have hb := beside_adj (C := C) (a := b) (Set.notMem_empty _)
  rw [← hlo, ← hab] at hb
  have := eq_of_walk_avoiding (isAcyclic_beside (C := C) ∅ (C.lo a))
    (beside_adj (C := C) (Set.notMem_empty _)).symm hb.symm
    (p.mapLe (beside_mono (Set.empty_subset _) _)) (by simpa using hnotmem)
  exact C.node_inj (Sum.inl_injective this) hab

/-- A walk of nodes avoids a block, or passes one of its edges. -/
theorem avoids_or_passes {S : Set β} (K : β) : ∀ {x y : N} (p : (C.upper S).Walk x y),
    (∃ q : (C.upper (insert K S)).Walk x y, q.length ≤ p.length ∧ q.support ⊆ p.support) ∨
      ∃ (f : α) (u w : N) (p₁ : (C.upper S).Walk x u) (p₂ : (C.upper S).Walk w y),
        C.block f = K ∧ C.IsEnd f u ∧ C.IsEnd f w ∧ C.node f ∈ p.support ∧
          C.parent f ∈ p.support ∧ p₁.length < p.length ∧ p₂.length < p.length
  | x, _, .nil => Or.inl ⟨.nil, le_rfl, fun _ h => h⟩
  | x, y, .cons (v := z) h p => by
    obtain ⟨a, ha, hx, hz, hends⟩ := exists_edge_of_adj h
    by_cases hK : C.block a = K
    · refine Or.inr ⟨a, x, z, .nil, p, hK, hx, hz, ?_, ?_, by simp, by simp⟩ <;>
        rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · have hadj : (C.upper (insert K S)).Adj x z := by
        rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact adj_node_parent (by simp [hK, ha])
        · exact (adj_node_parent (by simp [hK, ha])).symm
      rcases avoids_or_passes K p with ⟨q, hq, hs⟩ | ⟨f, u, w, p₁, p₂, hf, hu, hw, h1, h2, l1, l2⟩
      · exact Or.inl ⟨.cons hadj q, by simp [hq], fun v hv => by
          simp only [Walk.support_cons, List.mem_cons] at hv ⊢
          exact hv.imp id (@hs v)⟩
      · exact Or.inr ⟨f, u, w, .cons h p₁, p₂, hf, hu, hw, by simp [h1], by simp [h2], by simp [l1],
          by simp only [Walk.length_cons]; omega⟩

/-- A walk that reaches a circle has a first edge into it. -/
theorem exists_first_hit {S : Set β} {c : γ} : ∀ {x y : N} (p : (C.upper S).Walk x y),
    C.circ x ≠ c → C.circ y = c →
      ∃ (u w : N) (p₁ : (C.upper S).Walk x u) (_ : (C.upper S).Adj u w)
        (p₂ : (C.upper S).Walk w y), (∀ z ∈ p₁.support, C.circ z ≠ c) ∧ C.circ w = c ∧
          p₁.length < p.length ∧ p₂.length < p.length
  | x, _, .nil => fun hx hy => absurd hy hx
  | x, y, .cons (v := z) h p => fun hx hy => by
    by_cases hz : C.circ z = c
    · exact ⟨x, z, .nil, h, p, by simp [hx], hz, by simp, by simp⟩
    · obtain ⟨u, w, p₁, huw, p₂, h1, hw, l1, l2⟩ := exists_first_hit p hz hy
      refine ⟨u, w, .cons h p₁, huw, p₂, ?_, hw, by simp [l1],
        by simp only [Walk.length_cons]; omega⟩
      intro v hv
      simp only [Walk.support_cons, List.mem_cons] at hv
      rcases hv with rfl | hv
      exacts [hx, h1 v hv]

/-- Two nodes of one circle joined in the upper ball. -/
def SameSide (C : Clusters α φ β γ N) (S : Set β) (x y : N) : Prop :=
  C.nodeSide x = C.nodeSide y ∧ (C.beside S (C.circ x)).Reachable (Sum.inl x) (Sum.inl y)

/-- Ends of edges of one block at one circle and one side, joined beside it without the block,
are one node, and otherwise both edges end there. -/
theorem next_eq_of_sameSide {S : Set β} {a b : α} {x y : N} (hS : C.block a ∈ S)
    (hab : C.block a = C.block b) (hc : C.circ x = C.circ y) (ha : C.IsEnd a x) (hb : C.IsEnd b y)
    (h : C.SameSide S x y) :
    (x = C.node a ∧ a = b) ∨ (x = C.parent a ∧ y = C.parent b ∧ C.next a = C.next b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rw [C.circ_node', C.circ_node'] at hc
    refine Or.inl ⟨rfl, eq_of_reachable_beside hab hS hc ?_⟩
    simpa [C.circ_node'] using h.2
  · rw [C.circ_node', C.circ_parent'] at hc
    have h1 := h.1
    rw [C.nodeSide_node, C.nodeSide_parent, hc, show C.ball (C.disc a) = C.ball (C.disc b) from hab,
      next] at h1
    simp at h1
  · rw [C.circ_node', C.circ_parent'] at hc
    have h1 := h.1
    rw [C.nodeSide_node, C.nodeSide_parent, ← hc,
      show C.ball (C.disc a) = C.ball (C.disc b) from hab, next] at h1
    simp at h1
  · rw [C.circ_parent', C.circ_parent'] at hc
    exact Or.inr ⟨rfl, rfl, hc⟩

/-- The two lemmas on walks in the upper ball, by induction on the length together. -/
theorem walk_lemmas : ∀ n : ℕ,
    (∀ {S : Set β} {x y : N} (p : (C.upper S).Walk x y), p.length ≤ n → C.circ x = C.circ y →
      C.SameSide S x y) ∧
    ∀ {S : Set β} {a b : α} {x y : N} (p : (C.upper S).Walk x y), p.length ≤ n →
      C.block a = C.block b → C.IsEnd a x → C.IsEnd b y → C.next a = C.next b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have side : ∀ {S : Set β} {x y : N} (p : (C.upper S).Walk x y), p.length ≤ n →
      C.circ x = C.circ y → C.SameSide S x y := by
    intro S x y p hn hc
    cases p with
    | nil => exact ⟨rfl, .rfl⟩
    | @cons _ z _ h r =>
      simp only [Walk.length_cons] at hn
      obtain ⟨u, w, r₁, huw, r₂, hr₁, hw, l1, l2⟩ :=
        exists_first_hit r (circ_ne_of_adj h).symm hc.symm
      obtain ⟨e, he, hex, hez, hends⟩ := exists_edge_of_adj h
      obtain ⟨e', he', heu, hew, hends'⟩ := exists_edge_of_adj huw
      have hK : C.block e = C.block e' :=
        block_eq_of_walk hez heu hex.tree_adj (hw ▸ hew.tree_adj) r₁ hr₁
      have hnext := (ih r₁.length (by omega)).2 r₁ le_rfl hK hez heu
      have hxw : C.SameSide S x w := by
        rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hends' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [C.circ_parent', C.circ_node'] at hw
            exact absurd (hnext.trans hw) (C.next_ne_lo e)
          · rw [C.circ_node', C.circ_node'] at hw
            refine ⟨?_, ?_⟩
            · rw [C.nodeSide_node, C.nodeSide_node, hw,
                show C.ball (C.disc e) = C.ball (C.disc e') from hK]
            · rw [C.circ_node']
              refine (beside_adj he).reachable.trans ?_
              have := beside_adj (C := C) he'
              rw [hw, ← hK] at this
              exact this.reachable.symm
        · rcases hends' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases avoids_or_passes (C.block e) r₁ with ⟨q, hq, hqs⟩ |
                ⟨f, u', w', p₁, -, hf, hu', -, -, hpar, hl, -⟩
            · have hc' := circ_eq_of_walk (Or.inl rfl) (Or.inl rfl) hK (Set.mem_insert _ _) q
              have := (ih q.length (by omega)).1 q le_rfl hc'
              rcases next_eq_of_sameSide (Set.mem_insert _ _) hK hc' (Or.inl rfl) (Or.inl rfl) this
                with ⟨-, rfl⟩ | ⟨h', -, -⟩
              · exact ⟨rfl, .rfl⟩
              · exact absurd h' (C.node_ne_parent e)
            · have := (ih p₁.length (by omega)).2 p₁ le_rfl hf.symm (Or.inl rfl) hu'
              refine absurd ?_ (hr₁ _ hpar)
              rw [C.circ_parent', C.circ_parent', this]
          · rw [C.circ_parent', C.circ_node'] at hw
            exact absurd (hw.trans hnext).symm (C.next_ne_lo e')
      have hrest := (ih r₂.length (by omega)).1 r₂ le_rfl (hw.trans hc)
      exact ⟨hxw.1.trans hrest.1, hxw.2.trans (hw ▸ hrest.2)⟩
  refine ⟨side, fun {S a b x y} p hn hab ha hb => ?_⟩
  rcases avoids_or_passes (C.block a) p with ⟨q, hq, -⟩ |
      ⟨f, u, w, p₁, p₂, hf, hu, hw, -, -, l1, l2⟩
  · have hc := circ_eq_of_walk ha hb hab (Set.mem_insert _ _) q
    rcases next_eq_of_sameSide (Set.mem_insert _ _) hab hc ha hb (side q (hq.trans hn) hc) with
      ⟨-, rfl⟩ | ⟨-, -, h⟩
    · rfl
    · exact h
  · exact ((ih p₁.length (by omega)).2 p₁ le_rfl hf.symm ha hu).trans
      ((ih p₂.length (by omega)).2 p₂ le_rfl (hf.trans hab) hw hb)

/-- Two nodes of one circle joined in the upper ball lie on one side of it, and are joined beside
it. -/
theorem sameSide_of_reachable {S : Set β} {x y : N} (h : (C.upper S).Reachable x y)
    (hc : C.circ x = C.circ y) : C.SameSide S x y :=
  let ⟨p⟩ := h
  (walk_lemmas p.length).1 p le_rfl hc

/-- Edges of one block with joined ends have one far circle. -/
theorem next_eq_of_reachable {S : Set β} {a b : α} {x y : N} (h : (C.upper S).Reachable x y)
    (hab : C.block a = C.block b) (ha : C.IsEnd a x) (hb : C.IsEnd b y) :
    C.next a = C.next b :=
  let ⟨p⟩ := h
  (walk_lemmas p.length).2 p le_rfl hab ha hb

/-- **Edges of one block on one upper face end at one circle.** -/
theorem next_eq_of_upRel {a b : α} (hab : C.block a = C.block b) (h : C.UpRel a b) :
    C.next a = C.next b :=
  next_eq_of_reachable h hab (Or.inl rfl) (Or.inl rfl)

/-- **Every edge is a bridge** of the upper ball: some set of nodes contains one end of the edge
alone, but no end or both ends of every other edge. -/
theorem exists_bridge (a : α) : ∃ T : Set N, C.node a ∈ T ∧ C.parent a ∉ T ∧
    ∀ b ≠ a, C.node b ∈ T ↔ C.parent b ∈ T := by
  have key {b : α} {y : N} (hb : C.IsEnd b y) (hab : C.block a = C.block b)
      (h : (C.upper {C.block a}).Reachable (C.node a) y) : a = b := by
    have hc := circ_eq_of_walk (.inl rfl) hb hab (Set.mem_singleton _) h.some
    exact (next_eq_of_sameSide (Set.mem_singleton _) hab hc (.inl rfl) hb
      (sameSide_of_reachable h hc)).elim And.right fun h => (C.node_ne_parent a h.1).elim
  refine ⟨{x | (C.upper {C.block a}).Reachable (C.node a) x}, .rfl, fun h => ?_, fun b hb => ?_⟩
  · have := circ_eq_of_walk (.inl rfl) (.inr rfl) rfl (Set.mem_singleton _) h.some
    rw [C.circ_node', C.circ_parent'] at this
    exact C.next_ne_lo a this.symm
  · by_cases h : C.block b = C.block a
    · exact iff_of_false (fun h' => hb (key (.inl rfl) h.symm h').symm)
        fun h' => hb (key (.inr rfl) h.symm h').symm
    · have hadj := adj_node_parent (S := {C.block a}) h
      exact ⟨fun h' => h'.trans hadj.reachable, fun h' => h'.trans hadj.reachable.symm⟩

end Clusters

end SkeinStructure.Guts
