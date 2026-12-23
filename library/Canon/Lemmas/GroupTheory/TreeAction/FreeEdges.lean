import Mathlib.Algebra.Group.Action.Sum
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Moves of trees with free orbits of edges

A group acts freely on the edges of a tree. Two moves give new trees of this kind: free orbits of
leaves may be added, and an orbit of edges may be attached elsewhere, by moving one end of an edge
to a vertex that stays joined to it when the orbit is removed. Neither changes the stabilisers of
the old vertices.

## Main definitions

* `TreeAction.IsFreeOnEdges`: a tree on whose edges a group acts freely.

## Main results

* `TreeAction.IsFreeOnEdges.pendant`: adding an orbit of leaves.
* `TreeAction.IsFreeOnEdges.reattach`: moving an end of an orbit of edges.
-/

open SimpleGraph

universe u v

namespace TreeAction

variable {G : Type u} [Group G] {V : Type v}

/-- A group acts on a tree so that only `1` maps an edge to itself, in either direction. -/
structure IsFreeOnEdges (G : Type u) [Group G] [MulAction G V] (T : SimpleGraph V) : Prop where
  /-- The graph is a tree. -/
  isTree : T.IsTree
  /-- The action keeps adjacency. -/
  adj : ∀ (g : G) ⦃x y⦄, T.Adj x y → T.Adj (g • x) (g • y)
  /-- An element keeping an edge is trivial. -/
  eq_one : ∀ ⦃g : G⦄ ⦃x y⦄, T.Adj x y → s(g • x, g • y) = s(x, y) → g = 1

variable [MulAction G V]

/-- The graph left when the orbit of the pair `(a, b)` is removed. -/
def cutOrbit (G : Type u) [Group G] [MulAction G V] (T : SimpleGraph V) (a b : V) :
    SimpleGraph V :=
  T.deleteEdges (Set.range fun g : G => s(g • a, g • b))

theorem cutOrbit_adj {T : SimpleGraph V} {a b x y : V} :
    (cutOrbit G T a b).Adj x y ↔ T.Adj x y ∧ ∀ g : G, s(g • a, g • b) ≠ s(x, y) := by
  simp [cutOrbit]

/-- The graph with the orbit of an edge `(x, b)` replaced by the orbit of `(y, b)`. -/
def reattachGraph (G : Type u) [Group G] [MulAction G V] (T : SimpleGraph V) (x b y : V) :
    SimpleGraph V :=
  cutOrbit G T x b ⊔ SimpleGraph.fromRel fun p q => ∃ g : G, p = g • y ∧ q = g • b

theorem smul_sym2_eq {g : G} {x y x' y' : V} (h : s(x, y) = s(x', y')) :
    s(g • x, g • y) = s(g • x', g • y') := by
  simpa using congrArg (Sym2.map (g • ·)) h

variable {T : SimpleGraph V}

namespace IsFreeOnEdges

variable (hT : IsFreeOnEdges G T)
include hT

/-- Translates of an edge by different elements differ. -/
theorem eq_of_sym2_eq {a b : V} (hab : T.Adj a b) {g h : G}
    (he : s(g • a, g • b) = s(h • a, h • b)) : g = h := by
  refine (inv_mul_eq_one.1 (hT.eq_one hab ?_)).symm
  simpa [mul_smul] using smul_sym2_eq (g := h⁻¹) he

/-- Translation respects the graph without an orbit. -/
theorem cutOrbit_adj_smul {a b x y : V} (g : G) (h : (cutOrbit G T a b).Adj x y) :
    (cutOrbit G T a b).Adj (g • x) (g • y) := by
  rw [cutOrbit_adj] at h ⊢
  refine ⟨hT.adj g h.1, fun k hk => h.2 (g⁻¹ * k) ?_⟩
  simpa [mul_smul] using smul_sym2_eq (g := g⁻¹) hk

/-- Translation respects connection in the graph without an orbit. -/
theorem cutOrbit_reachable_smul {a b x y : V} (g : G) (h : (cutOrbit G T a b).Reachable x y) :
    (cutOrbit G T a b).Reachable (g • x) (g • y) :=
  h.map ⟨(g • ·), fun h => hT.cutOrbit_adj_smul g h⟩

/-- The ends of an edge fall apart when it is removed. -/
theorem not_reachable_deleteEdges {a b : V} (hab : T.Adj a b) :
    ¬ (T.deleteEdges {s(a, b)}).Reachable a b :=
  (SimpleGraph.isBridge_iff).1 (isAcyclic_iff_forall_isBridge.1 hT.isTree.2 hab)

/-- An orbit of free leaves may be added. -/
theorem pendant (x₀ : V) :
    IsFreeOnEdges G (SimpleGraph.fromRel fun p q : V ⊕ G =>
      (∃ x y, T.Adj x y ∧ p = .inl x ∧ q = .inl y) ∨ ∃ g : G, p = .inl (g • x₀) ∧ q = .inr g) := by
  set T' := SimpleGraph.fromRel fun p q : V ⊕ G =>
    (∃ x y, T.Adj x y ∧ p = .inl x ∧ q = .inl y) ∨ ∃ g : G, p = .inl (g • x₀) ∧ q = .inr g
  have hll : ∀ x y, T'.Adj (.inl x) (.inl y) ↔ T.Adj x y := by
    intro x y
    simp only [T', fromRel_adj, ne_eq, Sum.inl.injEq, reduceCtorEq, and_false, exists_false,
      or_false]
    constructor
    · rintro ⟨-, ⟨_, _, h, rfl, rfl⟩ | ⟨_, _, h, rfl, rfl⟩⟩
      exacts [h, h.symm]
    · exact fun h => ⟨h.ne, .inl ⟨x, y, h, rfl, rfl⟩⟩
  have hlr : ∀ x g, T'.Adj (.inl x) (.inr g) ↔ x = g • x₀ := by simp [T']
  have hrr : ∀ g h, ¬ T'.Adj (.inr g) (.inr h) := by simp [T']
  let emb : T →g T' := ⟨Sum.inl, fun h => (hll _ _).2 h⟩
  have : Nonempty (V ⊕ G) := ⟨.inl x₀⟩
  refine ⟨⟨⟨fun p q => ?_⟩, ?_⟩, ?_, ?_⟩
  · have key : ∀ p : V ⊕ G, T'.Reachable (.inl x₀) p := by
      rintro (x | g)
      · exact (hT.isTree.connected.preconnected x₀ x).map emb
      · exact ((hT.isTree.connected.preconnected x₀ (g • x₀)).map emb).trans
          ((hlr _ g).2 rfl).reachable
    exact (key p).symm.trans (key q)
  · -- an edge at a leaf is a bridge, and so is an old edge
    have leaf : ∀ g (p : V ⊕ G),
        (T'.deleteEdges {s(.inl (g • x₀), .inr g)}).Reachable (.inr g) p → p = .inr g := by
      intro g p h
      rw [reachable_iff_reflTransGen] at h
      induction h with
      | refl => rfl
      | @tail q z _ hqz ih =>
        subst ih
        obtain ⟨hadj, hne⟩ := deleteEdges_adj.1 hqz
        rcases z with z | z
        · exact absurd (by simp [(hlr z g).1 hadj.symm]) hne
        · exact absurd hadj (hrr g z)
    refine isAcyclic_iff_forall_isBridge.2 fun e he => ?_
    induction e using Sym2.ind with | _ p q =>
    rw [mem_edgeSet] at he
    rw [SimpleGraph.isBridge_iff]
    rcases p with x | g <;> rcases q with y | h
    · intro hr
      let back : V ⊕ G → V := Sum.elim id (· • x₀)
      refine hT.not_reachable_deleteEdges ((hll x y).1 he) ?_
      rw [reachable_iff_reflTransGen] at hr
      have : ∀ p, Relation.ReflTransGen (T'.deleteEdges {s(.inl x, .inl y)}).Adj (.inl x) p →
          (T.deleteEdges {s(x, y)}).Reachable x (back p) := by
        intro p hp
        induction hp with
        | refl => rfl
        | @tail q z _ hqz ih =>
          refine ih.trans ?_
          obtain ⟨hadj, hne⟩ := deleteEdges_adj.1 hqz
          rcases q with q | q <;> rcases z with z | z
          · refine Adj.reachable (deleteEdges_adj.2 ⟨(hll q z).1 hadj, fun hh => hne ?_⟩)
            simpa [back, Sym2.eq_iff] using hh
          · simp [back, (hlr q z).1 hadj]
          · simp [back, (hlr z q).1 hadj.symm]
          · exact absurd hadj (hrr q z)
      exact this _ hr
    · obtain rfl := (hlr x h).1 he
      exact fun hr => Sum.inl_ne_inr (leaf h _ hr.symm)
    · obtain rfl := (hlr y g).1 he.symm
      exact fun hr => Sum.inl_ne_inr (leaf g _ (Sym2.eq_swap ▸ hr))
    · exact absurd he (hrr g h)
  · rintro k (x | g) (y | h) he
    · exact (hll _ _).2 (hT.adj k ((hll _ _).1 he))
    · refine (hlr _ _).2 ?_
      simp [(hlr _ _).1 he, mul_smul]
    · refine ((hlr _ _).2 ?_).symm
      simp [(hlr _ _).1 he.symm, mul_smul]
    · exact absurd he (hrr g h)
  · rintro k (x | g) (y | h) he hk <;> simp only [Sum.smul_inl, Sum.smul_inr] at hk
    · exact hT.eq_one ((hll _ _).1 he) (by simpa [Sym2.eq_iff] using hk)
    · simp_all
    · simp_all
    · exact absurd he (hrr g h)

/-- An end of an orbit of edges may be moved to a vertex joined to it off the orbit. -/
theorem reattach {x b y : V} (hxb : T.Adj x b) (hy : (cutOrbit G T x b).Reachable x y) :
    IsFreeOnEdges G (reattachGraph G T x b y) := by
  set T₂ := reattachGraph G T x b y
  have hcut : ∀ {g : G} {p q : V}, (cutOrbit G T x b).Reachable p q →
      (T.deleteEdges {s(g • x, g • b)}).Reachable p q := fun {g p q} h =>
    h.mono fun p q hpq => deleteEdges_adj.2 ⟨(cutOrbit_adj.1 hpq).1, fun hh =>
      (cutOrbit_adj.1 hpq).2 g (Set.mem_singleton_iff.1 hh).symm⟩
  have hyb : ∀ g : G, g • y ≠ g • b := fun g h => hT.not_reachable_deleteEdges hxb <| by
    simpa using hcut (g := 1) ((MulAction.injective g h) ▸ hy)
  have hadj2 : ∀ {p q}, T₂.Adj p q ↔ (cutOrbit G T x b).Adj p q ∨
      ∃ g : G, s(g • y, g • b) = s(p, q) := by
    intro p q
    simp only [T₂, reattachGraph, sup_adj, fromRel_adj, Sym2.eq_iff]
    constructor
    · rintro (h | ⟨-, ⟨g, rfl, rfl⟩ | ⟨g, rfl, rfl⟩⟩)
      exacts [.inl h, .inr ⟨g, .inl ⟨rfl, rfl⟩⟩, .inr ⟨g, .inr ⟨rfl, rfl⟩⟩]
    · rintro (h | ⟨g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      exacts [.inl h, .inr ⟨hyb g, .inl ⟨g, rfl, rfl⟩⟩, .inr ⟨(hyb g).symm, .inr ⟨g, rfl, rfl⟩⟩]
  have hnew : ∀ g : G, T₂.Adj (g • y) (g • b) := fun g => hadj2.2 (.inr ⟨g, rfl⟩)
  have hold : cutOrbit G T x b ≤ T₂ := fun p q h => hadj2.2 (.inl h)
  -- a translate of the old edge is crossed off the new translate
  have step : ∀ g h : G, g ≠ h →
      (T.deleteEdges {s(g • x, g • b)}).Reachable (h • y) (h • b) := fun g h hne =>
    (hcut (hT.cutOrbit_reachable_smul h hy)).symm.trans <| Adj.reachable <|
      deleteEdges_adj.2 ⟨hT.adj h hxb, fun hh =>
        hne (hT.eq_of_sym2_eq hxb (Set.mem_singleton_iff.1 hh).symm)⟩
  have := hT.isTree.connected.nonempty
  refine ⟨⟨⟨fun p q => ?_⟩, ?_⟩, ?_, ?_⟩
  · obtain ⟨w⟩ := hT.isTree.connected.preconnected p q
    induction w with
    | nil => rfl
    | @cons p p' _ hpp' _ ih =>
      refine Reachable.trans ?_ ih
      by_cases h : ∃ g : G, s(g • x, g • b) = s(p, p')
      · obtain ⟨g, hg⟩ := h
        have h1 : T₂.Reachable (g • x) (g • b) :=
          ((hT.cutOrbit_reachable_smul g hy).mono hold).trans (hnew g).reachable
        rcases Sym2.eq_iff.1 hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [h1, h1.symm]
      · exact (hold (cutOrbit_adj.2 ⟨hpp', fun g hg => h ⟨g, hg⟩⟩)).reachable
  · have bridge : ∀ g : G, ¬ (T₂.deleteEdges {s(g • y, g • b)}).Reachable (g • y) (g • b) := by
      intro g hr
      refine hT.not_reachable_deleteEdges (hT.adj g hxb) ?_
      refine (hcut (hT.cutOrbit_reachable_smul g hy)).trans ?_
      suffices ∀ z, Relation.ReflTransGen (T₂.deleteEdges {s(g • y, g • b)}).Adj (g • y) z →
          (T.deleteEdges {s(g • x, g • b)}).Reachable (g • y) z from
        this _ ((reachable_iff_reflTransGen _ _).1 hr)
      intro z hz
      induction hz with
      | refl => rfl
      | @tail p q _ hpq ih =>
        refine ih.trans ?_
        obtain ⟨hpq, hne⟩ := deleteEdges_adj.1 hpq
        rcases hadj2.1 hpq with h | ⟨k, hk⟩
        · exact hcut h.reachable
        · have hkg : g ≠ k := by
            rintro rfl
            exact hne (Set.mem_singleton_iff.2 hk.symm)
          rcases Sym2.eq_iff.1 hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [step g k hkg, (step g k hkg).symm]
    intro p c hc
    by_cases hn : ∃ g : G, s(g • y, g • b) ∈ c.edges
    · obtain ⟨g, hg⟩ := hn
      exact (isBridge_iff_forall_cycle_notMem (hnew g)).1 (SimpleGraph.isBridge_iff.2 (bridge g))
        c hc hg
    · have hE : ∀ e ∈ c.edges, e ∈ T.edgeSet := by
        intro e he
        induction e using Sym2.ind with | _ a a' =>
        rcases hadj2.1 (c.adj_of_mem_edges he) with h | ⟨g, hg⟩
        · exact (cutOrbit_adj.1 h).1
        · exact absurd ⟨g, hg ▸ he⟩ hn
      exact hT.isTree.2 _ (hc.transfer hE)
  · intro g p q h
    rcases hadj2.1 h with h | ⟨k, hk⟩
    · exact hadj2.2 (.inl (hT.cutOrbit_adj_smul g h))
    · refine hadj2.2 (.inr ⟨g * k, ?_⟩)
      rw [mul_smul, mul_smul]
      exact smul_sym2_eq hk
  · intro g p q h he
    rcases hadj2.1 h with h | ⟨k, hk⟩
    · exact hT.eq_one (cutOrbit_adj.1 h).1 he
    · -- the conjugate keeps the new edge, so keeps the old one
      have h1 : s((k⁻¹ * g * k) • y, (k⁻¹ * g * k) • b) = s(y, b) := by
        have h2 := (smul_sym2_eq (g := g) hk).trans (he.trans hk.symm)
        simpa [mul_smul] using smul_sym2_eq (g := k⁻¹) h2
      have h3 : k⁻¹ * g * k = 1 := by
        by_contra hj
        have h4 := hcut (g := 1) hy
        have h5 := step 1 (k⁻¹ * g * k) (Ne.symm hj)
        simp only [one_smul] at h4 h5
        rcases Sym2.eq_iff.1 h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [e1, e2] at h5
          exact hT.not_reachable_deleteEdges hxb (h4.trans h5)
        · rw [e1, e2] at h5
          exact hT.not_reachable_deleteEdges hxb (h4.trans h5.symm)
      simpa [mul_eq_one_iff_eq_inv, inv_mul_eq_one] using h3

end IsFreeOnEdges

end TreeAction
