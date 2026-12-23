import Canon.Bridge.Proofs.GilmerMasbaum.CombReflect
import Canon.Lemmas.Links2.Proofs.TemperleyLieb.StableBend
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.BlockCrossing
import Canon.Published2.TemperleyLieb.Fork

/-!
# Coloured trees

The proofs draw a lollipop graph as two binary trees over a common root edge, with a loop at every
leaf. They choose a Temperley–Lieb diagram on every edge, join the edges at the vertices and take
the result as a stable tangle. With straight strands on all edges this is the official diagram of
two coloured trees with a common root edge.

## Main results

* `stableDiagram_fork`: the vertices agree, for every admissible triple of colours.
* `rootState_eq`: the trees agree, for all colours that are admissible at the vertices.
-/

noncomputable section

namespace Published2.Links.TemperleyLieb

open Canon Canon.TL Sum
open Published2.TemperleyLieb (ColouredTree bendLeft fork)
open TemperleyLiebB (Diagram)

variable {K : Type*} [Field K] {δ : K} {a b c m n m' n' k : ℕ}

/-- For every admissible triple of colours, the vertex of the proofs is the stable tangle of the
official trivalent vertex. -/
theorem stableDiagram_fork (ha : a ≤ b + c) (hb : b ≤ a + c) (hc : c ≤ a + b)
    (he : Even (a + b + c)) :
    stableDiagram δ (fork ha hb hc he) = EdgeTree.forkState δ a b c := by
  obtain ⟨s, hs⟩ := he
  refine (stableDiagram_cast (by omega) (by omega) _).trans ?_
  rw [stableDiagram_tensor, stableDiagram_tensor, stableDiagram_id, stableDiagram_id, map_one,
    mul_one, one_mul, stableDiagram_rainbowCup, EdgeTree.forkState]

/-! ### Diagrams without caps -/

/-- Every strand that starts at a bottom point ends at a top point. -/
def NoCap (d : Diagram m n) : Prop := ∀ i, ∃ j, d.1 (inl i) = inr j

/-- No closed loop appears below a diagram without caps. -/
theorem NoCap.loops {e : Diagram n k} (he : NoCap e) (d : Diagram m n) : d.loops e = 0 := by
  obtain ⟨D, rfl⟩ := (matchingEquiv _ _).surjective d
  obtain ⟨E, rfl⟩ := (matchingEquiv _ _).surjective e
  rw [← loopCount_eq]
  refine PlanarMatching.loopCount_eq_zero fun j => ?_
  obtain ⟨t, ht⟩ := he j
  have h := PlanarMatching.stackSetoid_rel_upper D E (inl j)
  rw [show E.partner (inl j) = inr t from ht] at h
  exact ⟨inr t, h⟩

/-- Composites have no caps. -/
theorem NoCap.comp {d : Diagram m n} {e : Diagram n k} (hd : NoCap d) (he : NoCap e) :
    NoCap (d.comp e) := by
  obtain ⟨D, rfl⟩ := (matchingEquiv _ _).surjective d
  obtain ⟨E, rfl⟩ := (matchingEquiv _ _).surjective e
  intro i
  obtain ⟨j, hj⟩ := hd i
  obtain ⟨t, ht⟩ := he j
  refine ⟨t, ?_⟩
  rw [← matchingEquiv_comp]
  refine (PlanarMatching.stackPartner_eq_iff D E).2 ⟨by simp, ?_⟩
  have h₁ := PlanarMatching.stackSetoid_rel_lower D E (inl i)
  have h₂ := PlanarMatching.stackSetoid_rel_upper D E (inl j)
  rw [show D.partner (inl i) = inr j from hj] at h₁
  rw [show E.partner (inl j) = inr t from ht] at h₂
  exact Setoid.trans' _ h₁ h₂

/-- Diagrams side by side have no caps. -/
theorem NoCap.tensor {d : Diagram m n} {e : Diagram m' n'} (hd : NoCap d) (he : NoCap e) :
    NoCap (d.tensor e) := by
  intro i
  obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i
  · obtain ⟨j, hj⟩ := hd i
    refine ⟨finSumFinEquiv (inl j), ?_⟩
    change TemperleyLiebB.tensorEquiv m n m' n' (Sum.map d.1 e.1
      ((TemperleyLiebB.tensorEquiv m n m' n').symm
        (TemperleyLiebB.tensorEquiv m n m' n' (inl (inl i))))) = _
    rw [Equiv.symm_apply_apply, Sum.map_inl, hj]
    rfl
  · obtain ⟨j, hj⟩ := he i
    refine ⟨finSumFinEquiv (inr j), ?_⟩
    change TemperleyLiebB.tensorEquiv m n m' n' (Sum.map d.1 e.1
      ((TemperleyLiebB.tensorEquiv m n m' n').symm
        (TemperleyLiebB.tensorEquiv m n m' n' (inr (inl i))))) = _
    rw [Equiv.symm_apply_apply, Sum.map_inr, hj]
    rfl

/-- Straight strands have no caps. -/
theorem noCap_id (n : ℕ) : NoCap (Diagram.id n) := fun i => ⟨i, rfl⟩

/-- The numbers of points may be written differently. -/
theorem NoCap.cast (h : m = m') (h' : n = n') {d : Diagram m n} (hd : NoCap d) :
    NoCap (_root_.cast (congrArg₂ Diagram h h') d) := by
  subst h h'
  exact hd

/-- The official vertex has no caps. -/
theorem noCap_fork (ha : a ≤ b + c) (hb : b ≤ a + c) (hc : c ≤ a + b) (he : Even (a + b + c)) :
    NoCap (fork ha hb hc he) := by
  obtain ⟨s, hs⟩ := he
  exact .cast (by omega) (by omega) (((noCap_id _).tensor fun i => i.elim0).tensor (noCap_id _))

/-- The official state of a coloured tree has no caps. -/
theorem noCap_state : ∀ {c n : ℕ} (t : ColouredTree c n), NoCap t.state
  | _, _, .edge c => noCap_id c
  | _, _, .vertex ha hb hc he l r =>
    (noCap_fork ha hb hc he).comp ((noCap_state l).tensor (noCap_state r))

/-- The stable tangle of the official state of a tree with a vertex at its root edge. -/
theorem stableDiagram_vertex (ha : a ≤ b + c) (hb : b ≤ a + c) (hc : c ≤ a + b)
    (he : Even (a + b + c)) (l : ColouredTree a m) (r : ColouredTree b n) :
    stableDiagram δ (ColouredTree.vertex ha hb hc he l r).state =
      stableDiagram δ l.state * (stableStrands δ).sh a (stableDiagram δ r.state) *
        EdgeTree.forkState δ a b c := by
  have h := stableDiagram_mul (δ := δ) (fork ha hb hc he) (l.state.tensor r.state)
  rw [((noCap_state l).tensor (noCap_state r)).loops, pow_zero, one_smul, stableDiagram_tensor,
    stableDiagram_fork] at h
  exact h.symm

/-! ### The trees of the proofs -/

variable {nE g : ℕ} (loop : Fin g → Fin nE) (σ : Fin nE → ℕ)

/-- The official coloured tree is the given tree of the proofs, with a loop at every leaf and with
the colours `σ` of the edges: it has the same edges and colours, and it has two leaves for each
loop. -/
inductive IsTree : EdgeTree nE g → ∀ {c n : ℕ}, ColouredTree c n → Prop
  | leaf (h : Fin nE × Bool) (i : Fin g) (ha hb hc he) :
    IsTree (.leaf h i) (ColouredTree.vertex (a := σ (loop i)) (b := σ (loop i)) (c := σ h.1)
      ha hb hc he (.edge _) (.edge _))
  | node (h : Fin nE × Bool) (l r : EdgeTree nE g) {m n : ℕ} {s : ColouredTree (σ l.label.1) m}
      {t : ColouredTree (σ r.label.1) n} (ha hb hc he) (hl : IsTree l s) (hr : IsTree r t) :
    IsTree (.node h l r) (ColouredTree.vertex (c := σ h.1) ha hb hc he s t)

/-- The tree of the proofs with left and right exchanged at every vertex. -/
def mirror : EdgeTree nE g → EdgeTree nE g
  | .leaf h i => .leaf h i
  | .node h l r => .node h (mirror r) (mirror l)

/-- The mirror image has the same root edge. -/
theorem label_mirror : ∀ T : EdgeTree nE g, (mirror T).label = T.label
  | .leaf _ _ => rfl
  | .node _ _ _ => rfl

variable {loop σ}

/-- With straight strands on the edges, the part of a tree above its root edge is the stable tangle
of the official state. -/
theorem IsTree.stableDiagram_state {T : EdgeTree nE g} {t : ColouredTree c n}
    (h : IsTree loop σ T t) : c = σ T.label.1 ∧
      stableDiagram δ t.state = EdgeTree.body δ loop σ (fun e => Diagram.id (σ e)) T := by
  have he (e : Fin nE) : EdgeTree.edgeState δ σ (fun e => Diagram.id (σ e)) e = 1 :=
    stableDiagram_id _
  induction h with
  | leaf h i =>
    refine ⟨rfl, ?_⟩
    rw [stableDiagram_vertex, EdgeTree.body, he, ColouredTree.state, stableDiagram_id, map_one,
      one_mul]
  | node h l r _ _ _ _ _ _ ihl ihr =>
    refine ⟨rfl, ?_⟩
    rw [stableDiagram_vertex, EdgeTree.body, he, he, ihl.2, ihr.2, mul_one, mul_one]

section Turn

variable {τ : Canon.TL.StableTangle δ →ₗ[K] Canon.TL.StableTangle δ}
  (hmul : ∀ x y, τ (x * y) = τ y * τ x) (hone : τ 1 = 1)
  (hsh : ∀ x, τ ((stableStrands δ).shift x) = (stableStrands δ).shift (τ x))
  (hcup : τ (stableStrands δ).cup = (stableStrands δ).cap)
include hmul hone hsh hcup

/-- The half turn of a vertex is the vertex with left and right exchanged, upside down. -/
theorem isTurn_forkState (ha : a ≤ b + c) (hb : b ≤ a + c) (hc : c ≤ a + b)
    (he : Even (a + b + c)) :
    (stableStrands δ).IsTurn c (a + b) (EdgeTree.forkState δ a b c)
      (τ (EdgeTree.forkState δ b a c)) := by
  obtain ⟨s, hs⟩ := he
  have h := ((stableStrands δ).isTurn_arcCup ((a + b - c) / 2)).pad ((a + c - b) / 2)
    ((b + c - a) / 2)
  rw [EdgeTree.forkState, EdgeTree.forkState, StrandShift.antiMap_sh _ hsh,
    StrandShift.antiMap_arcCup _ hmul hone hsh hcup, add_comm b a]
  convert h using 1 <;> omega

/-- The half turn of a tree is its mirror image, upside down. -/
theorem IsTree.isTurn {T : EdgeTree nE g} {s : ColouredTree c m}
    (h : IsTree loop σ (mirror T) s) :
    (stableStrands δ).IsTurn c m (EdgeTree.body δ loop σ (fun e => Diagram.id (σ e)) T)
      (τ (stableDiagram δ s.state)) := by
  have he (e : Fin nE) : EdgeTree.edgeState δ σ (fun e => Diagram.id (σ e)) e = 1 :=
    stableDiagram_id _
  induction T generalizing c m with
  | leaf h' i =>
    cases h with
    | leaf _ _ ha hb hc he' =>
      rw [stableDiagram_vertex, EdgeTree.body, he, ColouredTree.state, stableDiagram_id, map_one,
        one_mul, one_mul, one_mul]
      exact isTurn_forkState hmul hone hsh hcup ha hb hc he'
  | node h' l r ihl ihr =>
    cases h with
    | @node _ _ _ m₁ m₂ s t ha hb hc he' hs ht =>
      have h₁ := ihr hs
      have h₂ := ihl ht
      rw [stableDiagram_vertex, EdgeTree.body, he, he, mul_one, mul_one]
      generalize stableDiagram δ s.state = X at h₁ ⊢
      generalize stableDiagram δ t.state = Y at h₂ ⊢
      rw [label_mirror] at ha hb hc he' h₁ h₂ ⊢
      rw [label_mirror] at ha hb hc he' ⊢
      have h₃ := isTurn_forkState hmul hone hsh hcup (a := σ l.label.1) (b := σ r.label.1)
        (c := σ h'.1) hb ha (by omega) (by rwa [add_comm (σ l.label.1)])
      have h₄ := h₁.pad (σ l.label.1) 0
      have h₅ := h₂.pad 0 m₁
      rw [add_zero, add_zero, StrandShift.sh_zero] at h₄
      rw [zero_add, zero_add, StrandShift.sh_zero, add_comm m₂] at h₅
      rw [hmul, hmul, StrandShift.antiMap_sh _ hsh, ← h₁.isHom.2, ← mul_assoc,
        mul_assoc (EdgeTree.body _ _ _ _ l)]
      exact (h₃.comp h₄).comp h₅

end Turn

/-- With straight strands on all edges, the two trees of the proofs over their common edge are the
official state of the two coloured trees with a common root edge. Officially the leaves of the one
tree are bottom points and those of the other one top points; the former are bent around the left
side of the strip to the top, and so their tree is seen in a mirror. -/
theorem rootState_eq {L R : EdgeTree nE g} {s : ColouredTree c m} {t : ColouredTree c n}
    (hs : IsTree loop σ (mirror L) s) (ht : IsTree loop σ R t) :
    EdgeTree.rootState δ loop σ (fun e => Diagram.id (σ e)) L R =
      stableDiagram δ (bendLeft (Nat.zero_add (m + n)).symm (s.glue t)) := by
  let F (n m : ℕ) : (TLCat.of δ n ⟶ TLCat.of δ m) →ₗ[K] (TLCat.of δ m ⟶ TLCat.of δ n) :=
    (Canon.TL.basis δ n m).constr K fun D => diagram δ D.reflect
  have hF (n m : ℕ) (D : PlanarMatching n m) : F n m (diagram δ D) = diagram δ D.reflect := by
    rw [← Canon.TL.basis_apply, Module.Basis.constr_basis]
  obtain ⟨τ, hτ, hmul, hone, hsh, hcup, -⟩ := exists_stableReflect hF
  have hflip : stableDiagram δ s.state.flip = τ (stableDiagram δ s.state) := by
    rw [stableDiagram, stableDiagram, hτ, hF]
    rfl
  have hglue : stableDiagram δ (s.glue t) =
      stableDiagram δ t.state * stableDiagram δ s.state.flip := by
    rw [stableDiagram_mul, (noCap_state t).loops, pow_zero, one_smul, ColouredTree.glue]
  have hL := hs.isTurn hmul hone hsh hcup
  obtain ⟨hc, -⟩ := hs.stableDiagram_state (δ := δ)
  rw [label_mirror] at hc
  rw [stableDiagram_bendLeft, hglue, map_mul, mul_assoc, hflip, sh_mul_arcCup hL, ← mul_assoc,
    ← hL.isHom.1, ht.stableDiagram_state.2, EdgeTree.rootState, ← hc,
    TemperleyLiebB.Diagram.toMatching_id, PlanarMatching.reflect_id, diagram_id, stableOf_id,
    mul_one]

end Published2.Links.TemperleyLieb
