/-
The subgraphs of fat graphs that can be collapsed, in the proofs and in the official sense.
-/
import Canon.Lemmas.Links2.Proofs.FatGraph.Core
import Canon.Lemmas.Links2.Proofs.FatGraph.SameFace
import Canon.Lemmas.Links2.Proofs.FatGraph.Subgraph
import Canon.Lemmas.Surface.FatGraph.Contract.Circles

/-!
# Subgraphs that can be collapsed

In the proofs on mapping classes a subgraph of a fat graph can be collapsed when every reduced path
in it that is closed or joins special vertices runs on a peripheral circle.  The official notion
says that each component is a tree with at most one marked vertex, or has a peripheral circle as its
core and no marked vertex.

## Main results

* `Published2.Links.FatGraph.isCollapsible_iff`: the subgraphs that can be collapsed agree.
-/

open Equiv.Perm

namespace Published2.Links.FatGraph

open FatGraphMap (graph isEdgePath_iff)
open SurfaceFatGraph (toFatGraph)
open Surface.FatGraph (SameVertex)

variable {G : Surface.FatGraph} {A B : Set G.Dart} {u v x : G.Dart} {l : List G.Dart}

/-- A dart that is alone at its vertex. -/
theorem eq_of_sameVertex {a b : G.Dart} (h : G.SameVertex a b) (ha : G.σ a = a) : b = a := by
  obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, ha]

/-- An edge whose two ends meet no other edge is a component of the graph. -/
theorem eq_or_eq_of_isWalk {y : G.Dart} (hy : G.σ y = y) (hy' : G.σ (G.τ y) = G.τ y)
    (hu : u = y ∨ u = G.τ y) (hw : G.IsWalk u l v) :
    (∀ e ∈ l, e = y ∨ e = G.τ y) ∧ (v = y ∨ v = G.τ y) := by
  induction l generalizing u with
  | nil =>
    refine ⟨by simp, ?_⟩
    rcases hu with rfl | rfl
    exacts [Or.inl (eq_of_sameVertex hw hy), Or.inr (eq_of_sameVertex hw hy')]
  | cons a l ih =>
    have ha : a = y ∨ a = G.τ y := by
      rcases hu with rfl | rfl
      exacts [Or.inl (eq_of_sameVertex hw.1 hy), Or.inr (eq_of_sameVertex hw.1 hy')]
    obtain ⟨h₁, h₂⟩ := ih (u := G.τ a) (by
      rcases ha with rfl | rfl
      exacts [Or.inr rfl, Or.inl (G.τ_τ y)]) hw.2
    exact ⟨fun e he => (List.mem_cons.1 he).elim (fun h => h ▸ ha) (h₁ e), h₂⟩

variable {C : Set G.Dart} {c : G.Dart}

/-- The boundary walk of a peripheral circle turns back nowhere, unless the circle is a single edge
whose ends meet no other edge. -/
theorem next_ne_or_exists (hc : G.IsCircleGenerator C c) :
    (∀ n, G.next (G.next^[n] c) ≠ G.τ (G.next^[n] c)) ∨
      ∃ y ∈ C, G.σ y = y ∧ G.σ (G.τ y) = G.τ y ∧ ∀ d ∈ C, d = y ∨ d = G.τ y := by
  by_cases h : ∀ n, G.next (G.next^[n] c) ≠ G.τ (G.next^[n] c)
  · exact Or.inl h
  push Not at h
  obtain ⟨m, hm⟩ := h
  have h₂ : G.next (G.next (G.next^[m] c)) = G.next^[m] c := by
    rw [← Function.iterate_succ_apply' G.next, ← Function.iterate_succ_apply' G.next]
    refine hc.2.2 _ _ ?_
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hm]
    have := (Surface.FatGraph.sameVertex_τ_next (G.τ (G.next^[m] c))).symm
    rwa [G.τ_τ] at this
  have hy' : G.σ (G.τ (G.next^[m] c)) = G.τ (G.next^[m] c) := hm
  have hy : G.σ (G.next^[m] c) = G.next^[m] c := by
    rw [hm] at h₂
    have : G.σ (G.τ (G.τ (G.next^[m] c))) = G.next^[m] c := h₂
    rwa [G.τ_τ] at this
  refine Or.inr ⟨_, hc.iterate_mem m, hy, hy', fun d hd => ?_⟩
  have key : ∀ n, G.next^[n] (G.next^[m] c) = G.next^[m] c ∨
      G.next^[n] (G.next^[m] c) = G.τ (G.next^[m] c) := fun n => by
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h
      · exact Or.inr ((congrArg G.next h).trans hm)
      · exact Or.inl (by rw [h, ← hm, h₂])
  have hall : ∀ n, G.next^[n] c = G.next^[m] c ∨ G.next^[n] c = G.τ (G.next^[m] c) := fun n => by
    obtain ⟨q, hq, hper⟩ := G.next_injective.mem_periodicPts c
    have := key (n + m * q - m)
    rwa [← Function.iterate_add_apply, Nat.sub_add_cancel
      ((Nat.le_mul_of_pos_right m hq).trans (Nat.le_add_left _ _)), Function.iterate_add_apply,
      (hper.const_mul m).eq] at this
  obtain ⟨n, rfl | rfl⟩ := (hc.1 d).1 hd
  · exact hall n
  · rcases hall n with h | h
    · exact Or.inr (congrArg G.τ h)
    · exact Or.inl (by rw [h, G.τ_τ])

/-- Around a circle whose boundary walk turns back nowhere there is a closed reduced path. -/
theorem exists_loop (hc : G.IsCircleGenerator C c)
    (hne : ∀ n, G.next (G.next^[n] c) ≠ G.τ (G.next^[n] c)) {d : G.Dart} (hd : d ∈ C) :
    ∃ m, m ≠ [] ∧ (∀ x ∈ m, x ∈ C) ∧ G.IsReduced m ∧ G.IsWalk d m d := by
  obtain ⟨n, hn⟩ : ∃ n, G.SameVertex d (G.next^[n] c) := by
    obtain ⟨n, rfl | rfl⟩ := (hc.1 d).1 hd
    · exact ⟨n, SameVertex.refl G _⟩
    · exact ⟨n + 1, Function.iterate_succ_apply' G.next n c ▸
        Surface.FatGraph.sameVertex_τ_next _⟩
  obtain ⟨m, hw, hr, hm⟩ := Surface.FatGraph.exists_loop_of_mem_core
    (Surface.FatGraph.iterate_next_mem_core (A := C) hc.iterate_mem hne n)
  exact ⟨_, List.cons_ne_nil _ _, fun x hx => Surface.FatGraph.core_subset _ (hm x hx),
    (List.isChain_append.1 hr).1, (hw.congr_start hn).congr_end hn.symm⟩

/-- A reduced path in a subgraph that can be collapsed, from a special vertex to a circle of the
subgraph, runs on that circle. -/
theorem mem_circle (hA : G.IsCollapsible A) (hC : C ⊆ A) (hc : G.IsCircleGenerator C c)
    (hne : ∀ n, G.next (G.next^[n] c) ≠ G.τ (G.next^[n] c)) (hu : G.IsSpecial A u)
    (hw : G.IsWalk u l v) (hr : G.IsReduced l) (hlA : ∀ e ∈ l, e ∈ A)
    (hv : ∃ d ∈ C, G.SameVertex v d) :
    (∃ d ∈ C, G.SameVertex u d) ∧ ∀ e ∈ l, e ∈ C := by
  induction hn : l.length using Nat.strong_induction_on generalizing l v with
  | _ n ih => ?_
  by_cases hl : l = []
  · subst hl
    obtain ⟨d, hd, hvd⟩ := hv
    exact ⟨⟨d, hd, SameVertex.trans hw hvd⟩, by simp⟩
  obtain ⟨p, z, rfl⟩ := (List.eq_nil_or_concat' l).resolve_left hl
  obtain ⟨w, hp, hz, hzv⟩ := Surface.FatGraph.isWalk_append.1 hw
  obtain ⟨d, hd, hvd⟩ := hv
  by_cases hzC : z ∈ C
  · obtain ⟨h₁, h₂⟩ := ih p.length (by simp at hn; omega) (hp.congr_end hz)
      (List.isChain_append.1 hr).1 (fun e he => hlA e (List.mem_append_left _ he))
      ⟨z, hzC, SameVertex.refl G z⟩ rfl
    refine ⟨h₁, fun e he => ?_⟩
    rcases List.mem_append.1 he with he | he
    exacts [h₂ e he, List.mem_singleton.1 he ▸ hzC]
  obtain ⟨m, hm0, hmC, hmr, hmw⟩ := exists_loop hc hne hd
  have hm : G.IsWalk v m v := (hmw.congr_start hvd).congr_end hvd.symm
  have hwalk : G.IsWalk u ((p ++ [z]) ++ m ++ G.revWalk (p ++ [z])) u :=
    (hw.append hm).append hw.revWalk
  have hred : G.IsReduced ((p ++ [z]) ++ m ++ G.revWalk (p ++ [z])) := by
    refine List.isChain_append.2 ⟨List.isChain_append.2 ⟨hr, hmr, fun x hx y hy h => hzC ?_⟩,
      hr.revWalk, fun x hx y hy h => hzC ?_⟩
    · obtain rfl : z = x := by simpa using hx
      have := hc.τ_mem (hmC y (List.mem_of_mem_head? hy))
      rwa [h, G.τ_τ] at this
    · rw [List.getLast?_append_of_ne_nil _ hm0] at hx
      obtain rfl : G.τ z = y := by simpa using hy
      have e : z = x := by simpa [G.τ_τ] using congrArg G.τ h
      exact e ▸ hmC x (List.mem_of_mem_getLast? hx)
  have hlA' : ∀ e ∈ (p ++ [z]) ++ m ++ G.revWalk (p ++ [z]), e ∈ A := by
    intro e he
    rcases List.mem_append.1 he with he | he
    · rcases List.mem_append.1 he with he | he
      exacts [hlA e he, hC (hmC e he)]
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
      exact hA.1 x (hlA x (List.mem_reverse.1 hx))
  obtain ⟨D, -, hD, hlD⟩ := hA.2 u u _ (by simp) hlA' hwalk hred (Or.inr ⟨hu, hu⟩)
  exact absurd (List.mem_append_right _ (List.mem_map.2
      ⟨z, List.mem_reverse.2 (List.mem_append_right _ (List.mem_singleton_self z)), rfl⟩))
    (hD.not_mem_τ hwalk hred hlD
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_singleton_self z)))))

/-- The darts of the component of the vertex of `x` in the subgraph `A`. -/
def part (A : Set G.Dart) (x : G.Dart) : Set G.Dart :=
  {e | e ∈ A ∧ ∃ l, G.IsWalk x l e ∧ ∀ y ∈ l, y ∈ A}

/-- The component of a vertex is a subgraph. -/
theorem isSubgraph_part (hA : G.IsSubgraph A) (x : G.Dart) : G.IsSubgraph (part A x) := by
  rintro e ⟨he, l, hl, hlA⟩
  refine ⟨hA e he, l ++ [e], hl.append (Surface.FatGraph.isWalk_singleton e), fun y hy => ?_⟩
  rcases List.mem_append.1 hy with hy | hy
  exacts [hlA y hy, List.mem_singleton.1 hy ▸ he]

/-- The darts of a path in the subgraph that starts in the component lie in the component. -/
theorem mem_part_of_isWalk {l' : List G.Dart} (hl : G.IsWalk x l u) (hlA : ∀ y ∈ l, y ∈ A)
    (hw : G.IsWalk u l' v) (hlA' : ∀ y ∈ l', y ∈ A) : ∀ e ∈ l', e ∈ part A x := by
  intro e he
  obtain ⟨p, q, rfl⟩ := List.append_of_mem he
  obtain ⟨w, hp, hw', -⟩ := Surface.FatGraph.isWalk_append.1 hw
  refine ⟨hlA' e he, l ++ p, hl.append (hp.congr_end hw'), fun y hy => ?_⟩
  rcases List.mem_append.1 hy with hy | hy
  exacts [hlA y hy, hlA' y (List.mem_append_left _ hy)]

/-- The component of `x` in the subgraph `A` is a tree with at most one marked vertex, or it has no
marked vertex and its core is a peripheral circle. -/
def IsTreeOrCircle (A : Set G.Dart) (x : G.Dart) : Prop :=
  (G.core (part A x) = ∅ ∧ ∀ a b l l', G.IsWalk x l a → (∀ y ∈ l, y ∈ A) → G.IsWalk x l' b →
    (∀ y ∈ l', y ∈ A) → a ∈ G.marked → b ∈ G.marked → G.SameVertex a b) ∨
  ((∀ a l, G.IsWalk x l a → (∀ y ∈ l, y ∈ A) → a ∉ G.marked) ∧
    ∃ c, (∀ m n : ℕ, G.SameVertex (G.next^[m] c) (G.next^[n] c) → G.next^[m] c = G.next^[n] c) ∧
      G.core (part A x) = {d | ∃ n : ℕ, d = G.next^[n] c ∨ d = G.τ (G.next^[n] c)})

/-- The component contains the boundary walk of each of its darts that stays in the subgraph. -/
theorem iterate_next_mem_part (hc : ∀ n, G.next^[n] c ∈ A) {m : ℕ} (hm : G.next^[m] c ∈ part A x)
    (n : ℕ) : G.next^[n] c ∈ part A x := by
  have key : ∀ k, G.next^[m + k] c ∈ part A x := fun k => by
    induction k with
    | zero => exact hm
    | succ k ih =>
      obtain ⟨he, l, hl, hlA⟩ := ih
      refine ⟨hc _, l ++ [G.next^[m + k] c], ?_, fun y hy => ?_⟩
      · refine (hl.append (Surface.FatGraph.isWalk_singleton _)).congr_end ?_
        rw [← Nat.add_assoc, Function.iterate_succ_apply']
        exact Surface.FatGraph.sameVertex_τ_next _
      · rcases List.mem_append.1 hy with hy | hy
        exacts [hlA y hy, List.mem_singleton.1 hy ▸ he]
  obtain ⟨q, hq, hper⟩ := G.next_injective.mem_periodicPts c
  have := key (n + m * q - m)
  rwa [Nat.add_sub_cancel' ((Nat.le_mul_of_pos_right m hq).trans (Nat.le_add_left _ _)),
    Function.iterate_add_apply, (hper.const_mul m).eq] at this

/-- A dart of the core that is alone at its head does not exist. -/
theorem notMem_core_of_σ_eq {e : G.Dart} (he : G.σ (G.τ e) = G.τ e) : e ∉ G.core B := fun h => by
  obtain ⟨z, -, hz, hne⟩ := Surface.FatGraph.exists_mem_core_head h
  exact hne (eq_of_sameVertex hz he)

/-- The ends of an isolated edge are alone at their vertices. -/
theorem notMem_core_of_eq_or_eq {y e : G.Dart} (hy : G.σ y = y) (hy' : G.σ (G.τ y) = G.τ y)
    (he : e = y ∨ e = G.τ y) : e ∉ G.core B := by
  rcases he with rfl | rfl
  · exact notMem_core_of_σ_eq hy'
  · exact notMem_core_of_σ_eq (by rwa [G.τ_τ])

/-- The components of a subgraph that can be collapsed. -/
theorem isTreeOrCircle_of_isCollapsible (hA : G.IsCollapsible A) (x : G.Dart) :
    IsTreeOrCircle A x := by
  have hloop : ∀ e ∈ G.core (part A x), ∃ l C, G.IsWalk e (e :: l) e ∧ G.IsReduced (e :: l) ∧
      (∀ y ∈ e :: l, y ∈ A) ∧ C ⊆ A ∧ G.IsPeripheralCircle C ∧ ∀ y ∈ e :: l, y ∈ C := by
    intro e he
    obtain ⟨l, hw, hr, hl⟩ := Surface.FatGraph.exists_loop_of_mem_core he
    have hlA : ∀ y ∈ e :: l, y ∈ A := fun y hy => (Surface.FatGraph.core_subset _ (hl y hy)).1
    have hr' := List.isChain_append.1 hr
    obtain ⟨C, hC, hCP, hlC⟩ := hA.2 e e _ (List.cons_ne_nil e l) hlA hw hr'.1
      (Or.inl ⟨SameVertex.refl G e, hr'.2.2 _ (List.getLast?_eq_some_getLast _) _ rfl⟩)
    exact ⟨l, C, hw, hr'.1, hlA, hC, hCP, hlC⟩
  rcases (G.core (part A x)).eq_empty_or_nonempty with h0 | ⟨e, he⟩
  · refine Or.inl ⟨h0, fun a b l l' hl hlA hl' hlA' ha hb => ?_⟩
    obtain ⟨m, hm, hmr, hmA⟩ := exists_isReduced hA.1 hl hlA hl' hlA'
    rcases eq_or_ne m [] with rfl | hne
    · exact hm
    · obtain ⟨C, -, ⟨c, -, hCm, -⟩, hlC⟩ :=
        hA.2 a b m hne hmA hm hmr (Or.inr ⟨Or.inl ha, Or.inl hb⟩)
      exact absurd ((hm.sameVertex_head hne).mem_marked.1 ha) (hCm _ (hlC _ (List.head_mem hne)))
  · obtain ⟨l, C, hw, hr, hlA, hC, ⟨c, hc⟩, hlC⟩ := hloop e he
    have hc : G.IsCircleGenerator C c := hc
    have heC : e ∈ C := hlC e List.mem_cons_self
    obtain ⟨heA, le, hle, hleA⟩ := Surface.FatGraph.core_subset _ he
    have hne : ∀ n, G.next (G.next^[n] c) ≠ G.τ (G.next^[n] c) := by
      refine (next_ne_or_exists hc).resolve_right ?_
      rintro ⟨y, -, hy, hy', hC'⟩
      exact notMem_core_of_eq_or_eq hy hy' (hC' e heC) he
    refine Or.inr ⟨fun a l hl hlA ha => ?_, c, hc.2.2, ?_⟩
    · obtain ⟨m, hm, hmr, hmA⟩ := exists_isReduced hA.1 hl hlA hle hleA
      obtain ⟨⟨d, hd, had⟩, -⟩ := mem_circle hA hC hc hne (Or.inl ha) hm hmr hmA
        ⟨e, heC, SameVertex.refl G e⟩
      exact hc.2.1 d hd (had.mem_marked.1 ha)
    · refine Set.Subset.antisymm (fun f hf => (hc.1 f).1 ?_) fun f hf => ?_
      · obtain ⟨lf, D, hwf, hrf, hlfA, hD, hDP, hlfD⟩ := hloop f hf
        obtain ⟨-, l', hl', hlA'⟩ := Surface.FatGraph.core_subset _ hf
        have hs : G.IsSpecial A f :=
          Or.inr ⟨D, hD, hDP, f, hlfD f List.mem_cons_self, SameVertex.refl G f⟩
        obtain ⟨m, hm, hmr, hmA⟩ := exists_isReduced hA.1 hl' hlA' hle hleA
        obtain ⟨hfC, -⟩ := mem_circle hA hC hc hne hs hm hmr hmA ⟨e, heC, SameVertex.refl G e⟩
        exact (mem_circle hA hC hc hne hs hwf hrf hlfA hfC).2 f List.mem_cons_self
      · obtain ⟨k, hk⟩ : ∃ k, G.next^[k] c ∈ part A x := by
          obtain ⟨k, h | h⟩ := (hc.1 e).1 heC
          · exact ⟨k, h ▸ Surface.FatGraph.core_subset _ he⟩
          · refine ⟨k, ?_⟩
            have := isSubgraph_part hA.1 x e (Surface.FatGraph.core_subset _ he)
            rwa [h, G.τ_τ] at this
        have hcore := Surface.FatGraph.iterate_next_mem_core
          (iterate_next_mem_part (fun n => hC (hc.iterate_mem n)) hk) hne
        obtain ⟨n, rfl | rfl⟩ := hf
        exacts [hcore n, Surface.FatGraph.τ_mem_core (isSubgraph_part hA.1 x) (hcore n)]

/-- A special vertex of a component is marked, or it is a vertex of the core, or it is an end of an
isolated edge that counts as a circle. -/
theorem marked_or_core_or_edge (hw : G.IsWalk x l u) (hlA : ∀ y ∈ l, y ∈ A)
    (hu : G.IsSpecial A u) :
    u ∈ G.marked ∨ (∃ z ∈ G.core (part A x), G.SameVertex z u) ∨
      ∃ C ⊆ A, G.IsPeripheralCircle C ∧ ∃ y ∈ C, G.τ y ∈ C ∧ G.σ y = y ∧ G.σ (G.τ y) = G.τ y ∧
        (u = y ∨ u = G.τ y) := by
  refine hu.imp_right ?_
  rintro ⟨C, hC, ⟨c, hc⟩, d, hd, hud⟩
  have hc : G.IsCircleGenerator C c := hc
  rcases next_ne_or_exists hc with hne | ⟨y, hy, h₁, h₂, h₃⟩
  · refine Or.inl ?_
    obtain ⟨n, hn⟩ : ∃ n, G.SameVertex d (G.next^[n] c) := by
      obtain ⟨n, rfl | rfl⟩ := (hc.1 d).1 hd
      · exact ⟨n, SameVertex.refl G _⟩
      · exact ⟨n + 1, Function.iterate_succ_apply' G.next n c ▸
          Surface.FatGraph.sameVertex_τ_next _⟩
    refine ⟨_, Surface.FatGraph.iterate_next_mem_core (iterate_next_mem_part (m := n)
      (fun n => hC (hc.iterate_mem n))
      ⟨hC (hc.iterate_mem n), l, hw.congr_end (hud.trans hn), hlA⟩) hne n, (hud.trans hn).symm⟩
  · refine Or.inr ⟨C, hC, ⟨c, hc⟩, y, hy, hc.τ_mem hy, h₁, h₂, ?_⟩
    rcases h₃ d hd with rfl | rfl
    exacts [Or.inl (eq_of_sameVertex hud.symm h₁), Or.inr (eq_of_sameVertex hud.symm h₂)]

/-- A subgraph with such components can be collapsed. -/
theorem isCollapsible_of_isTreeOrCircle (hA : G.IsSubgraph A) (h : ∀ x, IsTreeOrCircle A x) :
    G.IsCollapsible A := by
  refine ⟨hA, fun u v l hl hlA hw hr hc => ?_⟩
  have hu0 : G.IsWalk u [] u := SameVertex.refl G u
  have hlB := mem_part_of_isWalk hu0 (by simp) hw hlA
  have hB := isSubgraph_part hA u
  have hclosed : ∀ (w : G.Dart) (m : List G.Dart) (hm : m ≠ []), G.IsWalk w m w → G.IsReduced m →
      m.head hm ≠ G.τ (m.getLast hm) → (∀ y ∈ m, y ∈ l) → ∀ y ∈ m, y ∈ G.core (part A u) := by
    refine fun w m hm hmw hmr hme hml y hy => ⟨w, m, hmw, List.isChain_append.2 ⟨hmr, hmr,
      fun a ha b hb => ?_⟩, fun z hz => hlB z (hml z hz), hy⟩
    rw [List.getLast?_eq_some_getLast hm, Option.mem_some_iff] at ha
    rw [List.head?_eq_some_head hm, Option.mem_some_iff] at hb
    exact ha ▸ hb ▸ hme
  -- an isolated edge contains the whole path
  have hedge : ∀ C ⊆ A, G.IsPeripheralCircle C → ∀ y ∈ C, G.τ y ∈ C → G.σ y = y →
      G.σ (G.τ y) = G.τ y → (u = y ∨ u = G.τ y) →
      ∃ C, C ⊆ A ∧ G.IsPeripheralCircle C ∧ ∀ e ∈ l, e ∈ C := by
    refine fun C hC hCP y hy hy' h₁ h₂ hu => ⟨C, hC, hCP, fun e he => ?_⟩
    rcases (eq_or_eq_of_isWalk h₁ h₂ hu hw).1 e he with rfl | rfl
    exacts [hy, hy']
  have hend : ∀ y, G.σ y = y → G.σ (G.τ y) = G.τ y → (v = y ∨ v = G.τ y) → u = y ∨ u = G.τ y :=
    fun y h₁ h₂ hv => (eq_or_eq_of_isWalk h₁ h₂ hv hw.revWalk).2
  rcases h u with ⟨h0, hm⟩ | ⟨hm, c, hinj, hcore⟩
  · have hno : ∀ e, e ∉ G.core (part A u) := fun e he => (h0 ▸ he : e ∈ (∅ : Set G.Dart))
    rcases hc with ⟨huv, hne⟩ | ⟨hu, hv⟩
    · exact absurd (hclosed u l hl (hw.congr_end huv.symm) hr hne (fun _ => id) _
        (List.head_mem hl)) (hno _)
    · rcases marked_or_core_or_edge hu0 (by simp) hu with
        hu | ⟨z, hz, -⟩ | ⟨C, hC, hCP, y, hy, hy', h₁, h₂, h₃⟩
      · rcases marked_or_core_or_edge hw hlA hv with
          hv | ⟨z, hz, -⟩ | ⟨C, hC, hCP, y, hy, hy', h₁, h₂, h₃⟩
        · obtain ⟨w, m, hm0, hmw, hmr, hme, hml⟩ := Surface.FatGraph.exists_cyclicallyReduced hl hw
            (hm u v [] l hu0 (by simp) hw hlA hu hv) hr
          exact absurd (hclosed w m hm0 hmw hmr hme hml _ (List.head_mem hm0)) (hno _)
        · exact absurd hz (hno z)
        · exact hedge C hC hCP y hy hy' h₁ h₂ (hend y h₁ h₂ h₃)
      · exact absurd hz (hno z)
      · exact hedge C hC hCP y hy hy' h₁ h₂ h₃
  · suffices ∀ e ∈ l, e ∈ G.core (part A u) from
      ⟨G.core (part A u), fun e he => (Surface.FatGraph.core_subset _ he).1,
        ⟨c, fun d => hcore ▸ Iff.rfl, fun d hd =>
          let ⟨_, l, hl, hlA⟩ := Surface.FatGraph.core_subset _ hd
          hm d l hl hlA, hinj⟩, this⟩
    have hcmem : c ∈ G.core (part A u) := hcore ▸ ⟨0, Or.inl rfl⟩
    obtain ⟨-, lc, hlc, -⟩ := Surface.FatGraph.core_subset _ hcmem
    have hno : ∀ y, G.σ y = y → G.σ (G.τ y) = G.τ y → ¬ (u = y ∨ u = G.τ y) := fun y h₁ h₂ h₃ =>
      notMem_core_of_eq_or_eq h₁ h₂ (eq_or_eq_of_isWalk h₁ h₂ h₃ hlc).2 hcmem
    rcases hc with ⟨huv, hne⟩ | ⟨hu, hv⟩
    · exact hclosed u l hl (hw.congr_end huv.symm) hr hne fun _ => id
    · rcases marked_or_core_or_edge hu0 (by simp) hu with
        hu | ⟨a, ha, hau⟩ | ⟨-, -, -, y, -, -, h₁, h₂, h₃⟩
      · exact absurd hu (hm u [] hu0 (by simp))
      · rcases marked_or_core_or_edge hw hlA hv with
          hv | ⟨b, hb, hbv⟩ | ⟨-, -, -, y, -, -, h₁, h₂, h₃⟩
        · exact absurd hv (hm v l hw hlA)
        · exact Surface.FatGraph.mem_core_of_isWalk hB hw hr hlB ha hau hb hbv
        · exact absurd (hend y h₁ h₂ h₃) (hno y h₁ h₂)
      · exact absurd h₃ (hno y h₁ h₂)

/-- The official fat graph names the oriented edges after the darts at their ends, so its edge paths
are those of the graph with the reversed darts. -/
theorem isEdgePath_toFatGraph_iff {x y : Quotient (SameCycle.setoid G.σ)} {p : List G.Dart} :
    Graph.IsEdgePath (toFatGraph G).toLinkGraph x p y ↔
      Graph.IsEdgePath (graph G) x (p.map G.τ) y := by
  induction p generalizing x with
  | nil => rfl
  | cons a p ih =>
    refine and_congr ?_ (ih.trans ?_)
    · rw [FatGraphMap.source_graph]
      rfl
    · rw [show (graph G).target (G.τ a) = (toFatGraph G).target a from
        congrArg (Quotient.mk _) (G.τ_τ a)]

/-- Sets of whole edges contain an edge path and the path of the reversed darts. -/
theorem forall_mem_map_τ (hA : G.IsSubgraph A) {p : List G.Dart} :
    (∀ e ∈ p.map G.τ, e ∈ A) ↔ ∀ e ∈ p, e ∈ A := by
  rw [List.forall_mem_map]
  exact forall₂_congr fun e _ => ⟨fun h => G.τ_τ e ▸ hA _ h, hA e⟩

/-- The reversed darts of a list, reversed again. -/
theorem map_τ_map_τ (p : List G.Dart) : (p.map G.τ).map G.τ = p := by
  simp [Function.comp_def, G.τ_τ]

/-- The components of a subgraph in the official fat graph. -/
theorem mk_mem_component_toFatGraph (hA : G.IsSubgraph A) :
    Quotient.mk _ v ∈ FatGraphMoves.component (toFatGraph G).toLinkGraph A (Quotient.mk _ u) ↔
      ∃ l, G.IsWalk u l v ∧ ∀ e ∈ l, e ∈ A := by
  constructor
  · rintro ⟨p, hp, hpA⟩
    exact ⟨_, isEdgePath_iff.1 (isEdgePath_toFatGraph_iff.1 hp), (forall_mem_map_τ hA).2 hpA⟩
  · rintro ⟨l, hl, hlA⟩
    refine ⟨l.map G.τ, isEdgePath_toFatGraph_iff.2 ?_, (forall_mem_map_τ hA).2 hlA⟩
    rw [map_τ_map_τ]
    exact isEdgePath_iff.2 hl

/-- The core of a subgraph in the official fat graph. -/
theorem core_toFatGraph (hB : G.IsSubgraph B) :
    Graph.core (toFatGraph G).toLinkGraph B = G.core B := by
  have key : ∀ p : List G.Dart, Graph.IsCyclicallyReduced (toFatGraph G).toLinkGraph p ↔
      Graph.IsCyclicallyReduced (graph G) (p.map G.τ) := fun p => by
    refine and_congr (exists_congr fun _ => isEdgePath_toFatGraph_iff) (and_congr ?_ ?_)
    · refine Iff.trans ?_ (List.isChain_map _).symm
      exact List.IsChain.iff fun {a b} =>
        not_congr (Function.Involutive.injective G.τ_τ).eq_iff.symm
    · simp only [List.head?_map, List.getLast?_map, Option.mem_def, Option.map_eq_some_iff,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      refine forall₄_congr fun a _ b _ => not_congr ?_
      exact (Function.Involutive.injective G.τ_τ).eq_iff.symm
  have hmap : ∀ e ∈ G.core B, e ∈ Graph.core (toFatGraph G).toLinkGraph B := fun e he => by
    obtain ⟨p, hp, hpB, he⟩ := (core_eq B).symm.subset (Surface.FatGraph.τ_mem_core hB he)
    exact ⟨p.map G.τ, (key _).2 ((map_τ_map_τ p).symm ▸ hp), (forall_mem_map_τ hB).2 hpB,
      List.mem_map.2 ⟨_, he, G.τ_τ e⟩⟩
  refine Set.Subset.antisymm ?_ hmap
  rintro e ⟨p, hp, hpB, he⟩
  have := Surface.FatGraph.τ_mem_core hB ((core_eq B).subset
    ⟨p.map G.τ, (key p).1 hp, (forall_mem_map_τ hB).2 hpB, List.mem_map.2 ⟨e, he, rfl⟩⟩)
  rwa [G.τ_τ] at this

/-- The face of the official fat graph on one side of a dart. -/
theorem faceOf_eq_iff (c e : G.Dart) :
    Published2.FatGraph.faceOf (toFatGraph G) e =
        Published2.FatGraph.faceOf (toFatGraph G) (G.τ c) ↔
      ∃ n : ℕ, e = G.τ (G.next^[n] c) := by
  have h := sameFace_iff G c (G.τ e)
  rw [show (toFatGraph G).reverse (G.τ e) = e from G.τ_τ e] at h
  refine eq_comm.trans (h.symm.trans (exists_congr fun n => ?_))
  exact ⟨fun k => by rw [k, G.τ_τ], fun k => by rw [k, G.τ_τ]⟩

/-- The boundary of a face passes no vertex twice. -/
theorem injOn_target_iff (c : G.Dart) :
    Set.InjOn (toFatGraph G).target {e | Published2.FatGraph.faceOf (toFatGraph G) e =
      Published2.FatGraph.faceOf (toFatGraph G) (G.τ c)} ↔
      ∀ m n : ℕ, G.SameVertex (G.next^[m] c) (G.next^[n] c) → G.next^[m] c = G.next^[n] c := by
  have hv : ∀ n, G.SameVertex (G.τ (G.next^[n] c)) (G.next^[n + 1] c) := fun n => by
    rw [Function.iterate_succ_apply']
    exact Surface.FatGraph.sameVertex_τ_next _
  constructor
  · intro h m n hmn
    obtain ⟨q, hq, hper⟩ := G.next_injective.mem_periodicPts c
    have hs : ∀ k, G.next^[k + q - 1 + 1] c = G.next^[k] c := fun k => by
      rw [Nat.sub_add_cancel (by omega), Function.iterate_add_apply, hper.eq]
    have := h ((faceOf_eq_iff c _).2 ⟨m + q - 1, rfl⟩) ((faceOf_eq_iff c _).2 ⟨n + q - 1, rfl⟩)
      (Quotient.sound ((hv _).trans (((hs m).symm ▸ (hs n).symm ▸ hmn : G.SameVertex
        (G.next^[m + q - 1 + 1] c) (G.next^[n + q - 1 + 1] c)).trans (hv _).symm)))
    rw [← hs m, ← hs n, Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.Involutive.injective G.τ_τ this]
  · intro h a ha b hb hab
    obtain ⟨m, rfl⟩ := (faceOf_eq_iff c a).1 ha
    obtain ⟨n, rfl⟩ := (faceOf_eq_iff c b).1 hb
    have := h _ _ ((hv m).symm.trans ((Quotient.exact hab : G.SameVertex _ _).trans (hv n)))
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at this
    rw [G.next_injective this]

/-- **The subgraphs that can be collapsed agree**, for every set of darts of every fat graph. -/
theorem isCollapsible_iff :
    FatGraphMoves.IsCollapsible (toFatGraph G) (markedVertices G) A ↔ G.IsCollapsible A := by
  suffices key : G.IsSubgraph A → ∀ u, IsTreeOrCircle A u ↔
      (Graph.core (toFatGraph G).toLinkGraph {e ∈ A | (toFatGraph G).source e ∈
          FatGraphMoves.component (toFatGraph G).toLinkGraph A (Quotient.mk _ u)} = ∅ ∧
        (FatGraphMoves.component (toFatGraph G).toLinkGraph A (Quotient.mk _ u) ∩
          markedVertices G).Subsingleton) ∨
      (FatGraphMoves.component (toFatGraph G).toLinkGraph A (Quotient.mk _ u) ∩
          markedVertices G = ∅ ∧ ∃ i,
        Set.InjOn (toFatGraph G).target {e | Published2.FatGraph.faceOf (toFatGraph G) e =
          Published2.FatGraph.faceOf (toFatGraph G) i} ∧
        Graph.core (toFatGraph G).toLinkGraph {e ∈ A | (toFatGraph G).source e ∈
          FatGraphMoves.component (toFatGraph G).toLinkGraph A (Quotient.mk _ u)} =
          {e | Published2.FatGraph.faceOf (toFatGraph G) e =
              Published2.FatGraph.faceOf (toFatGraph G) i ∨
            Published2.FatGraph.faceOf (toFatGraph G) ((toFatGraph G).reverse e) =
              Published2.FatGraph.faceOf (toFatGraph G) i}) by
    constructor
    · exact fun h => isCollapsible_of_isTreeOrCircle h.isSubgraph fun u =>
        (key h.isSubgraph u).2 (h.tree_or_circle _)
    · refine fun h => ⟨h.1, fun x => ?_⟩
      obtain ⟨u, rfl⟩ := Quotient.mk_surjective x
      exact (key h.1 u).1 (isTreeOrCircle_of_isCollapsible h u)
  intro hA u
  have hpart : {e ∈ A | (toFatGraph G).source e ∈
      FatGraphMoves.component (toFatGraph G).toLinkGraph A (Quotient.mk _ u)} = part A u := by
    refine Set.ext fun e => and_congr_right fun he => ?_
    refine (mk_mem_component_toFatGraph (v := G.τ e) hA).trans ?_
    constructor
    · rintro ⟨l, hl, hlA⟩
      refine ⟨l ++ [G.τ e], hl.append ((Surface.FatGraph.isWalk_singleton _).congr_end ?_),
        List.forall_mem_append.2 ⟨hlA, by simpa using hA e he⟩⟩
      rw [G.τ_τ]
    · rintro ⟨l, hl, hlA⟩
      exact ⟨l ++ [e], hl.append (Surface.FatGraph.isWalk_singleton _),
        List.forall_mem_append.2 ⟨hlA, by simpa using he⟩⟩
  rw [hpart, core_toFatGraph (isSubgraph_part hA u)]
  refine or_congr (and_congr_right' ?_) (and_congr ?_ ?_)
  · constructor
    · rintro h y ⟨hy, hym⟩ z ⟨hz, hzm⟩
      obtain ⟨a, rfl⟩ := Quotient.mk_surjective y
      obtain ⟨b, rfl⟩ := Quotient.mk_surjective z
      obtain ⟨l, hl, hlA⟩ := (mk_mem_component_toFatGraph hA).1 hy
      obtain ⟨l', hl', hlA'⟩ := (mk_mem_component_toFatGraph hA).1 hz
      exact Quotient.sound (h a b l l' hl hlA hl' hlA' (mk_mem_markedVertices.1 hym)
        (mk_mem_markedVertices.1 hzm))
    · exact fun h a b l l' hl hlA hl' hlA' ha hb => Quotient.exact
        (h ⟨(mk_mem_component_toFatGraph hA).2 ⟨l, hl, hlA⟩, mk_mem_markedVertices.2 ha⟩
          ⟨(mk_mem_component_toFatGraph hA).2 ⟨l', hl', hlA'⟩, mk_mem_markedVertices.2 hb⟩)
  · rw [Set.eq_empty_iff_forall_notMem]
    constructor
    · rintro h y ⟨hy, hym⟩
      obtain ⟨a, rfl⟩ := Quotient.mk_surjective y
      obtain ⟨l, hl, hlA⟩ := (mk_mem_component_toFatGraph hA).1 hy
      exact h a l hl hlA (mk_mem_markedVertices.1 hym)
    · exact fun h a l hl hlA ha => h _
        ⟨(mk_mem_component_toFatGraph hA).2 ⟨l, hl, hlA⟩, mk_mem_markedVertices.2 ha⟩
  · refine Iff.trans ?_ (Function.Involutive.surjective G.τ_τ).exists.symm
    refine exists_congr fun c => and_congr (injOn_target_iff c).symm ?_
    have hτ : ∀ e n, e = G.next^[n] c ↔ G.τ e = G.τ (G.next^[n] c) := fun e n =>
      (Function.Involutive.injective G.τ_τ).eq_iff.symm
    rw [show {d | ∃ n : ℕ, d = G.next^[n] c ∨ d = G.τ (G.next^[n] c)} = _ from Set.ext fun e =>
      exists_or.trans (or_comm.trans (or_congr (faceOf_eq_iff c e).symm
        ((exists_congr (hτ e)).trans (faceOf_eq_iff c (G.τ e)).symm)))]
    rfl

end Published2.Links.FatGraph
