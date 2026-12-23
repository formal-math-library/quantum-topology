import Canon.Lemmas.Links2.Proofs.FatGraph.Subgraph
import Canon.Lemmas.Surface.FatGraph.CollapsibleCount

/-!
# Heights on the forests of a fat graph

In the proofs a forest in a fat graph is given by a height on the vertices: every edge of the forest
joins two vertices of different heights, and from every vertex at most one edge of the forest
climbs.  Every forest has such a height, the distance from the roots of its trees counted downwards.

## Main results

* `Published2.Links.FatGraph.IsHeight`: these functions.
* `Published2.Links.FatGraph.isContractible_of_isHeight`,
  `Published2.Links.FatGraph.exists_isHeight`: the subgraphs with a height are the forests.
-/

namespace Published2.Links.FatGraph

open Surface.FatGraph (SameVertex)

variable {G : Surface.FatGraph} {A : Set G.Dart} {φ : G.Dart → ℕ} {u v : G.Dart} {l : List G.Dart}

/-- The function `φ` of the vertices makes the edges in `A` a forest: each of them climbs or
descends, and from a vertex at most one of them climbs. -/
structure IsHeight (A : Set G.Dart) (φ : G.Dart → ℕ) : Prop where
  eq : ∀ {c d}, G.SameVertex c d → φ c = φ d
  ne : ∀ d ∈ A, φ d ≠ φ (G.τ d)
  unique : ∀ c ∈ A, ∀ d ∈ A, G.SameVertex c d → φ c < φ (G.τ c) → φ d < φ (G.τ d) → c = d

/-- A path without backtracks that starts downwards ends below its start. -/
theorem IsHeight.lt_of_isWalk (hφ : IsHeight A φ) {a : G.Dart} (hl : ∀ e ∈ a :: l, e ∈ A)
    (hτ : G.IsSubgraph A) (hw : G.IsWalk u (a :: l) v) (hr : G.IsReduced (a :: l))
    (ha : φ (G.τ a) < φ a) : φ v < φ u := by
  induction l generalizing u a with
  | nil => rwa [hφ.eq hw.1, ← hφ.eq (hw.2 : G.SameVertex _ _)]
  | cons b l ih =>
    have hb := hl b (by simp)
    refine (ih (fun e he => hl e (.tail _ he)) hw.2 hr.tail
      (lt_of_le_of_ne ?_ (hφ.ne b hb).symm)).trans ?_
    · by_contra h
      refine (List.isChain_cons_cons.1 hr).1 (hφ.unique b hb _ (hτ a (hl a (by simp))) hw.2.1.symm
        (not_le.1 h) (by rwa [G.τ_τ]))
    · rwa [hφ.eq hw.1]

/-- Edges with a height form a forest. -/
theorem isContractible_of_isHeight (hφ : IsHeight A φ) (hτ : G.IsSubgraph A) (hG : G.marked = ∅) :
    G.IsContractible A := by
  refine ⟨hτ, fun u v l hl hlA hw hr => ⟨fun huv => ?_, fun h => by simp [hG] at h⟩⟩
  obtain ⟨x, m, hm, hmw, hmr, hne, hml⟩ := Surface.FatGraph.exists_cyclicallyReduced hl hw huv hr
  have hmA : ∀ e ∈ m, e ∈ A := fun e he => hlA e (hml e he)
  have key : ∀ a p q, p = a :: q → (∀ e ∈ p, e ∈ A) → G.IsWalk x p x → G.IsReduced p →
      G.SameVertex x a ∧ a ∈ A ∧ φ a < φ (G.τ a) := by
    rintro a _ q rfl h hw hr
    exact ⟨hw.1, h a (by simp), (hφ.ne a (h a (by simp))).lt_or_gt.resolve_right
      fun h' => lt_irrefl _ (hφ.lt_of_isWalk h hτ hw hr h')⟩
  obtain ⟨h₁, h₂, h₃⟩ := key _ m _ (List.cons_head_tail hm).symm hmA hmw hmr
  have hrev : G.revWalk m = G.τ (m.getLast hm) :: G.revWalk m.dropLast := by
    conv_lhs => rw [← List.dropLast_append_getLast hm, Surface.FatGraph.revWalk_append]
    rfl
  have hmA' : ∀ e ∈ G.revWalk m, e ∈ A := fun e he => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
    exact hτ y (hmA y (List.mem_reverse.1 hy))
  obtain ⟨h₄, h₅, h₆⟩ := key _ _ _ hrev hmA' hmw.revWalk hmr.revWalk
  exact hne (hφ.unique _ h₂ _ h₅ (h₁.symm.trans h₄) h₃ h₆)

/-- In a forest there is only one path without backtracks between two vertices. -/
theorem eq_of_isReduced (hA : G.IsContractible A) {p q : List G.Dart} (hp : G.IsWalk u p v)
    (hq : G.IsWalk u q v) (hpA : ∀ e ∈ p, e ∈ A) (hqA : ∀ e ∈ q, e ∈ A) (hpr : G.IsReduced p)
    (hqr : G.IsReduced q) : p = q := by
  have h : G.reduce (G.revWalk p ++ q) = [] := by
    by_contra h
    refine (hA.2 v v _ h (fun e he => ?_) (hp.revWalk.append hq).reduce
      (Surface.FatGraph.isReduced_reduce _)).1 (SameVertex.refl G v)
    rcases List.mem_append.1 (Surface.FatGraph.mem_of_mem_reduce he) with he | he
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
      exact hA.1 _ (hpA y (List.mem_reverse.1 hy))
    · exact hqA e he
  have h' := (Surface.FatGraph.PathEquiv.refl p).append
    ((Surface.FatGraph.pathEquiv_iff (l' := [])).2 h)
  rw [List.append_nil, ← List.append_assoc] at h'
  refine (h'.symm.trans ?_).eq_of_isReduced hpr hqr
  simpa using (Surface.FatGraph.pathEquiv_self_revWalk p).append (.refl q)

/-- The vertices of two darts are joined by a path of darts in `A`. -/
def IsJoined (A : Set G.Dart) (u v : G.Dart) : Prop :=
  ∃ l, G.IsWalk u l v ∧ ∀ e ∈ l, e ∈ A

theorem IsJoined.symm (hA : G.IsSubgraph A) (h : IsJoined A u v) : IsJoined A v u :=
  let ⟨_, hl, hlA⟩ := h
  ⟨_, hl.revWalk, fun e he => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
    exact hA _ (hlA y (List.mem_reverse.1 hy))⟩

theorem IsJoined.trans {x : G.Dart} (h : IsJoined A u v) (h' : IsJoined A v x) : IsJoined A u x :=
  let ⟨_, hl, hlA⟩ := h
  let ⟨_, hm, hmA⟩ := h'
  ⟨_, hl.append hm, List.forall_mem_append.2 ⟨hlA, hmA⟩⟩

/-- In a forest every vertex has a path to a root, and of the paths of two neighbours one is the
other with the edge between them in front. -/
theorem exists_rootPath (hA : G.IsContractible A) : ∃ P : G.Dart → List G.Dart,
    (∀ c d, G.SameVertex c d → P c = P d) ∧
      ∀ d ∈ A, P d = d :: P (G.τ d) ∨ P (G.τ d) = G.τ d :: P d := by
  let s : Setoid G.Dart :=
    ⟨IsJoined A, fun u => ⟨[], SameVertex.refl G u, by simp⟩, .symm hA.1, .trans⟩
  let r (u : G.Dart) : G.Dart := (Quotient.mk s u).out
  have hr {u v l} (h : G.IsWalk u l v) (hl : ∀ e ∈ l, e ∈ A) : r u = r v :=
    congrArg Quotient.out (Quotient.sound (s := s) ⟨l, h, hl⟩)
  have hex (u) : ∃ l, G.IsWalk u l (r u) ∧ G.IsReduced l ∧ ∀ e ∈ l, e ∈ A := by
    obtain ⟨l, hl, hlA⟩ := Quotient.exact (s := s) (Quotient.out_eq (Quotient.mk s u)).symm
    exact ⟨_, hl.reduce, Surface.FatGraph.isReduced_reduce _, fun e he =>
      hlA e (Surface.FatGraph.mem_of_mem_reduce he)⟩
  choose P hPw hPr hPA using hex
  refine ⟨P, fun c d h => eq_of_isReduced hA ((hPw c).congr_start h.symm)
      (hr (l := []) h (by simp) ▸ hPw d) (hPA c) (hPA d) (hPr c) (hPr d), fun d hd => ?_⟩
  have hroot : r d = r (G.τ d) := hr (Surface.FatGraph.isWalk_singleton d) (by simpa using hd)
  have hw := hPw d
  have hPr' := hPr d
  have hPA' := hPA d
  by_cases h : (P d).head? = some d
  · obtain ⟨p, hp⟩ := List.head?_eq_some_iff.1 h
    rw [hp] at hw hPr' hPA' ⊢
    exact .inl (congrArg _ (eq_of_isReduced hA (hroot ▸ hw.2) (hPw _)
      (fun e he => hPA' e (.tail _ he)) (hPA _) hPr'.tail (hPr _)))
  · refine .inr (eq_of_isReduced hA (hPw _) ⟨SameVertex.refl G _, ?_⟩ (hPA _)
      (List.forall_mem_cons.2 ⟨hA.1 d hd, hPA'⟩) (hPr _)
      (List.isChain_cons.2 ⟨fun a ha he => ?_, hPr'⟩))
    · rw [G.τ_τ, ← hroot]
      exact hw
    · rw [he, G.τ_τ] at ha
      exact h ha

/-- Every forest has a height. -/
theorem exists_isHeight (hA : G.IsContractible A) : ∃ φ, IsHeight A φ := by
  obtain ⟨P, heq, hcase⟩ := exists_rootPath hA
  have hN c : (P c).length ≤ Finset.univ.sup fun c => (P c).length :=
    Finset.le_sup (f := fun c => (P c).length) (Finset.mem_univ c)
  refine ⟨fun u => (Finset.univ.sup fun c => (P c).length) - (P u).length,
    fun h => by rw [heq _ _ h], fun d hd => ?_, fun c hc d hd h h₁ h₂ => ?_⟩
  · have := hN d
    have := hN (G.τ d)
    rcases hcase d hd with h | h <;> have := congrArg List.length h <;>
      rw [List.length_cons] at this <;> omega
  · have key : ∀ c ∈ A, (Finset.univ.sup fun c => (P c).length) - (P c).length <
        (Finset.univ.sup fun c => (P c).length) - (P (G.τ c)).length → (P c).head? = some c :=
      fun c hc hlt => by
        rcases hcase c hc with h | h
        · rw [h]
          rfl
        · have := congrArg List.length h
          rw [List.length_cons] at this
          omega
    exact Option.some_injective _ ((key c hc h₁).symm.trans
      ((congrArg List.head? (heq _ _ h)).trans (key d hd h₂)))

/-- A boundary cycle that stays in a forest runs along each of its edges in both directions. -/
theorem exists_iterate_next_eq_τ (hA : G.IsContractible A) {e : G.Dart}
    (he : ∀ n, G.next^[n] e ∈ A) : ∃ n, G.next^[n] e = G.τ e := by
  classical
  obtain ⟨P, heq, hcase⟩ := exists_rootPath hA
  obtain ⟨q, hq, hper⟩ := G.next_injective.mem_periodicPts e
  by_contra! hne
  let f (u : G.Dart) : ℤ := (P u).count e - (P u).count (G.τ e)
  have hf : ∀ c ∈ A, c ≠ G.τ e → f c - f (G.τ c) = if c = e then 1 else 0 := fun c hc hce => by
    have h₁ : G.τ c ≠ e := fun h => hce (by rw [← h, G.τ_τ])
    have h₂ : G.τ c = G.τ e ↔ c = e := (Function.Involutive.injective G.τ_τ).eq_iff
    rcases hcase c hc with h | h <;> simp only [f, h, List.count_cons, beq_iff_eq, hce, h₁, h₂] <;>
      push_cast <;> ring
  have hsum := Finset.sum_range_sub' (fun n => f (G.next^[n] e)) q
  rw [hper.eq, Function.iterate_zero_apply, sub_self, Finset.sum_congr rfl fun i _ => by
    rw [Function.iterate_succ_apply', show f (G.next (G.next^[i] e)) = f (G.τ (G.next^[i] e)) by
      simp only [f, heq _ _ (Surface.FatGraph.sameVertex_τ_next (G.next^[i] e))],
      hf _ (he i) (hne i)]] at hsum
  exact absurd hsum (Finset.sum_pos' (fun i _ => by split_ifs <;> simp)
    ⟨0, Finset.mem_range.2 hq, by simp⟩).ne'

end Published2.Links.FatGraph
