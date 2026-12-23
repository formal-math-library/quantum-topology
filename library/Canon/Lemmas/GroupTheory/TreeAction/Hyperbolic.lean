/-
Elements without fixed vertices, and free splittings from them.
-/
import Canon.Lemmas.GroupTheory.TreeAction.Collapse
import Canon.Lemmas.GroupTheory.TreeAction.OneEdgeOrbit
import Canon.Lemmas.GroupTheory.TreeSpelling.Freeness
import Canon.Lemmas.GroupTheory.TreeSpelling.FreeTreeGraph
import Canon.Lemmas.GroupTheory.TreeSpelling.SimpleGraphTree

/-!
# Free splittings from trees with free edges

When a group acts freely on the edges of a tree and each of its elements fixes a vertex, the
elements fix a common vertex, since two with different fixed vertices have a product with none.
An element without fixed vertex moves each vertex across a translate of an edge of its axis, so
the group, if it fixes no vertex, has none fixed after all other orbits of edges are collapsed,
and is a free product of two nontrivial groups.

## Main results

* `TreeSpelling.FreeTree.exists_forall_smul_ne`: an element without fixed vertex.
* `TreeSpelling.FreeTree.exists_mem_path_smul`: it crosses translates of each edge of its axis.
* `TreeAction.IsFreeOnEdges.exists_forall_smul_eq_of_indecomposable`: a group that is neither
  cyclic nor a free product fixes a vertex.

This file contains lemmas and auxiliary definitions only.
-/

open MulAction SimpleGraph Monoid NormalSurfaces.Haken

universe u v

namespace TreeSpelling.FreeTree

variable {G E V : Type*} [Group G] [MulAction G E] [MulAction G V] {T : FreeTree G E V}

/-- A nontrivial element fixes at most one vertex. -/
theorem eq_of_smul_eq (T : FreeTree G E V) {g : G} (hg : g ≠ 1) {x y : V} (hx : g • x = x)
    (hy : g • y = y) :
    x = y := by
  by_contra hne
  have h := path_smul (T := T) g x y
  rw [hx, hy] at h
  obtain ⟨s, l, hs⟩ := List.exists_cons_of_ne_nil (path_ne_nil (T := T) hne)
  rw [hs, List.map_cons, List.cons.injEq] at h
  exact hg (T.free g s.1 (congrArg Prod.fst h.1).symm)

/-- The path from a vertex to its image by an element fixing another passes through that one,
at the middle. -/
theorem path_smul_eq_append {g : G} (hg : g ≠ 1) {q z : V} (hq : g • q = q) :
    T.path z (g • z) = T.path z q ++ (T.path z q).reverse.map (flipDart ∘ moveDart g) := by
  rcases eq_or_ne z q with rfl | hne
  · simp [hq, path_self]
  refine (eq_path ((T.path_walk z q).append ?_) ?_).symm
  · have h := isEdgeWalk_reverse (isEdgeWalk_moveDart g (T.path_walk z q))
    rw [hq] at h
    simpa [List.map_reverse] using h
  · obtain ⟨l, t, hl⟩ : ∃ l t, T.path z q = l ++ [t] :=
      ⟨_, _, (List.dropLast_concat_getLast (path_ne_nil (T := T) hne)).symm⟩
    have h₁ := T.path_reduced z q
    have h₂ := isReducedWalk_reverse (isReducedWalk_moveDart g h₁)
    show List.IsChain _ _
    rw [List.map_append]
    refine List.IsChain.append h₁ (by simpa [IsReducedWalk, List.map_reverse] using h₂) ?_
    intro a ha b hb
    simp only [hl, List.map_append, List.map_cons, List.map_nil, List.getLast?_concat,
      Option.mem_def, Option.some.injEq] at ha
    simp only [hl, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq,
      Function.comp_apply, flipDart_fst, moveDart_fst] at hb
    subst ha hb
    exact fun h => hg (T.free g _ h.symm)

include T in
/-- If each element fixes a vertex then all fix the same one. -/
theorem exists_forall_smul_eq [Nonempty V] (h : ∀ g : G, ∃ v : V, g • v = v) :
    ∃ v : V, ∀ g : G, g • v = v := by
  by_cases hall : ∀ g : G, g = 1
  · exact ⟨Classical.arbitrary V, fun g => by rw [hall g, one_smul]⟩
  push Not at hall
  obtain ⟨a, ha⟩ := hall
  obtain ⟨p, hp⟩ := h a
  refine ⟨p, fun b => ?_⟩
  by_cases hb : b = 1
  · rw [hb, one_smul]
  obtain ⟨q, hq⟩ := h b
  suffices q = p by rw [← this, hq]
  by_contra hne
  obtain ⟨z, hz⟩ := h (a * b)
  have hz' : a⁻¹ • z = b • z := by
    rw [inv_smul_eq_iff, ← mul_smul, hz]
  by_cases hbz : b • z = z
  · refine hne ((T.eq_of_smul_eq hb hq hbz).trans ?_)
    exact T.eq_of_smul_eq ha (inv_smul_eq_iff.1 (hz'.trans hbz)).symm hp
  -- both fixed vertices are the middle of one path
  have h₁ := path_smul_eq_append (T := T) (z := z) hb hq
  have h₂ := path_smul_eq_append (T := T) (z := z) (inv_ne_one.2 ha) (inv_smul_eq_iff.2 hp.symm)
  rw [hz', h₁] at h₂
  have hlen : (T.path z q).length = (T.path z p).length := by
    have := congrArg List.length h₂
    simp only [List.length_append, List.length_map, List.length_reverse] at this
    omega
  obtain ⟨heq, -⟩ := List.append_inj h₂ hlen
  have huniq : ∀ {x y y' : V} {l : List (E × Bool)},
      IsEdgeWalk T.ends x l y → IsEdgeWalk T.ends x l y' → y = y' := by
    intro x y y' l
    induction l generalizing x with
    | nil => exact fun h h' => (Eq.symm h).trans h'
    | cons s l ih => exact fun h h' => ih h.2 h'.2
  exact hne (huniq (heq ▸ T.path_walk z q) (T.path_walk z p))

/-- An element with an axis moves every vertex across a translate of the first edge. -/
theorem exists_mem_path_smul {w : G} (A : Axis T w) (y : V) :
    ∃ g : G, g • (A.dart 0).1 ∈ (T.path y (w • y)).map Prod.fst := by
  classical
  set e := (A.dart 0).1
  have hinj : Function.Injective fun n : ℤ => w ^ n • e := by
    intro m n h
    simp only [e, ← moveDart_fst, A.translates_zpow m 0, A.translates_zpow n 0] at h
    have := A.edge_injective h
    simp only [zero_add] at this
    exact mul_right_cancel₀ (by exact_mod_cast A.period_pos.ne') this
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n : ℤ,
      w ^ n • e ∈ (T.path (A.pos 0) y).map Prod.fst →
      n.natAbs < N := by
    have hfin := (List.finite_toSet ((T.path (A.pos 0) y).map Prod.fst)).preimage hinj.injOn
    obtain ⟨N, hN⟩ := (hfin.image Int.natAbs).bddAbove
    exact ⟨N + 1, fun n hn => Nat.lt_succ_of_le (hN ⟨n, hn, rfl⟩)⟩
  set M : ℤ := (N : ℤ) + 1 with hM
  have hP : (0 : ℤ) < A.period := by exact_mod_cast A.period_pos
  have hmid : e ∈ (T.path (w ^ (-M) • A.pos 0) (w ^ M • A.pos 0)).map Prod.fst := by
    rw [(A.translates_zpow _).smul_pos, (A.translates_zpow _).smul_pos, zero_add, zero_add]
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ 2 * M * A.period by positivity)
    rw [show M * (A.period : ℤ) = -M * A.period + m by rw [← hm]; ring, ← A.segment_eq_path]
    have h0 : 0 < M * (A.period : ℤ) := by positivity
    exact List.mem_map_of_mem (A.mem_segment (by nlinarith) (by nlinarith))
  -- far out the translates of `y` and of the axis are on the same side
  have hside : ∀ n : ℤ, e ∈ (T.path (w ^ n • A.pos 0) (w ^ n • y)).map Prod.fst →
      n.natAbs < N := fun n h => by
    have h' := (mem_path_smul (g := w ^ (-n))).2 h
    rw [← mul_smul, ← mul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul, one_smul]
      at h'
    simpa using hN (-n) h'
  by_contra! hc
  have hstep : ∀ (g : G) (n : ℕ), T.colour (g • e) (w ^ n • y) = T.colour (g • e) y := by
    intro g n
    induction n with
    | zero => simp
    | succ n ih =>
      refine Eq.trans ?_ ih
      by_contra hne
      refine hc ((w ^ n)⁻¹ * g) ((mem_path_smul (g := w ^ n)).1 ?_)
      rw [← mul_smul (w ^ n) ((w ^ n)⁻¹ * g), mul_inv_cancel_left, ← mul_smul, ← pow_succ]
      exact mem_path_iff.2 (Ne.symm hne)
  rcases mem_path_or (y := w ^ (-M) • y) hmid with h | h
  · have := hside _ h; omega
  rcases mem_path_or (y := w ^ M • y) h with h | h
  · have h' := (mem_path_smul (g := w ^ M)).2 h
    rw [← mul_smul, ← mul_smul, ← zpow_add, ← zpow_add, add_neg_cancel, zpow_zero, one_smul,
      show M + M = ((2 * (N + 1) : ℕ) : ℤ) by omega, zpow_natCast, mem_path_iff, hstep] at h'
    exact h' rfl
  · have := hside _ (mem_path_comm.1 h); omega

end TreeSpelling.FreeTree

namespace TreeAction.IsFreeOnEdges

open TreeSpelling

/-- **A group that is neither cyclic nor a free product fixes a vertex.** -/
theorem exists_forall_smul_eq_of_indecomposable {G : Type u} [Group G] (hcyc : ¬ IsCyclic G)
    (hind : ∀ A B : Subgroup G, Function.Bijective (Coprod.lift A.subtype B.subtype) →
      A = ⊥ ∨ B = ⊥)
    {V : Type u} [MulAction G V] {T : SimpleGraph V} (hT : IsFreeOnEdges G T) :
    ∃ v : V, ∀ g : G, g • v = v := by
  have := hT.isTree.connected.nonempty
  obtain ⟨E, _, ⟨F⟩⟩ := exists_freeTree T hT.isTree hT.adj
    (fun g a b hab ha hb => hab.ne <| by
      have hg : g = 1 := hT.eq_one hab (by rw [ha, hb, Sym2.eq_swap])
      rwa [hg, one_smul] at ha)
    fun g a b hab ha hb => hT.eq_one hab (by rw [ha, hb])
  by_contra! hfix
  obtain ⟨w, hw⟩ : ∃ w : G, ∀ v : V, w • v ≠ v := by
    by_contra! h
    obtain ⟨v, hv⟩ := F.exists_forall_smul_eq h
    obtain ⟨g, hg⟩ := hfix v
    exact hg (hv g)
  obtain ⟨A⟩ := F.exists_axis hw (Classical.arbitrary V)
  set a := F.ends (A.dart 0).1 (!true)
  set b := F.ends (A.dart 0).1 true
  set Z := cutOrbit G F.graph a b
  have hF := F.isFreeOnEdges_graph
  have hab : F.graph.Adj a b := ⟨_, true, rfl, rfl⟩
  have hZT : Z ≤ F.graph := fun x y h => (cutOrbit_adj.1 h).1
  obtain ⟨Y, _, π, S, hS, hπs, hπ, hπeq, hSu, hSd⟩ :=
    hF.exists_collapse hZT fun g x y h => hF.cutOrbit_adj_smul g h
  -- the collapse does not let `w` fix a vertex
  have hmove : ∀ y : Y, w • y ≠ y := by
    intro q hq
    obtain ⟨x, rfl⟩ := hπs q
    rw [← hπ, hπeq] at hq
    obtain ⟨p⟩ := hq.symm
    obtain ⟨g, hg⟩ := FreeTree.exists_mem_path_smul A x
    refine FreeTree.mem_path_iff.1 hg ?_
    clear hg hq
    generalize w • x = x' at p
    induction p with
    | nil => rfl
    | @cons x₁ x₂ _ h _ ih =>
      refine Eq.trans ?_ ih
      obtain ⟨⟨f, c, h₁, h₂⟩, hne⟩ := cutOrbit_adj.1 h
      have hfe : f ≠ g • (A.dart 0).1 := by
        rintro rfl
        refine hne g ?_
        rw [← h₁, ← h₂]
        cases c <;> simp [a, b, F.ends_smul, Sym2.eq_swap]
      rw [← h₁, ← h₂]
      exact (F.colour_other _ f hfe c).symm
  have hadj : S.Adj (π a) (π b) := hSu hab fun h => (cutOrbit_adj.1 h).2 1 (by simp)
  have hone : ∀ ⦃x y⦄, S.Adj x y → ∃ g : G, s(g • π a, g • π b) = s(x, y) := by
    intro x y h
    obtain ⟨x', y', h', hn, rfl, rfl⟩ := hSd h
    obtain ⟨g, hg⟩ : ∃ g : G, s(g • a, g • b) = s(x', y') := by
      by_contra! hne
      exact hn (cutOrbit_adj.2 ⟨h', hne⟩)
    exact ⟨g, by simpa [hπ] using congrArg (Sym2.map π) hg⟩
  by_cases hex : ∃ t : G, t • π a = π b
  · obtain ⟨t, ht⟩ := hex
    rw [← ht] at hadj hone
    have hbij := hS.bijective_lift_zpowers hadj hone
    let m := Coprod.map (MonoidHom.id (stabilizer G (π a))) (zpowersHom G t).rangeRestrict
    have hm : Function.Surjective m := fun z => by
      induction z using Coprod.induction_on with
      | inl x => exact ⟨Coprod.inl x, by simp [m]⟩
      | inr x =>
        obtain ⟨i, rfl⟩ := (zpowersHom G t).rangeRestrict_surjective x
        exact ⟨Coprod.inr i, by simp [m]⟩
      | mul x y hx hy =>
        obtain ⟨u, rfl⟩ := hx
        obtain ⟨v, rfl⟩ := hy
        exact ⟨u * v, map_mul _ _ _⟩
    have he : (Coprod.lift (stabilizer G (π a)).subtype (zpowersHom G t).range.subtype).comp m =
        Coprod.lift (stabilizer G (π a)).subtype (zpowersHom G t) := Coprod.hom_ext
      (MonoidHom.ext fun x => by simp [m]) (MonoidHom.ext fun x => by simp [m])
    rw [← he, MonoidHom.coe_comp] at hbij
    rcases hind _ _ ⟨fun x y hxy => by
      obtain ⟨u, rfl⟩ := hm x
      obtain ⟨v, rfl⟩ := hm y
      rw [hbij.1 hxy], hbij.2.of_comp⟩ with h | h
    · refine hcyc ⟨t, fun g => ?_⟩
      obtain ⟨u, rfl⟩ := hbij.2 g
      rw [Function.comp_apply]
      show _ ∈ Subgroup.zpowers t
      induction m u using Coprod.induction_on with
      | inl x =>
        rw [Coprod.lift_apply_inl, show x = 1 from
          Subtype.ext ((Subgroup.eq_bot_iff_forall _).1 h x x.2)]
        exact one_mem _
      | inr x =>
        obtain ⟨i, hi⟩ := x.2
        exact ⟨i.toAdd, by simpa [zpowersHom_apply] using hi⟩
      | mul x y hx hy => rw [map_mul]; exact mul_mem hx hy
    · refine hadj.ne ?_
      have ht1 : t = 1 := (Subgroup.eq_bot_iff_forall _).1 h t ⟨Multiplicative.ofAdd 1, by simp⟩
      rw [ht1, one_smul]
  · push Not at hex
    have hbij := hS.bijective_lift_stabilizers hadj hone hex
    have key : ∀ (p q : Y), stabilizer G q = ⊥ → Function.Surjective
        (Coprod.lift (stabilizer G p).subtype (stabilizer G q).subtype) → w • p = p := by
      intro p q hq hs
      obtain ⟨u, hu⟩ := hs w
      suffices Coprod.lift (stabilizer G p).subtype (stabilizer G q).subtype u ∈ stabilizer G p by
        rwa [hu, mem_stabilizer_iff] at this
      clear hs hu
      induction u using Coprod.induction_on with
      | inl x => simp [x.2]
      | inr x =>
        rw [Coprod.lift_apply_inr, show x = 1 from
          Subtype.ext ((Subgroup.eq_bot_iff_forall _).1 hq x x.2)]
        simp
      | mul x y hx hy => rw [map_mul]; exact mul_mem hx hy
    rcases hind _ _ hbij with h | h
    · refine hmove _ (key (π b) (π a) h fun z => ?_)
      obtain ⟨u, hu⟩ := hbij.2 z
      refine ⟨Coprod.swap _ _ u, ?_⟩
      rw [← hu]
      exact DFunLike.congr_fun (Coprod.hom_ext (MonoidHom.ext fun x => by simp)
        (MonoidHom.ext fun x => by simp) :
        (Coprod.lift (stabilizer G (π b)).subtype (stabilizer G (π a)).subtype).comp
          (Coprod.swap _ _) = _) u
    · exact hmove _ (key (π a) (π b) h hbij.2)

end TreeAction.IsFreeOnEdges
