import Canon.Lemmas.GroupTheory.TreeAction.FreeEdges
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Refining a tree by a second one

A group acts freely on the edges of a tree with finitely many orbits of edges and finitely
generated vertex stabilisers, and acts on a second tree in which only elements meeting these
stabilisers trivially keep an edge. Blowing each vertex up to a connected piece of the second tree,
made of finitely many orbits of edges of its stabiliser, gives a tree with free and finitely many
orbits of edges, mapping to both, so that every stabiliser fixes a vertex of both; conversely an
element that fixes a vertex of both fixes one of the new tree.

## Main results

* `TreeAction.IsFreeOnEdges.exists_refinement`
-/

open SimpleGraph MulAction

universe u v w

namespace TreeAction

variable {G : Type u} [Group G] {V : Type v} [MulAction G V] {T : SimpleGraph V}
  {W : Type w} [MulAction G W] {T' : SimpleGraph W} {N : Subgroup G}

/-- The blown-up tree. -/
theorem IsFreeOnEdges.exists_refinement (hT : IsFreeOnEdges G T) (R : List (V × V))
    (hR : ∀ ⦃x y⦄, T.Adj x y → ∃ p ∈ R, ∃ g : G, s(g • p.1, g • p.2) = s(x, y))
    (hfg : ∀ v : V, (stabilizer G v).FG) (hT' : T'.IsTree)
    (hadj' : ∀ (g : G) ⦃x y⦄, T'.Adj x y → T'.Adj (g • x) (g • y))
    (hedge' : ∀ ⦃g : G⦄ ⦃x y⦄, T'.Adj x y → s(g • x, g • y) = s(x, y) → g ∈ N)
    (hN : ∀ v : V, stabilizer G v ⊓ N = ⊥) :
    ∃ (U : Type max v w) (_ : MulAction G U) (S : SimpleGraph U) (R₂ : List (U × U)) (π₁ : U → V)
      (π₂ : U → W),
      IsFreeOnEdges G S ∧ (∀ (g : G) z, π₁ (g • z) = g • π₁ z) ∧
      (∀ (g : G) z, π₂ (g • z) = g • π₂ z) ∧
      (∀ ⦃x y⦄, S.Adj x y → ∃ p ∈ R₂, ∃ g : G, s(g • p.1, g • p.2) = s(x, y)) ∧
      ∀ (g : G) (v : V) (w : W), g • v = v → g • w = w → ∃ z : U, g • z = z := by
  classical
  obtain ⟨v₀⟩ := hT.isTree.connected.nonempty
  obtain ⟨w₀⟩ := hT'.connected.nonempty
  let rep : V → V := fun v => (Quotient.mk'' v : orbitRel.Quotient G V).out
  have hrep : ∀ v, ∃ g : G, g • rep v = v := fun v => by
    obtain ⟨a, ha⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G V) v)
    exact ⟨a⁻¹, inv_smul_eq_iff.2 ha.symm⟩
  have hrep' : ∀ (g : G) v, rep (g • v) = rep v := fun g v =>
    congrArg Quotient.out (Quotient.sound' (orbitRel_apply.2 (mem_orbit v g)))
  -- the points of attachment of the old edges
  obtain ⟨att, hatt⟩ : ∃ att : V → V → W,
      ∀ (g : G) a b, T.Adj a b → att (g • a) (g • b) = g • att a b := by
    let cl : V → V → orbitRel.Quotient G (V × V) := fun a b => Quotient.mk'' (a, b)
    have hmove : ∀ a b, ∃ g : G, g • (cl a b).out = (a, b) := fun a b => by
      obtain ⟨k, hk⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G (V × V)) (a, b))
      exact ⟨k⁻¹, inv_smul_eq_iff.2 hk.symm⟩
    choose mv hmv using hmove
    refine ⟨fun a b => mv a b • w₀, fun g a b hab => ?_⟩
    have hcl : cl (g • a) (g • b) = cl a b :=
      Quotient.sound' (orbitRel_apply.2 (mem_orbit (a, b) g))
    have h1 : ((g * mv a b)⁻¹ * mv (g • a) (g • b)) • (cl a b).out = (cl a b).out := by
      rw [mul_smul, inv_smul_eq_iff, mul_smul, hmv a b]
      conv_lhs => rw [← hcl, hmv]
      rfl
    have hadj : T.Adj (cl a b).out.1 (cl a b).out.2 := by
      have := hT.adj (mv a b)⁻¹ hab
      rwa [show (mv a b)⁻¹ • a = ((mv a b)⁻¹ • (a, b)).1 from rfl,
        show (mv a b)⁻¹ • b = ((mv a b)⁻¹ • (a, b)).2 from rfl, ← hmv a b, inv_smul_smul] at this
    have h2 : g * mv a b = mv (g • a) (g • b) := inv_mul_eq_one.1 <| hT.eq_one hadj <|
      congrArg (fun z : V × V => s(z.1, z.2)) h1
    show mv (g • a) (g • b) • w₀ = g • mv a b • w₀
    rw [← h2, mul_smul]
  choose gens hgens using hfg
  choose P hP using fun a b : W => hT'.connected.exists_walk_length_eq_dist a b
  -- what the piece over a representative has to reach
  let targets : V → List W := fun s => (gens s).toList.map (· • w₀) ++
    R.map (fun p => if h : ∃ g : G, g • p.1 = s then att s (h.choose • p.2) else w₀) ++
    R.map (fun p => if h : ∃ g : G, g • p.2 = s then att s (h.choose • p.1) else w₀)
  let pts : V → List W := fun s => w₀ :: (targets s).flatMap fun t => (P w₀ t).support
  let pieceEdges : V → List (W × W) := fun s =>
    (targets s).flatMap fun t => (P w₀ t).darts.map fun d => (d.fst, d.snd)
  let U := {z : V × W // ∃ g : G, g • rep z.1 = z.1 ∧ g⁻¹ • z.2 ∈ pts (rep z.1)}
  have hsmulU : ∀ (g : G) (z : U), ∃ h : G, h • rep (g • z.1).1 = (g • z.1).1 ∧
      h⁻¹ • (g • z.1).2 ∈ pts (rep (g • z.1).1) := by
    rintro g ⟨⟨v, w⟩, h, hh, hw⟩
    exact ⟨g * h, by simp [hrep', mul_smul, hh], by simpa [hrep', mul_smul] using hw⟩
  let : MulAction G U :=
    { smul := fun g z => ⟨g • z.1, hsmulU g z⟩
      one_smul := fun z => Subtype.ext (one_smul G z.1)
      mul_smul := fun g h z => Subtype.ext (mul_smul g h z.1) }
  let inner : U → U → Prop := fun x y => x.1.1 = y.1.1 ∧
    ∃ g : G, g • rep x.1.1 = x.1.1 ∧ ∃ e ∈ pieceEdges (rep x.1.1), g • e.1 = x.1.2 ∧ g • e.2 = y.1.2
  let outer : U → U → Prop := fun x y =>
    T.Adj x.1.1 y.1.1 ∧ x.1.2 = att x.1.1 y.1.1 ∧ y.1.2 = att y.1.1 x.1.1
  let S : SimpleGraph U := SimpleGraph.fromRel fun x y => inner x y ∨ outer x y
  have hpts : ∀ s e, e ∈ pieceEdges s → e.1 ∈ pts s ∧ e.2 ∈ pts s ∧ T'.Adj e.1 e.2 := by
    intro s e he
    obtain ⟨t, ht, d, hd, rfl⟩ : ∃ t ∈ targets s, ∃ d ∈ (P w₀ t).darts, (d.fst, d.snd) = e := by
      simpa [pieceEdges] using he
    exact ⟨List.mem_cons_of_mem _
        (List.mem_flatMap.2 ⟨t, ht, Walk.dart_fst_mem_support_of_mem_darts _ hd⟩),
      List.mem_cons_of_mem _
        (List.mem_flatMap.2 ⟨t, ht, Walk.dart_snd_mem_support_of_mem_darts _ hd⟩),
      d.adj⟩
  have hin : ∀ {x y : U}, inner x y → T'.Adj x.1.2 y.1.2 := by
    rintro x y ⟨-, g, -, e, he, h1, h2⟩
    rw [← h1, ← h2]
    exact hadj' g (hpts _ e he).2.2
  have hSd : ∀ {x y : U}, S.Adj x y → (x.1.1 = y.1.1 ∧ T'.Adj x.1.2 y.1.2) ∨
      (T.Adj x.1.1 y.1.1 ∧ x.1.2 = att x.1.1 y.1.1 ∧ y.1.2 = att y.1.1 x.1.1) := by
    rintro x y ⟨-, (h | h) | (h | ⟨h1, h2, h3⟩)⟩
    exacts [.inl ⟨h.1, hin h⟩, .inr h, .inl ⟨h.1.symm, (hin h).symm⟩, .inr ⟨h1.symm, h3, h2⟩]
  let I : SimpleGraph U := SimpleGraph.fromRel inner
  have hSinner : ∀ {x y : U}, inner x y → I.Adj x y := fun {x y} h =>
    ⟨fun e => (hin h).ne (by rw [e]), .inl h⟩
  have hIS : I ≤ S := fun x y h => ⟨h.1, h.2.imp Or.inl Or.inl⟩
  -- the base point of a piece and the walks out of it
  let base : ∀ v (g : G), g • rep v = v → U := fun v g hg =>
    ⟨(v, g • w₀), g, hg, by simp [pts]⟩
  have hwalk : ∀ v (g : G) (hg : g • rep v = v), ∀ t ∈ targets (rep v), ∀ k ∈ (P w₀ t).support,
      ∀ hk : (∃ h : G, h • rep v = v ∧ h⁻¹ • g • k ∈ pts (rep v)),
      I.Reachable (base v g hg) ⟨(v, g • k), hk⟩ := by
    intro v g hg t ht k hk hk'
    suffices ∀ (a b : W) (p : T'.Walk a b), (∀ d ∈ p.darts, (d.fst, d.snd) ∈ pieceEdges (rep v)) →
        ∀ k ∈ p.support, ∀ ha hk, I.Reachable (⟨(v, g • a), ha⟩ : U) ⟨(v, g • k), hk⟩ from
      this w₀ t (P w₀ t) (fun d hd => List.mem_flatMap.2 ⟨t, ht, List.mem_map.2 ⟨d, hd, rfl⟩⟩)
        k hk _ hk'
    intro a b p
    induction p with
    | nil =>
      intro _ k hk
      rw [Walk.support_nil, List.mem_singleton] at hk
      subst hk
      exact fun _ _ => Reachable.refl _
    | @cons a c b hac q ih =>
      intro hd k hk ha hk'
      rw [Walk.support_cons, List.mem_cons] at hk
      rcases hk with rfl | hk
      · exact Reachable.refl _
      · have hc := hd ⟨(a, c), hac⟩ (by simp)
        have hcU : ∃ h : G, h • rep v = v ∧ h⁻¹ • g • c ∈ pts (rep v) :=
          ⟨g, hg, by simpa using (hpts _ _ hc).2.1⟩
        exact (hSinner (x := ⟨(v, g • a), ha⟩) (y := ⟨(v, g • c), hcU⟩)
          ⟨rfl, g, hg, _, hc, rfl, rfl⟩).reachable.trans
            (ih (fun d hd' => hd d (List.mem_cons_of_mem _ hd')) k hk hcU hk')
  have hbase : ∀ v (g g' : G) (hg : g • rep v = v) (hg' : g' • rep v = v),
      I.Reachable (base v g hg) (base v g' hg') := by
    intro v g g' hg hg'
    obtain ⟨h, hh, rfl⟩ : ∃ h ∈ Subgroup.closure (gens (rep v) : Set G), g * h = g' :=
      ⟨g⁻¹ * g', by
        rw [hgens, mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, hg, hg'],
        mul_inv_cancel_left _ _⟩
    induction hh using Subgroup.closure_induction generalizing g with
    | mem x hx =>
      have ht : x • w₀ ∈ targets (rep v) := by
        simp only [targets, List.mem_append, List.mem_map]
        exact .inl (.inl ⟨x, by simpa using hx, rfl⟩)
      have := hwalk v g hg _ ht _ (Walk.end_mem_support _)
        ⟨g * x, hg', by simp [pts, mul_smul]⟩
      convert this using 2
      simp [mul_smul]
    | one => convert Reachable.refl (base v g hg) using 2; simp
    | mul x y hx _ ihx ihy =>
      have hgx : (g * x) • rep v = v := by
        rw [mul_smul, show x • rep v = rep v from mem_stabilizer_iff.1 (hgens (rep v) ▸ hx), hg]
      refine (ihx g hg hgx).trans ?_
      have hgxy : (g * x * y) • rep v = v := by simpa [mul_assoc] using hg'
      convert ihy (g * x) hgx hgxy using 2
      simp [mul_assoc]
    | inv x hx ih =>
      have hgx : (g * x⁻¹ * x) • rep v = v := by simpa using hg
      convert (ih (g * x⁻¹) hg' hgx).symm using 2
      simp
  have hfibI : ∀ x y : U, x.1.1 = y.1.1 → I.Reachable x y := by
    have key : ∀ z : U, ∃ g hg, I.Reachable (base z.1.1 g hg) z := by
      rintro ⟨⟨v, w⟩, g, hg, hw⟩
      refine ⟨g, hg, ?_⟩
      rcases List.mem_cons.1 hw with h | h
      · convert Reachable.refl (base v g hg) using 2
        rw [← h]
        simp
      · obtain ⟨t, ht, hk⟩ := List.mem_flatMap.1 h
        have := hwalk v g hg t ht _ hk ⟨g, hg, by simpa using hw⟩
        simpa using this
    intro x y hxy
    obtain ⟨g, hg, h1⟩ := key x
    obtain ⟨g', hg', h2⟩ := key y
    obtain ⟨⟨a, b⟩, hb⟩ := x
    obtain ⟨⟨c, d⟩, hd⟩ := y
    obtain rfl : a = c := hxy
    exact h1.symm.trans ((hbase _ g g' hg hg').trans h2)
  have hfib : ∀ x y : U, x.1.1 = y.1.1 → S.Reachable x y := fun x y h => (hfibI x y h).mono hIS
  -- the attaching points lie in the pieces
  have hattU : ∀ a b, T.Adj a b → ∃ g : G, g • rep a = a ∧ g⁻¹ • att a b ∈ pts (rep a) := by
    intro a b hab
    obtain ⟨g, hg⟩ := hrep a
    have hab' : T.Adj (rep a) (g⁻¹ • b) := by
      simpa [eq_inv_smul_iff.2 hg] using hT.adj g⁻¹ hab
    obtain ⟨p, hp, k, hk⟩ := hR hab'
    obtain ⟨h, hh, ht⟩ : ∃ h : G, h • rep a = rep a ∧
        h⁻¹ • att (rep a) (g⁻¹ • b) ∈ targets (rep a) := by
      rcases Sym2.eq_iff.1 hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hex : ∃ g : G, g • p.1 = rep a := ⟨k, h1⟩
        have hh : (k * hex.choose⁻¹) • rep a = rep a := by
          rw [mul_smul, ← eq_inv_smul_iff.2 hex.choose_spec, h1]
        refine ⟨_, hh, ?_⟩
        simp only [targets, List.mem_append, List.mem_map]
        refine .inl (.inr ⟨p, hp, ?_⟩)
        rw [dif_pos hex, ← hatt _ _ _ hab', ← h2]
        conv_rhs => rw [inv_smul_eq_iff.2 hh.symm]
        simp [mul_smul]
      · have hex : ∃ g : G, g • p.2 = rep a := ⟨k, h2⟩
        have hh : (k * hex.choose⁻¹) • rep a = rep a := by
          rw [mul_smul, ← eq_inv_smul_iff.2 hex.choose_spec, h2]
        refine ⟨_, hh, ?_⟩
        simp only [targets, List.mem_append, List.mem_map]
        refine .inr ⟨p, hp, ?_⟩
        rw [dif_pos hex, ← hatt _ _ _ hab', ← h1]
        conv_rhs => rw [inv_smul_eq_iff.2 hh.symm]
        simp [mul_smul]
    refine ⟨g * h, by rw [mul_smul, hh, hg], List.mem_cons_of_mem _ (List.mem_flatMap.2
      ⟨_, ht, ?_⟩)⟩
    rw [show att a b = g • att (rep a) (g⁻¹ • b) by
      rw [← hatt _ _ _ hab', hg, smul_inv_smul]]
    simp [mul_smul]
  let lift : ∀ a b, T.Adj a b → U := fun a b h => ⟨(a, att a b), hattU a b h⟩
  have hlift : ∀ a b (h : T.Adj a b), S.Adj (lift a b h) (lift b a h.symm) := fun a b h =>
    ⟨fun e => h.ne (congrArg (fun z : U => z.1.1) e), .inl (.inr ⟨h, rfl, rfl⟩)⟩
  -- the list of edges
  let RU : List (U × U) :=
    (R.flatMap fun p => if h : T.Adj p.1 p.2 then [(lift _ _ h, lift _ _ h.symm)] else []) ++
    ((R.flatMap fun p => [rep p.1, rep p.2]) ++ [rep v₀]).flatMap fun s =>
      (pieceEdges s).flatMap fun e =>
        if h : (∃ g : G, g • rep s = s ∧ g⁻¹ • e.1 ∈ pts (rep s)) ∧
          (∃ g : G, g • rep s = s ∧ g⁻¹ • e.2 ∈ pts (rep s))
        then [(⟨(s, e.1), h.1⟩, ⟨(s, e.2), h.2⟩)] else []
  refine ⟨U, inferInstance, S, RU, fun z => z.1.1, fun z => z.1.2, ⟨⟨?_, ?_⟩, ?_, ?_⟩,
    fun g z => rfl, fun g z => rfl, ?_, ?_⟩
  · have : Nonempty U := ⟨base v₀ _ (hrep v₀).choose_spec⟩
    refine ⟨fun x y => ?_⟩
    obtain ⟨p⟩ := hT.isTree.connected.preconnected x.1.1 y.1.1
    suffices ∀ (a c : V) (p : T.Walk a c), ∀ x y : U, x.1.1 = a → y.1.1 = c → S.Reachable x y from
      this _ _ p x y rfl rfl
    intro a c p
    induction p with
    | nil => exact fun x y hx hy => hfib x y (hx.trans hy.symm)
    | @cons a a' c h q ih =>
      exact fun x y hx hy => ((hfib x (lift a a' h) hx).trans (hlift a a' h).reachable).trans
        (ih (lift a' a h.symm) y rfl hy)
  · -- an old edge is a bridge
    have hold : ∀ {x y : U}, S.Adj x y → T.Adj x.1.1 y.1.1 → S.IsBridge s(x, y) := by
      intro x y he hxy
      rw [SimpleGraph.isBridge_iff]
      intro hr
      refine hT.not_reachable_deleteEdges hxy ?_
      obtain ⟨p⟩ := hr
      suffices ∀ {a b} (q : (S.deleteEdges {s(x, y)}).Walk a b),
          (T.deleteEdges {s(x.1.1, y.1.1)}).Reachable a.1.1 b.1.1 from this p
      intro a b q
      induction q with
      | nil => rfl
      | @cons a a' b h q ih =>
        refine Reachable.trans ?_ ih
        rcases hSd (deleteEdges_adj.1 h).1 with ⟨h1, -⟩ | ⟨h1, h2, h3⟩
        · rw [h1]
        · refine Adj.reachable (deleteEdges_adj.2 ⟨h1, fun hh => ?_⟩)
          obtain ⟨hx2, hy2⟩ := ((hSd he).resolve_left fun h => hxy.ne h.1).2
          refine (deleteEdges_adj.1 h).2 (Set.mem_singleton_iff.2 ?_)
          rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 hh) with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · exact Sym2.eq_iff.2 (.inl ⟨Subtype.ext (Prod.ext e1 (by rw [h2, hx2, e1, e2])),
              Subtype.ext (Prod.ext e2 (by rw [h3, hy2, e1, e2]))⟩)
          · exact Sym2.eq_iff.2 (.inr ⟨Subtype.ext (Prod.ext e1 (by rw [h2, hy2, e1, e2])),
              Subtype.ext (Prod.ext e2 (by rw [h3, hx2, e1, e2]))⟩)
    refine isAcyclic_iff_forall_isBridge.2 fun e he => ?_
    induction e using Sym2.ind with | _ x y =>
    rw [mem_edgeSet] at he
    rcases hSd he with ⟨hxy, hxy'⟩ | ⟨hxy, -, -⟩
    swap
    · exact hold he hxy
    rw [SimpleGraph.isBridge_iff]
    intro hr
    -- an inner edge: a path round it crosses no old edge, so it projects to the second tree
    obtain ⟨p, hp⟩ := hr.exists_isPath
    have hflat : ∀ d ∈ p.darts, d.fst.1.1 = d.snd.1.1 := by
      intro d hd
      by_contra hne
      have hdS := (deleteEdges_adj.1 d.adj).1
      have hcyc : (Walk.cons he.symm (p.mapLe (deleteEdges_le _))).IsCycle := by
        refine (Walk.cons_isCycle_iff _ _).2 ⟨(Walk.isPath_mapLe _).2 hp, fun hmem => ?_⟩
        rw [Walk.edges_mapLe_eq_edges] at hmem
        exact (deleteEdges_adj.1 (p.adj_of_mem_edges hmem)).2 (by simp [Sym2.eq_swap])
      refine (isBridge_iff_forall_cycle_notMem hdS).1
        (hold hdS ((hSd hdS).resolve_left fun h => hne h.1).1) _ hcyc ?_
      rw [Walk.edges_cons, Walk.edges_mapLe_eq_edges]
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem hd)
    refine SimpleGraph.isBridge_iff.1 (isAcyclic_iff_forall_isBridge.1 hT'.2 hxy') ?_
    suffices ∀ {a b} (q : (S.deleteEdges {s(x, y)}).Walk a b),
        (∀ d ∈ q.darts, d.fst.1.1 = d.snd.1.1) → a.1.1 = x.1.1 →
        (T'.deleteEdges {s(x.1.2, y.1.2)}).Reachable a.1.2 b.1.2 from this p hflat rfl
    intro a b q
    induction q with
    | nil => exact fun _ _ => Reachable.refl _
    | @cons a a' b h q ih =>
      intro hd ha
      have h1 : a.1.1 = a'.1.1 := hd ⟨(a, a'), h⟩ (by simp)
      refine Reachable.trans (Adj.reachable (deleteEdges_adj.2 ⟨?_, fun hh => ?_⟩))
        (ih (fun d' hd' => hd d' (List.mem_cons_of_mem _ hd')) (h1.symm.trans ha))
      · exact ((hSd (deleteEdges_adj.1 h).1).resolve_right fun h2 => h2.1.ne h1).2
      · refine (deleteEdges_adj.1 h).2 (Set.mem_singleton_iff.2 ?_)
        rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 hh) with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact Sym2.eq_iff.2 (.inl ⟨Subtype.ext (Prod.ext ha e1),
            Subtype.ext (Prod.ext ((h1.symm.trans ha).trans hxy) e2)⟩)
        · exact Sym2.eq_iff.2 (.inr ⟨Subtype.ext (Prod.ext (ha.trans hxy) e1),
            Subtype.ext (Prod.ext (h1.symm.trans ha) e2)⟩)
  · intro g x y h
    refine ⟨fun e => h.ne (MulAction.injective g e), ?_⟩
    have houter : ∀ {a c : U}, outer a c → outer (g • a) (g • c) := fun {a c} ⟨h1, h2, h3⟩ =>
      ⟨hT.adj g h1, by
        show g • a.1.2 = att (g • a.1.1) (g • c.1.1)
        rw [hatt g _ _ h1, h2], by
        show g • c.1.2 = att (g • c.1.1) (g • a.1.1)
        rw [hatt g _ _ h1.symm, h3]⟩
    have hinner : ∀ {a c : U}, inner a c → inner (g • a) (g • c) := fun {a c} h => by
      obtain ⟨h1, k, hk, e, he, h2, h3⟩ := h
      refine ⟨congrArg (g • ·) h1, g * k, ?_, e, ?_, ?_, ?_⟩
      · show (g * k) • rep (g • a.1.1) = g • a.1.1
        rw [hrep', mul_smul, hk]
      · show e ∈ pieceEdges (rep (g • a.1.1))
        rwa [hrep']
      · show (g * k) • e.1 = g • a.1.2
        rw [mul_smul, h2]
      · show (g * k) • e.2 = g • c.1.2
        rw [mul_smul, h3]
    exact h.2.imp (Or.imp hinner houter) (Or.imp hinner houter)
  · intro g x y h he
    have he1 : s(g • x.1.1, g • y.1.1) = s(x.1.1, y.1.1) :=
      congrArg (Sym2.map fun z : U => z.1.1) he
    rcases hSd h with ⟨h1, h2⟩ | ⟨h1, -, -⟩
    · have hgv : g • x.1.1 = x.1.1 := by
        rcases Sym2.eq_iff.1 he1 with ⟨e1, -⟩ | ⟨e1, -⟩
        exacts [e1, e1.trans h1.symm]
      exact Subgroup.mem_bot.1 <| hN x.1.1 ▸ Subgroup.mem_inf.2
        ⟨hgv, hedge' h2 (congrArg (Sym2.map fun z : U => z.1.2) he)⟩
    · exact hT.eq_one h1 he1
  · intro x y h
    suffices ∀ {x y : U}, inner x y ∨ outer x y →
        ∃ p ∈ RU, ∃ g : G, s(g • p.1, g • p.2) = s(x, y) by
      rcases h.2 with h | h
      · exact this h
      · rw [Sym2.eq_swap]
        exact this h
    rintro x y (⟨hxy, g, hg, e, he, h1, h2⟩ | ⟨hab, h2, h3⟩)
    · have hmem : rep x.1.1 ∈ (R.flatMap fun p => [rep p.1, rep p.2]) ++ [rep v₀] := by
        by_cases hv : rep x.1.1 = rep v₀
        · simp [hv]
        · obtain ⟨b, hb⟩ : ∃ b, T.Adj x.1.1 b := by
            obtain ⟨q⟩ := hT.isTree.connected.preconnected x.1.1 v₀
            cases q with
            | nil => exact absurd rfl hv
            | cons h _ => exact ⟨_, h⟩
          obtain ⟨p, hp, k, hk⟩ := hR hb
          refine List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, ?_⟩)
          rcases Sym2.eq_iff.1 hk with ⟨e1, -⟩ | ⟨-, e1⟩ <;> simp [← e1, hrep']
      have hrr : rep (rep x.1.1) = rep x.1.1 := by
        conv_lhs => rw [← hrep' g, hg]
      have hcond : (∃ k : G, k • rep (rep x.1.1) = rep x.1.1 ∧
            k⁻¹ • e.1 ∈ pts (rep (rep x.1.1))) ∧
          (∃ k : G, k • rep (rep x.1.1) = rep x.1.1 ∧ k⁻¹ • e.2 ∈ pts (rep (rep x.1.1))) :=
        ⟨⟨1, by rw [one_smul, hrr], by simpa [hrr] using (hpts _ e he).1⟩,
          ⟨1, by rw [one_smul, hrr], by simpa [hrr] using (hpts _ e he).2.1⟩⟩
      refine ⟨(⟨(_, e.1), hcond.1⟩, ⟨(_, e.2), hcond.2⟩), List.mem_append_right _
        (List.mem_flatMap.2 ⟨_, hmem, List.mem_flatMap.2
          ⟨e, he, by rw [dif_pos hcond]; exact List.mem_singleton_self _⟩⟩),
        g, Sym2.eq_iff.2 (.inl ⟨Subtype.ext (Prod.ext hg h1),
          Subtype.ext (Prod.ext (hg.trans hxy) h2)⟩)⟩
    · obtain ⟨p, hp, g, hg⟩ := hR hab
      have hp' : T.Adj p.1 p.2 := by
        have : T.Adj (g • p.1) (g • p.2) := by
          rcases Sym2.eq_iff.1 hg with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · rw [e1, e2]; exact hab
          · rw [e1, e2]; exact hab.symm
        simpa using hT.adj g⁻¹ this
      refine ⟨(lift _ _ hp', lift _ _ hp'.symm), List.mem_append_left _
        (List.mem_flatMap.2 ⟨p, hp, by rw [dif_pos hp']; simp⟩), g, ?_⟩
      rcases Sym2.eq_iff.1 hg with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Sym2.eq_iff.2 (.inl ⟨Subtype.ext (Prod.ext e1 (by
            show g • att p.1 p.2 = _
            rw [h2, ← hatt g _ _ hp', e1, e2])), Subtype.ext (Prod.ext e2 (by
            show g • att p.2 p.1 = _
            rw [h3, ← hatt g _ _ hp'.symm, e1, e2]))⟩)
      · exact Sym2.eq_iff.2 (.inr ⟨Subtype.ext (Prod.ext e1 (by
            show g • att p.1 p.2 = _
            rw [h3, ← hatt g _ _ hp', e1, e2])), Subtype.ext (Prod.ext e2 (by
            show g • att p.2 p.1 = _
            rw [h2, ← hatt g _ _ hp'.symm, e1, e2]))⟩)
  · -- the first point of the piece on the way from the fixed vertex is fixed
    intro g v w hgv hgw
    obtain ⟨k, hk⟩ := hrep v
    let A : Set W := {a | ∃ k : G, k • rep v = v ∧ k⁻¹ • a ∈ pts (rep v)}
    have hex : ∃ n, ∃ a ∈ A, T'.dist w a = n := ⟨_, k • w₀, ⟨k, hk, by simp [pts]⟩, rfl⟩
    obtain ⟨a, haA, ha⟩ := Nat.find_spec hex
    let x : U := ⟨(v, a), haA⟩
    have hle : ∀ (g : G) p q, T'.dist (g • p) (g • q) ≤ T'.dist p q := fun g p q => by
      obtain ⟨r, hr⟩ := hT'.connected.exists_walk_length_eq_dist p q
      rw [← hr, ← Walk.length_map ⟨(g • ·), fun h => hadj' g h⟩ r]
      exact dist_le _
    have hdist : T'.dist w (g • a) = T'.dist w a := by
      have h1 := hle g w a
      have h2 := hle g⁻¹ w (g • a)
      rw [hgw] at h1
      rw [inv_smul_smul, inv_smul_eq_iff.2 hgw.symm] at h2
      omega
    obtain ⟨q⟩ := hfibI x (g • x) (show v = g • v from hgv.symm)
    -- the walk in the piece gives a path in it
    obtain ⟨q', hq'A⟩ : ∃ q' : T'.Walk a (g • a), ∀ c ∈ q'.support, c ∈ A := by
      suffices ∀ {a' b' : U} (q : I.Walk a' b'), a'.1.1 = v →
          ∃ q' : T'.Walk a'.1.2 b'.1.2, ∀ c ∈ q'.support, c ∈ A from this q rfl
      intro a' b' q
      induction q with
      | @nil c =>
        intro hc
        exact ⟨Walk.nil, fun e he => by
          rw [Walk.support_nil, List.mem_singleton] at he
          rw [he]
          show ∃ k : G, k • rep v = v ∧ k⁻¹ • c.1.2 ∈ pts (rep v)
          rw [← hc]
          exact c.2⟩
      | @cons c c' d h q ih =>
        intro hc
        have hcc : c.1.1 = c'.1.1 ∧ T'.Adj c.1.2 c'.1.2 :=
          h.2.elim (fun h => ⟨h.1, hin h⟩) fun h => ⟨h.1.symm, (hin h).symm⟩
        obtain ⟨q', hq'⟩ := ih (hcc.1.symm.trans hc)
        refine ⟨Walk.cons hcc.2 q', fun e he => ?_⟩
        rcases List.mem_cons.1 he with rfl | he
        · show ∃ k : G, k • rep v = v ∧ k⁻¹ • c.1.2 ∈ pts (rep v)
          rw [← hc]
          exact c.2
        · exact hq' e he
    obtain ⟨p, hp⟩ := hT'.connected.exists_walk_length_eq_dist w a
    have hpath : (p.append q'.bypass).IsPath := by
      have hp' := p.isPath_of_length_eq_dist hp
      refine Walk.IsPath.mk' ?_
      rw [Walk.support_append, List.nodup_append]
      refine ⟨hp'.support_nodup, q'.bypass_isPath.support_nodup.tail, fun c hc d hd hcd => ?_⟩
      subst hcd
      have hcA : c ∈ A :=
        hq'A c (q'.support_bypass_subset_support (List.mem_of_mem_tail hd))
      have h1 : T'.dist w a ≤ T'.dist w c := ha ▸ Nat.find_min' hex ⟨c, hcA, rfl⟩
      have hca : c = a := by
        have h2 := dist_le (p.takeUntil c hc)
        have h3 := p.length_takeUntil_le_length hc
        have h4 : (p.dropUntil c hc).length = 0 := by
          have h5 := congrArg Walk.length (p.take_spec hc)
          rw [Walk.length_append] at h5
          omega
        exact Walk.eq_of_length_eq_zero h4
      subst hca
      have := q'.bypass_isPath.support_nodup
      rw [← Walk.cons_tail_support, List.nodup_cons] at this
      exact this.1 hd
    obtain ⟨pg, hpg⟩ := hT'.connected.exists_walk_length_eq_dist w (g • a)
    have h6 := congrArg Walk.length
      ((hT'.existsUnique_path w (g • a)).unique hpath (pg.isPath_of_length_eq_dist hpg))
    rw [Walk.length_append, hp, hpg, hdist] at h6
    have h7 : a = g • a := Walk.eq_of_length_eq_zero (p := q'.bypass) (by omega)
    exact ⟨x, Subtype.ext (Prod.ext hgv h7.symm)⟩

end TreeAction
