import Canon.Lemmas.GroupTheory.TreeAction.Collapse
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# A relator in no proper free factor does not split off

A group `G` acts freely on the edges of a tree, with finitely many orbits of them, and `N` is a
normal subgroup with an element `r`. Suppose that in every such tree in which `r` fixes no vertex
the vertex stabilisers of the kind at hand meet `N` trivially, and that `r` fixes no vertex in
one in which the old stabilisers are elliptic unless the whole group fixes one. Then on a tree
where `N` acts trivially, only `N` keeps an edge and the old stabilisers are elliptic, the whole
group fixes a vertex.

The proof is Stallings' folding: an equivariant map between the trees is made simplicial by
subdividing, and two edges at a component of collapsed edges with one image are either in
different orbits, so one can be moved to be collapsed, or differ by an element of `N` in the
stabiliser of the component, so are equal.

## Main results

* `TreeAction.exists_smul_eq_of_forall_inf_eq_bot`
-/

open SimpleGraph MulAction

universe u v

namespace TreeAction

variable {G : Type u} [Group G] {W : Type v} [MulAction G W] {T' : SimpleGraph W}

/-- Translations keep distances. -/
theorem dist_smul (hadj : ∀ (g : G) ⦃x y⦄, T'.Adj x y → T'.Adj (g • x) (g • y))
    (hc : T'.Connected) (g : G) (x y : W) : T'.dist (g • x) (g • y) = T'.dist x y := by
  suffices h : ∀ (g : G) x y, T'.dist (g • x) (g • y) ≤ T'.dist x y from
    (h g x y).antisymm (by simpa using h g⁻¹ (g • x) (g • y))
  intro g x y
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x y
  rw [← hp, ← Walk.length_map ⟨(g • ·), fun h => hadj g h⟩ p]
  exact dist_le _

/-- A map of trees without folds at any vertex is injective. -/
theorem injective_of_locally_injective {Y : Type u} {S : SimpleGraph Y} (hS : S.Connected)
    (hT' : T'.IsAcyclic) (f : S →g T')
    (h : ∀ y a b, S.Adj y a → S.Adj y b → f a = f b → a = b) : Function.Injective f := by
  intro a b hab
  classical
  obtain ⟨p, hp⟩ := (hS.preconnected a b).exists_isPath
  have key : ∀ {a b : Y} (p : S.Walk a b), p.IsPath → (p.map f).IsPath := by
    intro a b p
    induction p with
    | nil => simp
    | @cons a c b hac q ih =>
      intro hp
      rw [hT'.isPath_iff_isChain]
      have hq := (hT'.isPath_iff_isChain _).1 (ih (Walk.cons_isPath_iff _ _ |>.1 hp).1)
      cases q with
      | nil => simp
      | @cons _ d _ hcd q' =>
        simp only [Walk.map_cons, Walk.edges_cons] at hq ⊢
        refine List.IsChain.cons_cons (fun he => ?_) hq
        have had : a = d := by
          rcases Sym2.eq_iff.1 he with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact absurd h1 (f.map_adj hac).ne
          · exact h c a d hac.symm hcd h1
        subst had
        simp [Walk.cons_isPath_iff] at hp
  have h0 := Walk.isPath_iff_nil.1 ((Walk.isPath_copy (p.map f) rfl hab.symm).2 (key p hp))
  exact Walk.eq_of_length_eq_zero (p := p) (by simpa using Walk.length_eq_zero_iff.2 h0)

variable {N : Subgroup G} {r : G} (P : Subgroup G → Prop) {V : Type u} [MulAction G V]

/-- Stallings' fold for a relator in no proper free factor. -/
theorem exists_smul_eq_of_forall_inf_eq_bot (hr : r ∈ N) (hbot : P ⊥)
    (hPtree : ∀ (A : Subgroup G) (Y : Type u) [MulAction A Y] (S : SimpleGraph Y),
      IsFreeOnEdges A S → (∀ y : Y, P ((stabilizer A y).map A.subtype)) → P A)
    (hfree : ∀ (Y : Type u) [MulAction G Y] (S : SimpleGraph Y), IsFreeOnEdges G S →
      (∀ y : Y, P (stabilizer G y)) → (∀ y : Y, r • y ≠ y) → ∀ y : Y, stabilizer G y ⊓ N = ⊥)
    (hbind : ∀ (Y : Type u) [MulAction G Y] (S : SimpleGraph Y), IsFreeOnEdges G S →
      ∀ σ : V → Y, (∀ (g : G) v, σ (g • v) = g • σ v) → ∀ y : Y, r • y = y →
        ∃ z : Y, ∀ g : G, g • z = z)
    {T : SimpleGraph V} (hT : IsFreeOnEdges G T) (hP : ∀ v : V, P (stabilizer G v))
    (R : List (V × V)) (hR : ∀ ⦃x y⦄, T.Adj x y → ∃ p ∈ R, ∃ g : G, s(g • p.1, g • p.2) = s(x, y))
    (hT' : T'.IsTree) (hadj' : ∀ (g : G) ⦃x y⦄, T'.Adj x y → T'.Adj (g • x) (g • y))
    (hN : ∀ n ∈ N, ∀ x : W, n • x = x)
    (hedge' : ∀ ⦃g : G⦄ ⦃x y⦄, T'.Adj x y → s(g • x, g • y) = s(x, y) → g ∈ N)
    (f : V → W) (hf : ∀ (g : G) v, f (g • v) = g • f v) :
    ∃ z : W, ∀ g : G, g • z = z := by
  classical
  let wt : W → W → ℕ := fun a b => 2 * T'.dist a b - 1
  have hwt : ∀ (g : G) a b, wt (g • a) (g • b) = wt a b := fun g a b => by
    simp [wt, dist_smul hadj' hT'.connected]
  suffices key : ∀ (n : ℕ) (V₂ : Type u) [MulAction G V₂] (T₂ : SimpleGraph V₂),
      IsFreeOnEdges G T₂ → (∀ v : V₂, P (stabilizer G v)) →
      ∀ σ : V → V₂, (∀ (g : G) v, σ (g • v) = g • σ v) →
      ∀ f₂ : V₂ → W, (∀ (g : G) v, f₂ (g • v) = g • f₂ v) →
      ∀ R₂ : List (V₂ × V₂),
        (∀ ⦃x y⦄, T₂.Adj x y → ∃ p ∈ R₂, ∃ g : G, s(g • p.1, g • p.2) = s(x, y)) →
        (R₂.map fun p => wt (f₂ p.1) (f₂ p.2)).sum ≤ n → ∃ z : W, ∀ g : G, g • z = z from
    key _ V T hT hP id (fun _ _ => rfl) f hf R hR le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V₂ _ T₂ hT₂ hP₂ σ hσ f₂ hf₂ R₂ hR₂ hn
  -- the weight of an edge is that of the listed edge of its orbit
  have hwtR : ∀ {p : V₂ × V₂} {x y}, (∃ g : G, s(g • p.1, g • p.2) = s(x, y)) →
      wt (f₂ p.1) (f₂ p.2) = wt (f₂ x) (f₂ y) := by
    rintro p x y ⟨g, hg⟩
    rcases Sym2.eq_iff.1 hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hf₂, hf₂, hwt]
    · rw [hf₂, hf₂, hwt]
      simp [wt, T'.dist_comm]
  by_cases hlong : ∃ x b, T₂.Adj x b ∧ 2 ≤ T'.dist (f₂ x) (f₂ b)
  · -- subdivide
    obtain ⟨x, b, hxb, hd⟩ := hlong
    obtain ⟨q, hq⟩ := hT'.connected.exists_walk_length_eq_dist (f₂ x) (f₂ b)
    obtain ⟨c, hxc, q, rfl⟩ :=
      Walk.exists_eq_cons_of_ne (fun h => by rw [h, SimpleGraph.dist_self] at hd; omega) q
    have hc1 : T'.dist (f₂ x) c = 1 := dist_eq_one_iff_adj.2 hxc
    have hc2 : T'.dist c (f₂ b) + 1 ≤ T'.dist (f₂ x) (f₂ b) := by
      rw [← hq, Walk.length_cons]
      exact Nat.add_le_add_right (dist_le q) 1
    have hpend := hT₂.pendant x
    set T₁ := SimpleGraph.fromRel fun p q : V₂ ⊕ G =>
      (∃ a c, T₂.Adj a c ∧ p = .inl a ∧ q = .inl c) ∨ ∃ g : G, p = .inl (g • x) ∧ q = .inr g
      with hT₁
    have hcut : (cutOrbit G T₁ (Sum.inl x) (Sum.inl b)).Reachable
        (Sum.inl x : V₂ ⊕ G) (Sum.inr 1) := by
      refine Adj.reachable (cutOrbit_adj.2 ⟨?_, fun g hg => ?_⟩)
      · simp [hT₁]
      · simp at hg
    have hpend' : T₁.Adj (.inl x) (.inl b) := by
      simp [hT₁, hxb, hxb.ne]
    have hT₃ := hpend.reattach hpend' hcut
    let f₃ : V₂ ⊕ G → W := Sum.elim f₂ fun g => g • c
    have hf₃ : ∀ (g : G) v, f₃ (g • v) = g • f₃ v := by
      rintro g (v | h)
      exacts [hf₂ g v, mul_smul g h c]
    let move : V₂ × V₂ → (V₂ ⊕ G) × (V₂ ⊕ G) := fun p =>
      if ∃ g : G, s(g • p.1, g • p.2) = s(x, b) then (.inr 1, .inl b) else (.inl p.1, .inl p.2)
    refine ih _ ?_ (V₂ ⊕ G) _ hT₃ ?_ (fun v => .inl (σ v)) (fun g v => by simp [hσ]) f₃ hf₃
      ((Sum.inl x, Sum.inr 1) :: R₂.map move) ?_ le_rfl
    · -- the weight drops
      refine lt_of_lt_of_le ?_ hn
      obtain ⟨p₀, hp₀, hg₀⟩ := hR₂ hxb
      have hle : ∀ p ∈ R₂, wt (f₃ (move p).1) (f₃ (move p).2) +
          (if ∃ g : G, s(g • p.1, g • p.2) = s(x, b) then 2 else 0) ≤ wt (f₂ p.1) (f₂ p.2) := by
        intro p _
        by_cases hp : ∃ g : G, s(g • p.1, g • p.2) = s(x, b)
        · simp only [move, if_pos hp, hwtR hp, f₃, Sum.elim_inl, Sum.elim_inr, one_smul, wt]
          omega
        · simp only [move, if_neg hp]
          simp [f₃]
      have h2 := List.sum_le_sum hle
      rw [List.sum_map_add] at h2
      have h3 : 2 ≤ (R₂.map fun p =>
          if ∃ g : G, s(g • p.1, g • p.2) = s(x, b) then 2 else 0).sum :=
        List.single_le_sum (fun _ _ => Nat.zero_le _) _
          (List.mem_map.2 ⟨p₀, hp₀, by rw [if_pos hg₀]⟩)
      simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def] at h2 ⊢
      simp only [f₃, Sum.elim_inl, Sum.elim_inr, one_smul, wt] at h2 h3 ⊢
      omega
    · rintro (v | g)
      · convert hP₂ v using 1
        ext g
        simp [mem_stabilizer_iff]
      · convert hbot using 1
        ext h
        simp [mem_stabilizer_iff]
    · intro p q hpq
      rcases hpq with hpq | hpq
      · obtain ⟨hadj, hoff⟩ := cutOrbit_adj.1 hpq
        obtain ⟨-, hpq'⟩ := (fromRel_adj _ _ _).1 hadj
        suffices ∀ p q : V₂ ⊕ G, ((∃ a c, T₂.Adj a c ∧ p = .inl a ∧ q = .inl c) ∨
            ∃ g : G, p = .inl (g • x) ∧ q = .inr g) →
            (∀ g : G, s(g • Sum.inl x, g • Sum.inl b) ≠ s(p, q)) →
            ∃ e ∈ (Sum.inl x, Sum.inr 1) :: R₂.map move,
              ∃ g : G, s(g • e.1, g • e.2) = s(p, q) by
          rcases hpq' with h | h
          · exact this p q h hoff
          · rw [Sym2.eq_swap]
            exact this q p h fun g hg => hoff g (hg.trans Sym2.eq_swap)
        rintro p q (⟨a, c', hac, rfl, rfl⟩ | ⟨g, rfl, rfl⟩) hoff
        · obtain ⟨e, he, g, hg⟩ := hR₂ hac
          refine ⟨move e, List.mem_cons_of_mem _ (List.mem_map_of_mem he), g, ?_⟩
          have hno : ¬ ∃ k : G, s(k • e.1, k • e.2) = s(x, b) := by
            rintro ⟨k, hk⟩
            refine hoff (g * k⁻¹) ?_
            have h1 : s((g * k⁻¹) • x, (g * k⁻¹) • b) = s(g • e.1, g • e.2) := by
              simpa [mul_smul] using (smul_sym2_eq (g := g * k⁻¹) hk).symm
            simpa using congrArg (Sym2.map (Sum.inl : V₂ → V₂ ⊕ G)) (h1.trans hg)
          simp only [move, if_neg hno]
          simpa using congrArg (Sym2.map (Sum.inl : V₂ → V₂ ⊕ G)) hg
        · exact ⟨_, List.mem_cons_self, g, by simp⟩
      · obtain ⟨e, he, hg⟩ := hR₂ hxb
        obtain ⟨-, ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩⟩ := (fromRel_adj _ _ _).1 hpq
        · exact ⟨move e, List.mem_cons_of_mem _ (List.mem_map_of_mem he), k,
            by simp only [move, if_pos hg, Sum.smul_inl, Sum.smul_inr]⟩
        · exact ⟨move e, List.mem_cons_of_mem _ (List.mem_map_of_mem he), k,
            by simp only [move, if_pos hg]; simp⟩
  · -- collapse the edges with one image
    simp only [not_exists, not_and, not_le] at hlong
    let Z : SimpleGraph V₂ :=
      { Adj := fun x y => T₂.Adj x y ∧ f₂ x = f₂ y
        symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun x h => h.1.ne rfl⟩ }
    have hZT : Z ≤ T₂ := fun x y h => h.1
    have hZ : ∀ (g : G) ⦃x y⦄, Z.Adj x y → Z.Adj (g • x) (g • y) := fun g x y h =>
      ⟨hT₂.adj g h.1, by rw [hf₂, hf₂, h.2]⟩
    have hone : ∀ {x y}, T₂.Adj x y → ¬ Z.Adj x y → T'.Adj (f₂ x) (f₂ y) := fun {x y} h hn => by
      have hne : f₂ x ≠ f₂ y := fun he => hn ⟨h, he⟩
      have := hT'.connected.pos_dist_of_ne hne
      have := hlong x y h
      exact dist_eq_one_iff_adj.1 (by omega)
    obtain ⟨Y, _, π, S, hS, hπs, hπ, hπeq, hSu, hSd⟩ := hT₂.exists_collapse hZT hZ
    have hconst : ∀ {x y}, π x = π y → f₂ x = f₂ y := fun {x y} h => by
      suffices ∀ (p q : V₂), Z.Walk p q → f₂ p = f₂ q from this x y ((hπeq x y).1 h).some
      intro p q w
      induction w with
      | nil => rfl
      | cons h _ ih => exact h.2.trans ih
    let fY : Y → W := fun y => f₂ (Function.surjInv hπs y)
    have hfY : ∀ x, fY (π x) = f₂ x := fun x => hconst (Function.surjInv_eq hπs _)
    by_cases hfix : ∃ y : Y, r • y = y
    · obtain ⟨y, hy⟩ := hfix
      obtain ⟨z, hz⟩ := hbind Y S hS (fun v => π (σ v)) (fun g v => by simp [hσ, hπ]) y hy
      obtain ⟨x, rfl⟩ := hπs z
      exact ⟨f₂ x, fun g => by rw [← hf₂, ← hfY, hπ, hz, hfY]⟩
    simp only [not_exists] at hfix
    have hPY : ∀ y : Y, P (stabilizer G y) := fun y => by
      obtain ⟨x₀, rfl⟩ := hπs y
      obtain ⟨F, _, ι, SF, hSF, hι, hιπ, hιg⟩ := hT₂.fibre hZT hZ hπ hπeq x₀
      refine hPtree _ F SF hSF fun z => ?_
      convert hP₂ (ι z) using 1
      ext g
      simp only [Subgroup.mem_map, mem_stabilizer_iff]
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact (hιg g z).symm.trans (congrArg ι hg)
      · intro hg
        refine ⟨⟨g, mem_stabilizer_iff.2 ?_⟩, hι ((hιg _ z).trans hg), rfl⟩
        rw [← hιπ z, ← hπ, hg]
    by_cases hfold : ∀ y a b, S.Adj y a → S.Adj y b → fY a = fY b → a = b
    · -- without folds the map is injective, so `r` fixes a point
      obtain ⟨y⟩ := hS.isTree.connected.nonempty
      let φ : S →g T' := ⟨fY, fun {p q} h => by
        obtain ⟨x, x', h1, h2, rfl, rfl⟩ := hSd h
        rw [hfY, hfY]
        exact hone h1 h2⟩
      refine absurd (injective_of_locally_injective hS.isTree.connected hT'.2 φ hfold ?_) (hfix y)
      show fY (r • y) = fY y
      obtain ⟨x, rfl⟩ := hπs y
      rw [← hπ, hfY, hfY, hf₂, hN r hr]
    · simp only [not_forall] at hfold
      obtain ⟨y, ya, yb, hya, hyb, hfab, hne⟩ := hfold
      obtain ⟨a, a', haa, hna, rfl, rfl⟩ := hSd hya
      obtain ⟨b, b', hbb, hnb, hπb, rfl⟩ := hSd hyb
      rw [hfY, hfY] at hfab
      have hab : f₂ b = f₂ a := hconst hπb
      by_cases horb : ∃ g : G, s(g • b, g • b') = s(a, a')
      · -- one orbit: the two differ by an element of `N` fixing the point
        obtain ⟨g, hg⟩ := horb
        exfalso
        have hgN : g ∈ N := hedge' (hone hbb hnb) <| by
          rw [← hf₂, ← hf₂]
          exact (congrArg (Sym2.map f₂) hg).trans (by simp [hab, hfab])
        rcases Sym2.eq_iff.1 hg with ⟨h1, h2⟩ | ⟨h1, -⟩
        · have hgy : g ∈ stabilizer G (π a) := mem_stabilizer_iff.2 <| by
            rw [← hπb, ← hπ, h1, hπb]
          have := (Subgroup.mem_bot).1 (hfree Y S hS hPY hfix (π a) ▸ Subgroup.mem_inf.2 ⟨hgy, hgN⟩)
          subst this
          rw [one_smul] at h2
          exact hne (congrArg π h2.symm)
        · refine (hone haa hna).ne ?_
          rw [← hab, ← hN g hgN (f₂ b), ← hf₂, h1]
      · -- two orbits: the second is attached to the far end of the first
        have hcut : (cutOrbit G T₂ b b').Reachable b a' := by
          have hle : Z ≤ cutOrbit G T₂ b b' := fun p q hpq => cutOrbit_adj.2
            ⟨hpq.1, fun g hg => (hone hbb hnb).ne <| MulAction.injective g <| by
              rcases Sym2.eq_iff.1 hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · show g • f₂ b = g • f₂ b'
                rw [← hf₂, ← hf₂, h1, h2, hpq.2]
              · show g • f₂ b = g • f₂ b'
                rw [← hf₂, ← hf₂, h1, h2, hpq.2]⟩
          refine (((hπeq _ _).1 hπb).mono hle).trans (Adj.reachable (cutOrbit_adj.2 ⟨haa, ?_⟩))
          exact fun g hg => horb ⟨g, hg⟩
        let move : V₂ × V₂ → V₂ × V₂ := fun p =>
          if ∃ g : G, s(g • p.1, g • p.2) = s(b, b') then (a', b') else p
        refine ih _ ?_ V₂ _ (hT₂.reattach hbb hcut) hP₂ σ hσ f₂ hf₂ (R₂.map move) ?_ le_rfl
        · refine lt_of_lt_of_le ?_ hn
          rw [List.map_map]
          have hb1 : wt (f₂ b) (f₂ b') = 1 := by
            simp [wt, dist_eq_one_iff_adj.2 (hone hbb hnb)]
          refine List.sum_lt_sum _ _ (fun p _ => ?_) ?_
          · by_cases hp : ∃ g : G, s(g • p.1, g • p.2) = s(b, b')
            · simp only [Function.comp, move, if_pos hp]
              simp [wt, hfab]
            · simp only [Function.comp, move, if_neg hp]
              exact le_rfl
          · obtain ⟨p, hp, hg⟩ := hR₂ hbb
            refine ⟨p, hp, ?_⟩
            simp only [Function.comp, move, if_pos hg, hwtR hg, hb1]
            simp [wt, hfab]
        · intro p q hpq
          rcases hpq with hpq | hpq
          · obtain ⟨hadj, hoff⟩ := cutOrbit_adj.1 hpq
            obtain ⟨e, he, g, hg⟩ := hR₂ hadj
            refine ⟨move e, List.mem_map_of_mem he, g, ?_⟩
            have hno : ¬ ∃ k : G, s(k • e.1, k • e.2) = s(b, b') := by
              rintro ⟨k, hk⟩
              refine hoff (g * k⁻¹) (Eq.trans ?_ hg)
              simpa [mul_smul] using (smul_sym2_eq (g := g * k⁻¹) hk).symm
            simp only [move, if_neg hno]
            exact hg
          · obtain ⟨e, he, hg⟩ := hR₂ hbb
            obtain ⟨-, ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩⟩ := (fromRel_adj _ _ _).1 hpq
            · exact ⟨move e, List.mem_map_of_mem he, k, by simp only [move, if_pos hg]⟩
            · exact ⟨move e, List.mem_map_of_mem he, k,
                by simp only [move, if_pos hg]; exact Sym2.eq_swap⟩

end TreeAction
