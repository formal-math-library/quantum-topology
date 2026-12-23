/-
Combination over acylindrical trees.
-/
import Canon.Lemmas.GroupTheory.Quasiconvex.Enlargement.Full
import Canon.Lemmas.GroupTheory.TreeSeparability.Finite

/-!
# Combination over acylindrical trees

A word-hyperbolic group acts cofinitely without inversions on a tree. The node stabilisers are
quasiconvex with separable quasiconvex subgroups, and two edges at a node have finite common
stabiliser. Suppose that finitely many subgroups of finite index of node stabilisers always
contain the members of an equivariant family of subgroups of finite index that agree on edges.
Then all quasiconvex subgroups are separable.

A quasiconvex subgroup missing an element is first enlarged, one edge at a time, so that it meets
each edge of its spanned subtree in finite index; separation over the tree then applies.

## Main results

* `SimpleGraph.IsTree.exists_spanning_enlargement`
* `SimpleGraph.IsTree.hasSeparableQuasiconvexSubgroups`
-/

open MulAction Subgroup

namespace SimpleGraph.IsTree

variable {G α : Type*} [Group G] [MulAction G α] {T : SimpleGraph α}

section

variable (hT : T.IsTree) (hadj : ∀ (g : G) a b, T.Adj a b → T.Adj (g • a) (g • b))

include hT hadj in
/-- A group fixing two distinct nodes fixes the first two steps between them. -/
theorem exists_fixed_first_step {a b : α} (hne : a ≠ b) :
    ∃ c, T.Adj a c ∧ (∀ g : G, g • a = a → g • b = b → g • c = c) ∧
      (c = b ∨ ∃ e, T.Adj c e ∧ e ≠ a ∧ ∀ g : G, g • a = a → g • b = b → g • e = e) := by
  obtain ⟨p, hp, -⟩ := hT.existsUnique_path a b
  have hfix : ∀ g : G, g • a = a → g • b = b → ∀ x ∈ p.support, g • x = x := fun g ha hb => by
    let f : T →g T := ⟨(g • ·), fun h => hadj g _ _ h⟩
    have heq : (p.map f).copy ha hb = p :=
      congrArg Subtype.val ((hT.isAcyclic.subsingleton_path a b).elim
        ⟨_, (Walk.isPath_copy _ ha hb).2 (hp.map (MulAction.injective g))⟩ ⟨_, hp⟩)
    have hs : p.support.map f = p.support.map id := by
      have := congrArg Walk.support heq
      simpa using this
    exact fun x hx => List.map_inj_left.1 hs x hx
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ c _ hac p =>
    refine ⟨c, hac, fun g ha hb => hfix g ha hb c (by simp), ?_⟩
    cases p with
    | nil => exact Or.inl rfl
    | @cons _ e _ hce p =>
      refine Or.inr ⟨e, hce, fun h => ?_, fun g ha hb => hfix g ha hb e (by simp)⟩
      subst h
      rw [Walk.cons_isPath_iff] at hp
      exact hp.2 (by simp)

variable (hinv : ∀ (g : G) a b, T.Adj a b → g • a = b → g • b ≠ a)
  (hacyl : ∀ a b c, T.Adj a b → T.Adj a c → b ≠ c →
    ((stabilizer G a ⊓ stabilizer G b ⊓ stabilizer G c : Subgroup G) : Set G).Finite)

include hT hadj hinv hacyl in
/-- Two edges of one orbit have finite common stabiliser. -/
theorem finite_inf_stabilizer_orbit {d : α × α} (hd : T.Adj d.1 d.2) {p q : orbit G d}
    (hpq : p ≠ q) :
    ((stabilizer G p ⊓ stabilizer G q : Subgroup G) : Set G).Finite := by
  obtain ⟨⟨x, y⟩, g, hg⟩ := p
  obtain ⟨⟨x', y'⟩, g', hg'⟩ := q
  simp only [Prod.smul_def, Prod.mk.injEq] at hg hg'
  have hxy : T.Adj x y := hg.1 ▸ hg.2 ▸ hadj g _ _ hd
  have hxy' : T.Adj x' y' := hg'.1 ▸ hg'.2 ▸ hadj g' _ _ hd
  have key : ∀ z, z ≠ x → z ≠ y → ∃ a b c, T.Adj a b ∧ T.Adj a c ∧ b ≠ c ∧
      ∀ h : G, h • x = x → h • y = y → h • z = z → h • a = a ∧ h • b = b ∧ h • c = c := by
    intro z hzx hzy
    obtain ⟨c, hxc, hc, hc'⟩ := exists_fixed_first_step hT hadj (G := G) hzx.symm
    by_cases hcy : c = y
    · subst hcy
      obtain ⟨e', hce', hxe', he'⟩ := hc'.resolve_left hzy.symm
      exact ⟨c, x, e', hxy.symm, hce', hxe'.symm, fun h hx hy hz => ⟨hy, hx, he' h hx hz⟩⟩
    · exact ⟨x, y, c, hxy, hxc, Ne.symm hcy, fun h hx hy hz => ⟨hx, hy, hc h hx hz⟩⟩
  have hz : ∃ z, (z = x' ∨ z = y') ∧ z ≠ x ∧ z ≠ y := by
    by_contra hno
    simp only [not_exists, not_and, ne_eq, not_not] at hno
    have h1 := hno x' (Or.inl rfl)
    have h2 := hno y' (Or.inr rfl)
    by_cases hx : x' = x
    · subst hx
      exact hpq (Subtype.ext (Prod.ext rfl (h2 hxy'.ne').symm))
    · obtain rfl := h1 hx
      obtain rfl : y' = x := by
        by_contra h
        exact hxy'.ne' (h2 h)
      exact hinv (g' * g⁻¹) _ _ hxy'.symm (by simp [mul_smul, ← hg.1, hg'.1])
        (by simp [mul_smul, ← hg.2, hg'.2])
  obtain ⟨z, hz', hzx, hzy⟩ := hz
  obtain ⟨a, b, c, hab, hac, hbc, hfix⟩ := key z hzx hzy
  refine (hacyl a b c hab hac hbc).subset fun h hh => ?_
  have h1 : h • x = x ∧ h • y = y := by
    simpa [Subtype.ext_iff, Prod.ext_iff] using mem_stabilizer_iff.1 hh.1
  have h2 : h • x' = x' ∧ h • y' = y' := by
    simpa [Subtype.ext_iff, Prod.ext_iff] using mem_stabilizer_iff.1 hh.2
  obtain ⟨ha, hb, hc⟩ := hfix h h1.1 h1.2 (by rcases hz' with rfl | rfl; exacts [h2.1, h2.2])
  exact ⟨⟨ha, hb⟩, hc⟩

/-- The stabiliser of an edge as a point of its orbit. -/
theorem stabilizer_orbit_pair (d : α × α) :
    stabilizer G (⟨d, mem_orbit_self d⟩ : orbit G d) = stabilizer G d.1 ⊓ stabilizer G d.2 :=
  SetLike.ext fun g => by simp [Subtype.ext_iff, Prod.ext_iff]

variable {S : Set G} (hG : Group.IsWordHyperbolic G) (hS : closure S = ⊤) (hfin : S.Finite)
  (hqc : ∀ a : α, (stabilizer G a).IsQuasiconvex S)
  (hgood : ∀ a : α, Group.HasSeparableQuasiconvexSubgroups (stabilizer G a))

include hT hadj hinv hacyl hG hS hfin hqc hgood in
/-- **Enlargement along the spanned subtree.** A quasiconvex subgroup missing `g` has a
quasiconvex enlargement missing `g` that still keeps the component spanned by the given edges and
meets their stabilisers in finite index. -/
theorem exists_spanning_enlargement {H : Subgroup G} (hH : H.IsQuasiconvex S) {g : G}
    (hg : g ∉ H) {E : Set (α × α)} (hE : E.Finite) (hET : ∀ d ∈ E, T.Adj d.1 d.2) {v : α}
    (hvE : ∀ L : Subgroup G, ∀ d ∈ E, (translateGraph L E).Reachable v d.1)
    (hvH : ∀ l ∈ H, (translateGraph H E).Reachable v (l • v)) :
    ∃ L : Subgroup G, H ≤ L ∧ L.IsQuasiconvex S ∧ g ∉ L ∧
      (∀ l ∈ L, (translateGraph L E).Reachable v (l • v)) ∧
      ∀ d ∈ E, L.relIndex (stabilizer G d.1 ⊓ stabilizer G d.2) ≠ 0 := by
  classical
  obtain ⟨k, hk⟩ := exists_isCentredHyperbolic_mulCayley hG hfin hS
  suffices key : ∀ F : Finset (α × α), (∀ d ∈ F, d ∈ E) → ∃ L : Subgroup G,
      H ≤ L ∧ L.IsQuasiconvex S ∧ g ∉ L ∧
      (∀ l ∈ L, (translateGraph L E).Reachable v (l • v)) ∧
      ∀ d ∈ F, L.relIndex (stabilizer G d.1 ⊓ stabilizer G d.2) ≠ 0 by
    obtain ⟨L, h1, h2, h3, h4, h5⟩ := key hE.toFinset fun d hd => hE.mem_toFinset.1 hd
    exact ⟨L, h1, h2, h3, h4, fun d hd => h5 d (hE.mem_toFinset.2 hd)⟩
  intro F
  induction F using Finset.induction_on with
  | empty => exact fun _ => ⟨H, le_rfl, hH, hg, hvH, by simp⟩
  | @insert d F _ ih =>
    intro hF
    obtain ⟨L, hHL, hL, hgL, hvL, hLF⟩ := ih fun e he => hF e (Finset.mem_insert_of_mem he)
    by_cases hd0 : L.relIndex (stabilizer G d.1 ⊓ stabilizer G d.2) ≠ 0
    · refine ⟨L, hHL, hL, hgL, hvL, fun e he => ?_⟩
      rcases Finset.mem_insert.1 he with rfl | he
      exacts [hd0, hLF e he]
    have hdE := hF d (Finset.mem_insert_self d F)
    let o : orbit G d := ⟨d, mem_orbit_self d⟩
    have hqo : ∀ p : orbit G d, (stabilizer G p).IsQuasiconvex S := fun p => by
      have : stabilizer G p = stabilizer G p.1.1 ⊓ stabilizer G p.1.2 :=
        SetLike.ext fun g => by simp [Subtype.ext_iff, Prod.ext_iff]
      rw [this]
      exact (hqc _).inf hS hfin hk (hqc _)
    have : Subsingleton (orbitRel.Quotient G (orbit G d)) :=
      (pretransitive_iff_subsingleton_quotient G _).1 inferInstance
    obtain ⟨M, hM⟩ := exists_amalgam_bound hG hS hfin hqo
      (fun p q => finite_inf_stabilizer_orbit hT hadj hinv hacyl (hET d hdE)) hL hgL o
    -- the stabiliser of the edge has separable quasiconvex subgroups
    have hsepo : Group.HasSeparableQuasiconvexSubgroups (stabilizer G o) := by
      have hle : stabilizer G o ≤ stabilizer G d.1 := by
        rw [stabilizer_orbit_pair]; exact inf_le_left
      obtain ⟨T₁, hT₁, hT₁g, -⟩ := (hqc d.1).exists_comparison hS hfin
      have hh := (hqc d.1).isWordHyperbolic hG hS hfin
      have hq := (hqo o).subgroupOf hG hS hfin (hqc d.1) hle hT₁ hT₁g
      exact ((hgood d.1).subgroup hh hT₁ hT₁g hq).of_mulEquiv (hq.isWordHyperbolic hh hT₁g hT₁)
        (subgroupOfEquivOfLe hle)
    obtain ⟨A, hAP, hDA, hidx, hlong⟩ := hL.exists_deep_piece hG hS hfin (hqo o) hsepo M
    obtain ⟨hJ, hgJ, -⟩ := hM A hAP hDA hidx hlong
    refine ⟨L ⊔ A, hHL.trans le_sup_left, hJ, hgJ, fun l hl => ?_, fun e he => ?_⟩
    · refine translateGraph_reachable_of_closure (X := (L : Set G) ∪ A)
        (by rw [Subgroup.closure_union, closure_eq, closure_eq])
        (Set.union_subset (le_sup_left (a := L)) (le_sup_right (b := A))) (fun x hx => ?_) hl
      rcases hx with hx | hx
      · exact (hvL x hx).mono (translateGraph_mono le_sup_left E)
      · have hfix : x • d.1 = d.1 := by
          have := hAP hx
          rw [stabilizer_orbit_pair] at this
          exact this.1
        have h1 := hvE (L ⊔ A) d hdE
        have h2 := translateGraph_reachable_smul (le_sup_right (a := L) hx) h1
        rw [hfix] at h2
        exact h1.trans h2.symm
    · rcases Finset.mem_insert.1 he with rfl | he
      · rw [← stabilizer_orbit_pair]
        exact fun h => hidx (relIndex_eq_zero_of_le_left le_sup_right h)
      · exact fun h => hLF e he (relIndex_eq_zero_of_le_left le_sup_left h)

variable [Finite (orbitRel.Quotient G α)]
  (hloc : ∀ a, ∃ B : Set α, B.Finite ∧ ∀ b, T.Adj a b → ∃ g : G, g • a = a ∧ g • b ∈ B)
  (hcompat : ∀ D : Set (α × Subgroup G), D.Finite →
    (∀ d ∈ D, d.2.relIndex (stabilizer G d.1) ≠ 0) →
    ∃ M : α → Subgroup G, (∀ a, M a ≤ stabilizer G a) ∧
      (∀ a, (M a).relIndex (stabilizer G a) ≠ 0) ∧
      (∀ (g : G) a, ∀ x ∈ M a, g * x * g⁻¹ ∈ M (g • a)) ∧
      (∀ a b, T.Adj a b → ∀ x ∈ M a, x • b = b → x ∈ M b) ∧ ∀ d ∈ D, M d.1 ≤ d.2)

include hT hadj hinv hacyl hG hqc hgood hloc hcompat hS hfin in
/-- **Combination.** Quasiconvex subgroups are separable in a word-hyperbolic group acting
acylindrically on a tree whose node stabilisers are quasiconvex with separable quasiconvex
subgroups, given deep compatible families of subgroups of finite index of the node stabilisers. -/
theorem hasSeparableQuasiconvexSubgroups : Group.HasSeparableQuasiconvexSubgroups G := by
  classical
  refine Group.HasSeparableQuasiconvexSubgroups.of_generatingSet hG hfin hS fun H hH g hg => ?_
  obtain ⟨k, hk⟩ := exists_isCentredHyperbolic_mulCayley hG hfin hS
  obtain ⟨R, hR, hRg, -⟩ := hH.exists_comparison hS hfin
  obtain ⟨v⟩ := hT.connected.nonempty
  obtain ⟨E, hE, hET, hEv, hvE⟩ :=
    exists_finite_spanning hT ((hR.image H.subtype).insert g) v
  have hclosure : closure (H.subtype '' R) = H := by
    rw [← MonoidHom.map_closure, hRg, ← MonoidHom.range_eq_map, range_subtype]
  have hvH : ∀ l ∈ H, (translateGraph H E).Reachable v (l • v) := fun l hl =>
    translateGraph_reachable_of_closure hclosure.ge
      (fun x hx => hclosure.le (subset_closure hx))
      (fun x hx => hEv H x (Set.mem_insert_of_mem g hx)) hl
  obtain ⟨L, hHL, hL, hgL, hvL, hfull⟩ :=
    exists_spanning_enlargement hT hadj hinv hacyl hG hS hfin hqc hgood hH hg hE hET hvE hvH
  have hdeep : ∀ D : Set (α × Subgroup G), D.Finite →
      (∀ d ∈ D, d.2.relIndex (stabilizer G d.1) ≠ 0) →
      ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ ∀ d ∈ D, N ⊓ stabilizer G d.1 ≤ d.2 := by
    intro D hD hDi
    obtain ⟨M, hM, hMi, hMc, hMe, hMD⟩ := hcompat D hD hDi
    obtain ⟨N, hN, hN', hNM⟩ := hT.exists_normal_of_compatible hadj hinv hloc hM hMi hMc hMe
    exact ⟨N, hN, hN', fun d hd => (hNM d.1).trans (hMD d hd)⟩
  obtain ⟨K, hK, hLK, hgK⟩ := exists_finiteIndex_of_spanned hT hadj hinv hloc hdeep hE hET hvL hfull
    (fun a => by
      obtain ⟨T₁, hT₁, hT₁g, -⟩ := (hqc a).exists_comparison hS hfin
      exact hgood a T₁ hT₁ hT₁g _
        ((hL.inf hS hfin hk (hqc a)).subgroupOf hG hS hfin (hqc a) inf_le_right hT₁ hT₁g))
    (hEv L g (Set.mem_insert g _)) hgL
  exact ⟨K, hK, hHL.trans hLK, hgK⟩

end

end SimpleGraph.IsTree
