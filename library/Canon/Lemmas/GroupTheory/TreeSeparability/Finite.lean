/-
Separability in groups acting on trees with finite edge stabilisers.
-/
import Canon.GroupTheory.SubgroupSeparable
import Canon.Lemmas.GroupTheory.TreeSeparability.Points
import Mathlib.GroupTheory.Finiteness
import Mathlib.Tactic.Group

/-!
# Separability over trees

Let a group act cofinitely without inversions on a tree. A subgroup keeping a connected set of
nodes with finitely many orbits is separated from an element if it meets the edge stabilisers
there in finite index and the node stabilisers in separable subgroups, provided finitely many
subgroups of finite index of node stabilisers contain the intersections with some normal subgroup
of finite index. With finite edge stabilisers and residually finite node stabilisers this holds,
so finitely generated subgroups meeting node stabilisers in separable subgroups are separable and
the group is residually finite.

Over the nodes of the subgroup a partial local system on copies of cosets is laid out so that the
wanted element moves a class that the subgroup, up to finite index, fixes; it extends to a local
system, whose kernel separates.

## Main results

* `SimpleGraph.IsTree.exists_finiteIndex_of_spanned`
* `SimpleGraph.IsTree.isSeparable_of_fg`
* `SimpleGraph.IsTree.residuallyFinite`
-/

open MulAction

namespace SimpleGraph.IsTree

variable {G α : Type*} [Group G] [MulAction G α] {T : SimpleGraph α}

section

variable (hT : T.IsTree) (hadj : ∀ (g : G) a b, T.Adj a b → T.Adj (g • a) (g • b))
  (hinv : ∀ (g : G) a b, T.Adj a b → g • a = b → g • b ≠ a)
  [Finite (orbitRel.Quotient G α)]
  (hloc : ∀ a, ∃ B : Set α, B.Finite ∧ ∀ b, T.Adj a b → ∃ g : G, g • a = a ∧ g • b ∈ B)

include hT hadj hinv hloc in
/-- **Separation from a normal subgroup.** A normal subgroup `N` of finite index lets one separate
`g` from `L` when it is deep with respect to the set of nodes `s` of `L`: an element of `N` moving
an edge of `s` to another at one node is in `L`, and `g` is not in `L` times the elements of `N`
fixing `v`. -/
theorem exists_finiteIndex_of_deep {L : Subgroup G} {s : Set α} (hs : (T.induce s).Connected)
    (hsL : ∀ l ∈ L, ∀ a ∈ s, l • a ∈ s)
    (hsfin : ∃ F : Set α, F.Finite ∧ ∀ a ∈ s, ∃ l ∈ L, l • a ∈ F)
    {g : G} {v : α} (hv : v ∈ s) (hgv : g • v ∈ s) {N : Subgroup G} [N.Normal] [N.FiniteIndex]
    (hmove : ∀ a ∈ s, ∀ b ∈ s, ∀ b' ∈ s, T.Adj a b → T.Adj a b' → ∀ k ∈ N,
      k • a = a → k • b = b' → k ∈ L)
    (hg : ∀ k ∈ N, k • v = v → g * k⁻¹ ∉ L) :
    ∃ M : Subgroup G, M.FiniteIndex ∧ L ≤ M ∧ g ∉ M := by
  classical
  obtain ⟨F, hF, hFcov⟩ := hsfin
  -- the part of `L` in `N` has finitely many orbits on `s`
  let L' := L ⊓ N
  let cl : s → orbitRel.Quotient L' α := fun a => Quotient.mk'' (a : α)
  have hcl : Finite (Set.range cl) := by
    have : Finite (L ⧸ N.subgroupOf L) := inferInstance
    have := hF.to_subtype
    refine (((Set.finite_range fun p : F × (L ⧸ N.subgroupOf L) =>
      (Quotient.mk'' ((p.2.out : G)⁻¹ • (p.1 : α)) : orbitRel.Quotient L' α))).subset ?_).to_subtype
    rintro _ ⟨a, rfl⟩
    obtain ⟨l, hl, hla⟩ := hFcov a a.2
    let q : L ⧸ N.subgroupOf L := QuotientGroup.mk (⟨l, hl⟩ : L)
    have hq : q.out⁻¹ * ⟨l, hl⟩ ∈ N.subgroupOf L := QuotientGroup.eq.1 (QuotientGroup.out_eq' q)
    refine ⟨(⟨l • (a : α), hla⟩, q), ?_⟩
    refine Quotient.sound' ⟨⟨(q.out : G)⁻¹ * l, L.mul_mem (L.inv_mem q.out.2) hl, ?_⟩, ?_⟩
    · simpa [Subgroup.mem_subgroupOf] using hq
    · exact mul_smul _ l (a : α)
  let e := Finite.equivFin (Set.range cl)
  -- points
  let K : orbitRel.Quotient G α → Subgroup G := fun i => N ⊓ stabilizer G i.out
  have hK : ∀ i, K i ≤ stabilizer G i.out := fun i => inf_le_right
  have hfi : ∀ i, (K i).relIndex (stabilizer G i.out) ≠ 0 := fun i => by
    rw [Subgroup.inf_relIndex_right]
    exact fun h => Subgroup.FiniteIndex.index_ne_zero (H := N.subgroupOf (stabilizer G i.out)) h
  have : Fintype (orbitRel.Quotient G α) := Fintype.ofFinite _
  let q := fun i : orbitRel.Quotient G α => (K i).relIndex (stabilizer G i.out)
  let n := Nat.card (Set.range cl)
  let m := fun i => n * ∏ j ∈ Finset.univ.erase i, q j
  have hpos : ∀ i, 1 ≤ ∏ j ∈ Finset.univ.erase i, q j := fun i =>
    Finset.prod_pos fun j _ => Nat.pos_of_ne_zero (hfi j)
  -- a point over each node of `s`, in the copy of its orbit
  have hrep : ∀ a : α, ∃ c : G, c • (Quotient.mk'' a : orbitRel.Quotient G α).out = a := fun a =>
    Quotient.exact' (Quotient.out_eq' (Quotient.mk'' a : orbitRel.Quotient G α)).symm
  choose c hc using hrep
  let base : α → Fin n → CosetPoint K m := fun a t =>
    ⟨⟨Quotient.mk'' a, ⟨(t : ℕ), t.2.trans_le (Nat.le_mul_of_pos_right n (hpos _))⟩⟩,
      QuotientGroup.mk (c a)⟩
  let num : s → Fin n := fun a => e ⟨cl a, Set.mem_range_self a⟩
  have hlift : ∀ a : s, ∃ (a₀ : α) (l : G), l ∈ L' ∧ l • a₀ = (a : α) ∧
      a₀ = (cl a).out := fun a => by
    obtain ⟨⟨l, hl⟩, h⟩ := Quotient.exact' (Quotient.out_eq' (cl a)).symm
    exact ⟨_, l, hl, h, rfl⟩
  choose a₀ lift hliftL hlifta ha₀ using hlift
  let p : s → CosetPoint K m := fun a =>
    lift a • base (a₀ a) (num a)
  have hpnode : ∀ a, cosetNode hK (p a) = a := fun a => by
    rw [cosetNode_smul, cosetNode_mk, hc, hlifta]
  -- equivariance under `L'`
  have hpL : ∀ (a b : s) (l : G), l ∈ L' → l • (a : α) = b → l • p a = p b := by
    intro a b l hl hab
    have hcl' : cl b = cl a := Quotient.sound' ⟨⟨l, hl⟩, hab⟩
    have hr : a₀ b = a₀ a := by rw [ha₀, ha₀, hcl']
    have hnum : num b = num a := congrArg e (Subtype.ext hcl')
    simp only [p]
    rw [smul_smul, hr, hnum, ← inv_smul_eq_iff, smul_smul, smul_cosetPoint_iff]
    have hfix : ((lift b)⁻¹ * (l * lift a)) • a₀ a = a₀ a := by
      rw [mul_smul, mul_smul, hlifta, hab, inv_smul_eq_iff, ← hr, hlifta]
    refine ⟨Subgroup.Normal.conj_mem' ‹_› _ ?_ _, ?_⟩
    · exact N.mul_mem (N.inv_mem (hliftL b).2) (N.mul_mem hl.2 (hliftL a).2)
    · change ((c (a₀ a))⁻¹ * ((lift b)⁻¹ * (l * lift a)) * c (a₀ a)) • _ = _
      rw [mul_smul, hc, mul_smul, hfix, inv_smul_eq_iff, hc]
  -- one copy for each orbit
  have hsame : ∀ (a b : s) (x : G), x • p a = p b → cl a = cl b := by
    intro a b x h
    obtain ⟨h1, -⟩ := Sigma.mk.inj_iff.1 h
    obtain ⟨hi, ht⟩ := Sigma.mk.inj_iff.1 h1
    have : ∀ {i j : orbitRel.Quotient G α} (u : Fin (m i)) (w : Fin (m j)),
        i = j → HEq u w → (u : ℕ) = w := by
      rintro i j u w rfl h
      exact congrArg Fin.val (eq_of_heq h)
    have hval : (num a : ℕ) = num b := this _ _ hi ht
    exact congrArg Subtype.val (e.injective (Fin.ext hval))
  -- the partial local system
  let R : CosetPoint K m → CosetPoint K m → Prop := fun b b' =>
    ∃ (x : G) (a a' : s), T.Adj (a : α) a' ∧ b = x • p a ∧ b' = x • p a'
  have hR : IsPartialSystem G T (cosetNode hK) R := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro _ _ ⟨x, a, a', h, rfl, rfl⟩
      simpa [cosetNode_smul, hpnode] using hadj x _ _ h
    · rintro _ _ ⟨x, a, a', h, rfl, rfl⟩
      exact ⟨x, a', a, h.symm, rfl, rfl⟩
    · rintro k _ _ ⟨x, a, a', h, rfl, rfl⟩
      exact ⟨k * x, a, a', h, (mul_smul k x _).symm, (mul_smul k x _).symm⟩
    · rintro _ _ _ ⟨x, a, a', h, rfl, rfl⟩ ⟨y, b, b', h', hxy, rfl⟩ hn
      rw [← inv_smul_eq_iff, smul_smul] at hxy ⊢
      obtain ⟨⟨l, hl⟩, hla⟩ := Quotient.exact' (hsame a b _ hxy).symm
      change l • (a : α) = b at hla
      have hla' : l⁻¹ • (b' : α) ∈ s := hsL _ (L.inv_mem hl.1) _ b'.2
      have hfix : (l⁻¹ * (y⁻¹ * x)) • p a = p a := by
        rw [mul_smul, hxy, inv_smul_eq_iff, hpL a b l hl hla]
      have hfixa : (l⁻¹ * (y⁻¹ * x)) • (a : α) = a := by
        simpa [cosetNode_smul, hpnode] using congrArg (cosetNode hK) hfix
      have hN : l⁻¹ * (y⁻¹ * x) ∈ N := by
        simp only [p, smul_smul] at hfix
        rw [← inv_smul_eq_iff, smul_smul, smul_cosetPoint_iff] at hfix
        have h1 := Subgroup.Normal.conj_mem ‹_› _ hfix.1 (lift a * c (a₀ a))
        convert h1 using 1
        group
      have hmoves : (l⁻¹ * (y⁻¹ * x)) • (a' : α) = l⁻¹ • (b' : α) := by
        simp only [cosetNode_smul, hpnode] at hn
        rw [mul_smul, mul_smul, hn, inv_smul_smul]
      have hmem := hmove a a.2 a' a'.2 _ hla' h
        (by simpa [← hla] using hadj l⁻¹ _ _ h') _ hN hfixa hmoves
      have := hpL a' b' (y⁻¹ * x) ?_ ?_
      · exact this
      · simpa [mul_assoc] using L'.mul_mem hl ⟨hmem, hN⟩
      · rwa [mul_smul l⁻¹, inv_smul_eq_iff, smul_inv_smul] at hmoves
  obtain ⟨S, hS⟩ := exists_localSystem_cosetPoint (m := m) hK (fun g {_ _} h => hadj g _ _ h)
    (fun g {_ _} h => hinv g _ _ h) hloc hfi (c := n * ∏ j, q j)
    (fun i => by rw [mul_assoc, Finset.prod_erase_mul _ q (Finset.mem_univ i)])
    (fun i j x _ k hk hkx => ⟨Subgroup.Normal.conj_mem' ‹_› k hk.1 x, by
      change (x⁻¹ * k * x) • _ = _
      rw [mul_smul, mul_smul, hkx, inv_smul_smul]⟩) hR
  obtain ⟨N', hN'n, hN'f, hN'⟩ := S.exists_normal_finiteIndex hT
    (Quotient.mk'' v : orbitRel.Quotient G α).out (finite_ncard_cosetFibre hK _ (hfi _)).1
  have hjoin : ∀ a b : s, S.Joined (p a) (p b) := fun a b => by
    obtain ⟨w⟩ := hs.preconnected a b
    induction w with
    | nil => exact Relation.ReflTransGen.refl
    | @cons u w _ h _ ih =>
      exact Relation.ReflTransGen.head (hS _ _ ⟨1, u, w, h, by simp⟩) ih
  refine ⟨L ⊔ N' ⊓ N, Subgroup.finiteIndex_of_le (le_sup_right : N' ⊓ N ≤ _), le_sup_left,
    fun hmem => ?_⟩
  obtain ⟨l, hl, k, hk, rfl⟩ := (Subgroup.mem_sup_of_normal_right (s := L) (t := N' ⊓ N)).1 hmem
  have hkv : k • v ∈ s := by simpa [mul_smul] using hsL _ (L.inv_mem hl) _ hgv
  have heq : k • p ⟨v, hv⟩ = p ⟨k • v, hkv⟩ := S.eq_of_joined hT.isAcyclic
    (S.joined_equivalence.trans ((hN' k).1 hk.1 _) (hjoin _ _))
    (by rw [cosetNode_smul, hpnode, hpnode])
  obtain ⟨⟨j, hj⟩, hjv⟩ := Quotient.exact' (hsame _ _ _ heq).symm
  change j • v = k • v at hjv
  refine hg (j⁻¹ * k) (N.mul_mem (N.inv_mem hj.2) hk.2)
    (by rw [mul_smul, ← hjv, inv_smul_smul]) ?_
  simpa [mul_assoc] using L.mul_mem hl hj.1

omit [Finite (orbitRel.Quotient G α)] in
/-- Whether `L` meets the stabiliser of a pair in finite index does not change along an orbit of
`L`. -/
theorem relIndex_inf_stabilizer_smul {L : Subgroup G} {x : G} (hx : x ∈ L) (a b : α) :
    L.relIndex (stabilizer G (x • a) ⊓ stabilizer G (x • b)) =
      L.relIndex (stabilizer G a ⊓ stabilizer G b) := by
  have h : L.comap (MulAut.conj x).toMonoidHom = L := by
    refine SetLike.ext fun y => ⟨fun hy => ?_, fun hy => L.mul_mem (L.mul_mem hx hy) (L.inv_mem hx)⟩
    have hy' : x * y * x⁻¹ ∈ L := hy
    simpa [mul_assoc] using L.mul_mem (L.mul_mem (L.inv_mem hx) hy') hx
  rw [stabilizer_smul_eq_stabilizer_map_conj, stabilizer_smul_eq_stabilizer_map_conj,
    ← Subgroup.map_inf _ _ _ (MulAut.conj x).injective, ← Subgroup.relIndex_comap, h]

omit [Finite (orbitRel.Quotient G α)] in
/-- The elements fixing a node and moving a neighbour to a given one lie in finitely many cosets
of a subgroup of finite index in the stabiliser of the pair. -/
theorem exists_finite_coset_cover {L : Subgroup G} {a b : α}
    (h : L.relIndex (stabilizer G a ⊓ stabilizer G b) ≠ 0) (b' : α) :
    ∃ R : Set G, R.Finite ∧ (∀ r ∈ R, r • a = a ∧ r • b = b') ∧
      ∀ u : G, u • a = a → u • b = b' → ∃ r ∈ R, r⁻¹ * u ∈ L ∧ (r⁻¹ * u) • a = a := by
  by_cases hne : ∃ u : G, u • a = a ∧ u • b = b'
  · obtain ⟨u₀, h₀, h₁⟩ := hne
    let E : Subgroup G := stabilizer G a ⊓ stabilizer G b
    have : (L.subgroupOf E).FiniteIndex := ⟨h⟩
    refine ⟨Set.range fun q : E ⧸ L.subgroupOf E => u₀ * (q.out : G), Set.finite_range _, ?_,
      fun u hu hu' => ?_⟩
    · rintro _ ⟨q, rfl⟩
      simp [mul_smul, mem_stabilizer_iff.1 q.out.2.1, mem_stabilizer_iff.1 q.out.2.2, h₀, h₁]
    · have hv : u₀⁻¹ * u ∈ E := by
        refine ⟨?_, ?_⟩
        · change (u₀⁻¹ * u) • a = a
          rw [mul_smul, hu, inv_smul_eq_iff, h₀]
        · change (u₀⁻¹ * u) • b = b
          rw [mul_smul, hu', inv_smul_eq_iff, h₁]
      let q : E ⧸ L.subgroupOf E := QuotientGroup.mk ⟨_, hv⟩
      have hq := QuotientGroup.eq.1 (QuotientGroup.out_eq' q)
      refine ⟨_, ⟨q, rfl⟩, ?_, ?_⟩
      · simpa [Subgroup.mem_subgroupOf, mul_assoc] using hq
      · rw [mul_smul, hu, inv_smul_eq_iff, mul_smul, mem_stabilizer_iff.1 q.out.2.1, h₀]
  · exact ⟨∅, Set.finite_empty, by simp, fun u hu hu' => (hne ⟨u, hu, hu'⟩).elim⟩

variable (hdeep : ∀ D : Set (α × Subgroup G), D.Finite →
    (∀ d ∈ D, d.2.relIndex (stabilizer G d.1) ≠ 0) →
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ ∀ d ∈ D, N ⊓ stabilizer G d.1 ≤ d.2)

include hT hadj hinv hloc hdeep in
/-- Separation of `g` from `L` keeping a connected set of nodes with finitely many orbits of
nodes and of pairs of neighbours, when `L` meets the stabilisers of these pairs in finite index
and the node stabilisers in separable subgroups. -/
theorem exists_finiteIndex_of_invariant {L : Subgroup G} {s : Set α}
    (hs : (T.induce s).Connected) (hsL : ∀ l ∈ L, ∀ a ∈ s, l • a ∈ s)
    (hsfin : ∃ F : Set α, F.Finite ∧ ∀ a ∈ s, ∃ l ∈ L, l • a ∈ F)
    (hsloc : ∀ a ∈ s, ∃ B : Set α, B.Finite ∧
      ∀ b ∈ s, T.Adj a b → ∃ l ∈ L, l • a = a ∧ l • b ∈ B ∩ s)
    (hfull : ∀ a ∈ s, ∀ b ∈ s, T.Adj a b → L.relIndex (stabilizer G a ⊓ stabilizer G b) ≠ 0)
    (hsep : ∀ a : α, ((L ⊓ stabilizer G a).subgroupOf (stabilizer G a)).IsSeparable)
    {g : G} {v : α} (hv : v ∈ s) (hgv : g • v ∈ s) (hg : g ∉ L) :
    ∃ M : Subgroup G, M.FiniteIndex ∧ L ≤ M ∧ g ∉ M := by
  classical
  obtain ⟨F, hF, hFcov⟩ := hsfin
  choose B hB hBcov using hsloc
  have key : ∀ (a : α) (u : G), u • a = a → u ∉ L → ∃ U : Subgroup G,
      U.relIndex (stabilizer G a) ≠ 0 ∧ L ⊓ stabilizer G a ≤ U ∧ u ∉ U := by
    intro a u hu huL
    obtain ⟨W, hW, hLW, huW⟩ := hsep a ⟨u, hu⟩ fun h => huL h.1
    refine ⟨W.map (Subgroup.subtype _), ?_, fun x hx => ?_, ?_⟩
    · rw [Subgroup.relIndex, Subgroup.subgroupOf,
        Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _)]
      exact hW.index_ne_zero
    · exact ⟨⟨x, hx.2⟩, hLW hx, rfl⟩
    · rintro ⟨x, hx, hxu⟩
      exact huW (by rwa [show (⟨u, hu⟩ : stabilizer G a) = x from Subtype.ext hxu.symm])
  have hcover : ∀ a b b' : α, ∃ R : Set G, a ∈ s → b ∈ s → T.Adj a b → R.Finite ∧
      (∀ r ∈ R, r • a = a ∧ r • b = b') ∧
      ∀ u : G, u • a = a → u • b = b' → ∃ r ∈ R, r⁻¹ * u ∈ L ∧ (r⁻¹ * u) • a = a := fun a b b' => by
    by_cases h : a ∈ s ∧ b ∈ s ∧ T.Adj a b
    · obtain ⟨R, hR⟩ := exists_finite_coset_cover (hfull a h.1 b h.2.1 h.2.2) b'
      exact ⟨R, fun _ _ _ => hR⟩
    · exact ⟨∅, fun ha hb hab => absurd ⟨ha, hb, hab⟩ h⟩
  choose R hR using hcover
  -- the elements to avoid
  let D : Set (α × G) := {d | d.2 • d.1 = d.1 ∧ d.2 ∉ L ∧
    ((d.1 ∈ F ∧ ∃ h : d.1 ∈ s, ∃ b ∈ B d.1 h, ∃ b' ∈ B d.1 h, b ∈ s ∧ T.Adj d.1 b ∧
      d.2 ∈ R d.1 b b') ∨
      d.1 = v ∧ d.2 = Classical.epsilon fun u : G => u • v = v ∧ g * u⁻¹ ∈ L)}
  have hD : D.Finite := by
    refine ((Set.Finite.biUnion (hF.inter_of_left s) (t := fun a => ⋃ h : a ∈ s,
      ⋃ b ∈ {b ∈ B a h | b ∈ s ∧ T.Adj a b}, ⋃ b' ∈ B a h,
        ({a} : Set α) ×ˢ R a b b') fun a _ => ?_).union
      (Set.finite_singleton (v, Classical.epsilon fun u : G => u • v = v ∧ g * u⁻¹ ∈ L))).subset ?_
    · refine Set.finite_iUnion fun h => Set.Finite.biUnion ((hB a h).subset (Set.sep_subset _ _))
        fun b hb => Set.Finite.biUnion (hB a h) fun b' _ =>
          (Set.finite_singleton a).prod (hR a b b' h hb.2.1 hb.2.2).1
    · rintro ⟨a, u⟩ ⟨-, -, ⟨haF, h, b, hb, b', hb', hbs, hab, hub⟩ | ⟨rfl, he⟩⟩
      · exact Or.inl (Set.mem_biUnion ⟨haF, h⟩ (Set.mem_iUnion.2 ⟨h,
          Set.mem_biUnion (show b ∈ {b ∈ B a h | b ∈ s ∧ T.Adj a b} from ⟨hb, hbs, hab⟩)
            (Set.mem_biUnion hb' ⟨rfl, hub⟩)⟩))
      · exact Or.inr (Prod.ext rfl he)
  have := hD.to_subtype
  choose U hU hLU huU using fun d : D => key d.1.1 d.1.2 d.2.1 d.2.2.1
  obtain ⟨N, hNn, hNf, hNU⟩ := hdeep (Set.range fun d : D => (d.1.1, U d)) (Set.finite_range _)
    (Set.forall_mem_range.2 hU)
  refine exists_finiteIndex_of_deep hT hadj hinv hloc hs hsL ⟨F, hF, hFcov⟩ hv hgv (N := N) ?_ ?_
  · intro a ha b hb b' hb' hab hab' k hk hka hkb
    by_contra hkL
    obtain ⟨l, hl, hla⟩ := hFcov a ha
    have has := hsL l hl a ha
    obtain ⟨j, hj, hja, hjb, hjs⟩ := hBcov _ has _ (hsL l hl b hb) (hadj l a b hab)
    obtain ⟨j', hj', hja', hjb', -⟩ := hBcov _ has _ (hsL l hl b' hb') (hadj l a b' hab')
    have hk' : (l * k * l⁻¹) • l • a = l • a := by simp [mul_smul, hka]
    let u := j' * (l * k * l⁻¹) * j⁻¹
    have hua : u • l • a = l • a := by
      simp only [u, mul_smul, inv_smul_eq_iff.2 hja.symm, inv_smul_smul, hka, hja']
    have hub : u • j • l • b = j' • l • b' := by simp [u, mul_smul, hkb]
    have huL : u ∉ L := fun h => hkL (by
      have h' := L.mul_mem (L.mul_mem (L.mul_mem (L.inv_mem hl) (L.inv_mem hj')) h)
        (L.mul_mem hj hl)
      simpa [u, mul_assoc] using h')
    have hadj' : T.Adj (l • a) (j • l • b) := hja ▸ hadj j _ _ (hadj l a b hab)
    obtain ⟨-, hRmem, hRcov⟩ := hR (l • a) (j • l • b) (j' • l • b') has hjs hadj'
    obtain ⟨r, hr, hrL, hrfix⟩ := hRcov u hua hub
    have hrL' : r ∉ L := fun h => huL (by simpa using L.mul_mem h hrL)
    have hd : (l • a, r) ∈ D :=
      ⟨(hRmem r hr).1, hrL', Or.inl ⟨hla, has, _, hjb, _, hjb', hjs, hadj', hr⟩⟩
    refine huU ⟨_, hd⟩ ?_
    have h1 : u ∈ U ⟨_, hd⟩ :=
      mul_mem (mul_mem (hLU ⟨_, hd⟩ ⟨hj', hja'⟩)
        (hNU _ ⟨⟨_, hd⟩, rfl⟩ ⟨hNn.conj_mem k hk l, hk'⟩)) (inv_mem (hLU ⟨_, hd⟩ ⟨hj, hja⟩))
    simpa [mul_assoc] using mul_mem h1 (inv_mem (hLU ⟨_, hd⟩ ⟨hrL, hrfix⟩))
  · intro k hk hkv hgk
    obtain ⟨hev, heL⟩ := Classical.epsilon_spec
      (p := fun u : G => u • v = v ∧ g * u⁻¹ ∈ L) ⟨k, hkv, hgk⟩
    set e := Classical.epsilon fun u : G => u • v = v ∧ g * u⁻¹ ∈ L with he
    have heL' : e ∉ L := fun h => hg (by simpa using L.mul_mem heL h)
    have hd : (v, e) ∈ D := ⟨hev, heL', Or.inr ⟨rfl, he⟩⟩
    refine huU ⟨_, hd⟩ ?_
    have h1 : e * k⁻¹ ∈ L ⊓ stabilizer G v := by
      refine ⟨?_, ?_⟩
      · have h2 := L.mul_mem (L.inv_mem heL) hgk
        simpa [mul_assoc] using h2
      · exact (stabilizer G v).mul_mem hev ((stabilizer G v).inv_mem hkv)
    simpa using mul_mem (hLU ⟨_, hd⟩ h1) (hNU _ ⟨⟨_, hd⟩, rfl⟩ ⟨hk, hkv⟩)

/-- The translates by `L` of the pairs of nodes in `E`. -/
def translateGraph (L : Subgroup G) (E : Set (α × α)) : SimpleGraph α :=
  fromRel fun a b => ∃ l ∈ L, (l • a, l • b) ∈ E

omit [Finite (orbitRel.Quotient G α)] in
/-- Translation by `L` keeps the graph of translates. -/
theorem translateGraph_reachable_smul {L : Subgroup G} {E : Set (α × α)} {l : G} (hl : l ∈ L)
    {a b : α} (h : (translateGraph L E).Reachable a b) :
    (translateGraph L E).Reachable (l • a) (l • b) := by
  refine h.map ⟨(l • ·), fun {a b} h => ?_⟩
  obtain ⟨hne, h⟩ := h
  refine ⟨fun e => hne (MulAction.injective l e), h.imp ?_ ?_⟩ <;>
    exact fun ⟨j, hj, hd⟩ => ⟨j * l⁻¹, L.mul_mem hj (L.inv_mem hl), by simpa [mul_smul] using hd⟩

omit [Finite (orbitRel.Quotient G α)] in
/-- The graph of translates grows with the subgroup. -/
theorem translateGraph_mono {L L' : Subgroup G} (h : L ≤ L') (E : Set (α × α)) :
    translateGraph L E ≤ translateGraph L' E := fun _ _ hab =>
  ⟨hab.1, hab.2.imp (fun ⟨j, hj, hd⟩ => ⟨j, h hj, hd⟩) fun ⟨j, hj, hd⟩ => ⟨j, h hj, hd⟩⟩

omit [Finite (orbitRel.Quotient G α)] in
/-- A set generating `L` that keeps a node in its component spans a component kept by `L`. -/
theorem translateGraph_reachable_of_closure {L : Subgroup G} {E : Set (α × α)} {X : Set G}
    (hX : L ≤ Subgroup.closure X) (hXL : X ⊆ L) {v : α}
    (h : ∀ x ∈ X, (translateGraph L E).Reachable v (x • v)) {l : G} (hl : l ∈ L) :
    (translateGraph L E).Reachable v (l • v) := by
  have hle : Subgroup.closure X ≤ L := (Subgroup.closure_le L).2 hXL
  have hl' := hX hl
  clear hl
  induction hl' using Subgroup.closure_induction with
  | mem x hx => exact h x hx
  | one => simp [Reachable.rfl]
  | mul x y hx _ ihx ihy =>
    exact ihx.trans (by simpa [mul_smul] using translateGraph_reachable_smul (hle hx) ihy)
  | inv x hx ih =>
    simpa using (translateGraph_reachable_smul (L.inv_mem (hle hx)) ih).symm

include hT hadj hinv hloc hdeep in
/-- **Separation over the spanned subtree.** Let finitely many edges of the tree span, together
with their translates by `L`, a set of nodes containing `v`, its translates by `L` and its
translate by `g`. If `L` meets their stabilisers in finite index and node stabilisers in separable
subgroups, it is separated from `g`. -/
theorem exists_finiteIndex_of_spanned {L : Subgroup G} {E : Set (α × α)} (hE : E.Finite)
    (hET : ∀ d ∈ E, T.Adj d.1 d.2) {v : α}
    (hvL : ∀ l ∈ L, (translateGraph L E).Reachable v (l • v))
    (hfull : ∀ d ∈ E, L.relIndex (stabilizer G d.1 ⊓ stabilizer G d.2) ≠ 0)
    (hsep : ∀ a : α, ((L ⊓ stabilizer G a).subgroupOf (stabilizer G a)).IsSeparable)
    {g : G} (hgv : (translateGraph L E).Reachable v (g • v)) (hg : g ∉ L) :
    ∃ M : Subgroup G, M.FiniteIndex ∧ L ≤ M ∧ g ∉ M := by
  classical
  let H := translateGraph L E
  let s : Set α := {a | H.Reachable v a}
  have hle : H ≤ T := by
    rintro a b ⟨-, h⟩
    have hh : ∀ a b, (∃ l ∈ L, (l • a, l • b) ∈ E) → T.Adj a b := by
      rintro a b ⟨l, -, hd⟩
      have := hadj l⁻¹ _ _ (hET _ hd)
      rwa [inv_smul_smul, inv_smul_smul] at this
    exact h.elim (hh a b) fun h => (hh b a h).symm
  have hwalk : ∀ {a b : α} (w : H.Walk a b) (ha : a ∈ s),
      ∃ hb : b ∈ s, (T.induce s).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b w
    induction w with
    | nil => exact fun ha => ⟨ha, Reachable.rfl⟩
    | cons h _ ih =>
      intro ha
      obtain ⟨hb, hr⟩ := ih (Reachable.trans ha h.reachable)
      exact ⟨hb, (Adj.reachable (by exact hle h)).trans hr⟩
  have hconn : (T.induce s).Connected := by
    refine (connected_iff_exists_forall_reachable _).2 ⟨⟨v, Reachable.rfl⟩, fun ⟨a, ha⟩ => ?_⟩
    obtain ⟨w⟩ := (ha : H.Reachable v a)
    exact (hwalk w _).2
  have hsL : ∀ l ∈ L, ∀ a ∈ s, l • a ∈ s := fun l hl a ha =>
    (hvL l hl).trans (translateGraph_reachable_smul hl ha)
  -- adjacent nodes of `s` are translates of the given edges
  have hedges : ∀ a ∈ s, ∀ b ∈ s, T.Adj a b → H.Adj a b := by
    intro a ha b hb hab
    obtain ⟨p, hp⟩ := ((ha : H.Reachable v a).symm.trans hb).some.toPath
    have := (hT.isAcyclic.subsingleton_path a b).elim ⟨p.mapLe hle, hp.mapLe hle⟩
      (Path.singleton hab)
    have hlen : p.length = 1 := by
      simpa using congrArg (fun q : T.Path a b => q.1.length) this
    exact p.adj_of_length_eq_one hlen
  refine exists_finiteIndex_of_invariant hT hadj hinv hloc hdeep hconn hsL
    ⟨insert v (Prod.fst '' E ∪ Prod.snd '' E), ((hE.image _).union (hE.image _)).insert v,
      fun a ha => ?_⟩ (fun a ha => ?_) (fun a ha b hb hab => ?_) hsep Reachable.rfl hgv hg
  · obtain ⟨w⟩ := (ha : H.Reachable v a)
    cases hw : w.reverse with
    | nil => exact ⟨1, L.one_mem, by simp⟩
    | cons h _ =>
      rcases h.2 with ⟨l, hl, hd⟩ | ⟨l, hl, hd⟩
      · exact ⟨l, hl, Or.inr (Or.inl ⟨_, hd, rfl⟩)⟩
      · exact ⟨l, hl, Or.inr (Or.inr ⟨_, hd, rfl⟩)⟩
  · -- one translation for each edge and orientation
    let f : α × α → G := fun d => Classical.epsilon fun l => l ∈ L ∧ l • a = d.1
    let E' : Set (α × α) := E ∪ Prod.swap '' E
    refine ⟨(fun d => (f d)⁻¹ • d.2) '' E', ((hE.union (hE.image _)).image _), fun b hb hab => ?_⟩
    obtain ⟨-, h⟩ := hedges a ha b hb hab
    obtain ⟨l, hl, hd⟩ : ∃ l ∈ L, (l • a, l • b) ∈ E' := by
      rcases h with ⟨l, hl, hd⟩ | ⟨l, hl, hd⟩
      · exact ⟨l, hl, Or.inl hd⟩
      · exact ⟨l, hl, Or.inr ⟨_, hd, rfl⟩⟩
    obtain ⟨hfL, hfa⟩ := Classical.epsilon_spec (p := fun j => j ∈ L ∧ j • a = l • a) ⟨l, hl, rfl⟩
    have hmem := L.mul_mem (L.inv_mem hfL) hl
    refine ⟨_, hmem, ?_, ⟨_, hd, (mul_smul _ _ _).symm⟩, hsL _ hmem b hb⟩
    rw [mul_smul, inv_smul_eq_iff]
    exact hfa.symm
  · rcases (hedges a ha b hb hab).2 with ⟨l, hl, hd⟩ | ⟨l, hl, hd⟩
    · exact relIndex_inf_stabilizer_smul hl a b ▸ hfull (l • a, l • b) hd
    · rw [inf_comm]
      exact relIndex_inf_stabilizer_smul hl b a ▸ hfull (l • b, l • a) hd

omit [Finite (orbitRel.Quotient G α)] in
include hT in
/-- Finitely many edges span translates of a node by finitely many elements. -/
theorem exists_finite_spanning {X : Set G} (hX : X.Finite) (v : α) :
    ∃ E : Set (α × α), E.Finite ∧ (∀ d ∈ E, T.Adj d.1 d.2) ∧
      (∀ L : Subgroup G, ∀ x ∈ X, (translateGraph L E).Reachable v (x • v)) ∧
      ∀ L : Subgroup G, ∀ d ∈ E, (translateGraph L E).Reachable v d.1 := by
  let W : ∀ x : G, T.Walk v (x • v) := fun x => (hT.connected v (x • v)).some
  let E : Set (α × α) := ⋃ x ∈ X, {d | d ∈ ((W x).darts.map fun e => (e.fst, e.snd))}
  have key : ∀ (L : Subgroup G) {a b : α} (w : T.Walk a b),
      (∀ d ∈ w.darts, (d.fst, d.snd) ∈ E) →
      (translateGraph L E).Reachable a b ∧
        ∀ d ∈ w.darts, (translateGraph L E).Reachable a d.fst := by
    intro L a b w hw
    induction w with
    | nil => exact ⟨Reachable.rfl, by simp⟩
    | @cons a c b h w ih =>
      have h1 : (translateGraph L E).Reachable a c :=
        Adj.reachable ⟨h.ne, Or.inl ⟨1, L.one_mem, by simpa using hw ⟨(a, c), h⟩ (by simp)⟩⟩
      obtain ⟨h2, h3⟩ := ih fun d hd => hw d (by simp [hd])
      refine ⟨h1.trans h2, fun d hd => ?_⟩
      rcases List.mem_cons.1 (by simpa using hd) with rfl | hd
      · exact Reachable.rfl
      · exact h1.trans (h3 d hd)
  have hmem : ∀ x ∈ X, ∀ d ∈ (W x).darts, (d.fst, d.snd) ∈ E := fun x hx d hd =>
    Set.mem_biUnion hx (List.mem_map.2 ⟨d, hd, rfl⟩)
  refine ⟨E, hX.biUnion fun x _ => List.finite_toSet _, fun d hd => ?_,
    fun L x hx => (key L (W x) (hmem x hx)).1, fun L d hd => ?_⟩
  all_goals
    obtain ⟨x, hx, hd⟩ := Set.mem_iUnion₂.1 hd
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
  · exact e.adj
  · exact (key L (W x) (hmem x hx)).2 e he

variable (hedge : ∀ a b, T.Adj a b →
    ((stabilizer G a ⊓ stabilizer G b : Subgroup G) : Set G).Finite)
  (hres : ∀ a : α, Group.ResiduallyFinite (stabilizer G a))

include hT hadj hinv hloc hedge hres in
/-- **Separability over trees with finite edge stabilisers.** A finitely generated subgroup is
separable if its intersections with the node stabilisers are separable in them. -/
theorem isSeparable_of_fg {L : Subgroup G} (hL : L.FG)
    (hsep : ∀ a : α, ((L ⊓ stabilizer G a).subgroupOf (stabilizer G a)).IsSeparable) :
    L.IsSeparable := by
  classical
  intro g hg
  obtain ⟨v⟩ := hT.connected.nonempty
  obtain ⟨S, hS⟩ := hL
  obtain ⟨E, hE, hET, hEv, -⟩ := exists_finite_spanning hT (Set.toFinite (insert g (S : Set G))) v
  refine exists_finiteIndex_of_spanned hT hadj hinv hloc (fun D hD hU => ?_) hE hET
    (fun l hl => translateGraph_reachable_of_closure hS.ge (hS ▸ Subgroup.subset_closure)
      (fun x hx => hEv L x (Or.inr hx)) hl) (fun d hd => ?_) hsep (hEv L g (Or.inl rfl)) hg
  · have := hD.to_subtype
    obtain ⟨N, hN, hN', hNU⟩ := hT.exists_normal_deep hadj hinv hloc hedge hres
      (fun d : D => d.1.1) (fun d => d.1.2) fun d => hU _ d.2
    exact ⟨N, hN, hN', fun d hd => hNU ⟨d, hd⟩⟩
  · have := (hedge _ _ (hET d hd)).to_subtype
    exact Subgroup.FiniteIndex.index_ne_zero

include hT hadj hinv hloc hedge hres in
/-- A group acting cofinitely without inversions on a tree with finite edge stabilisers and
residually finite node stabilisers is residually finite. -/
theorem residuallyFinite : Group.ResiduallyFinite G := by
  refine Group.residuallyFinite_iff_exists_finiteIndexNormalSubgroup.2 fun x hx => ?_
  have hbot := isSeparable_of_fg hT hadj hinv hloc hedge hres (L := ⊥) ⟨∅, by simp⟩ fun a y hy => by
    have := hres a
    obtain ⟨K, hK⟩ := Group.exists_finiteIndexNormalSubgroup_notMem y
      fun h => hy (by simp [h, one_mem])
    exact ⟨K.toSubgroup, K.isFiniteIndex', by simp, hK⟩
  obtain ⟨M, hM, -, hxM⟩ := hbot x (by simpa using hx)
  exact ⟨FiniteIndexNormalSubgroup.ofSubgroup M.normalCore,
    fun h => hxM (Subgroup.normalCore_le M h)⟩

end

end SimpleGraph.IsTree
