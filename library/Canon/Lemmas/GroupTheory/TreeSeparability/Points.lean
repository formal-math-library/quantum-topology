/-
Cosets over the nodes of a tree, and deep normal subgroups from them.
-/
import Canon.Lemmas.GroupTheory.TreeSeparability.LocalSystem
import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.GroupTheory.ResiduallyFinite

/-!
# Deep normal subgroups of groups acting on trees

For a choice of normal subgroups `K i` of finite index in the stabilisers of representative
nodes that agree on edges, copies of the cosets of the `K i` are points over the nodes. Any local
system on them has a kernel meeting each representative stabiliser inside its `K i`.

## Main results

* `SimpleGraph.exists_localSystem_cosetPoint`
* `SimpleGraph.IsTree.exists_normal_of_compatible`: an equivariant family of subgroups of finite
  index of node stabilisers that agree on edges contains the intersections with a normal subgroup
  of finite index.
* `SimpleGraph.IsTree.exists_normal_deep`: with finite edge stabilisers and residually finite node
  stabilisers, finitely many subgroups of finite index in node stabilisers contain the
  intersections with some normal subgroup of finite index.
-/

open MulAction

namespace SimpleGraph

variable {G α : Type*} [Group G] [MulAction G α]
variable (K : orbitRel.Quotient G α → Subgroup G) (m : orbitRel.Quotient G α → ℕ)

/-- Copies of the cosets of a family of subgroups indexed by the orbits of nodes. -/
abbrev CosetPoint : Type _ :=
  Σ x : (Σ i, Fin (m i)), G ⧸ K x.1

variable {K m}

/-- The node below a coset. -/
noncomputable def cosetNode (hK : ∀ i, K i ≤ stabilizer G i.out) (b : CosetPoint K m) : α :=
  ofQuotientStabilizer G b.1.1.out (Subgroup.quotientMapOfLE (hK b.1.1) b.2)

variable (hK : ∀ i, K i ≤ stabilizer G i.out)

@[simp]
theorem cosetNode_mk (x : Σ i, Fin (m i)) (g : G) :
    cosetNode hK ⟨x, QuotientGroup.mk g⟩ = g • x.1.out :=
  rfl

theorem cosetNode_smul (g : G) (b : CosetPoint K m) :
    cosetNode hK (g • b) = g • cosetNode hK b := by
  obtain ⟨x, c⟩ := b
  induction c using QuotientGroup.induction_on with
  | H h => exact mul_smul g h _

/-- The elements fixing a coset. -/
theorem smul_cosetPoint_iff {g h : G} {x : Σ i, Fin (m i)} :
    g • (⟨x, QuotientGroup.mk h⟩ : CosetPoint K m) = ⟨x, QuotientGroup.mk h⟩ ↔
      h⁻¹ * g * h ∈ K x.1 := by
  rw [Sigma.smul_mk, Sigma.mk.injEq, heq_eq_eq, and_iff_right rfl, MulAction.Quotient.smul_mk,
    eq_comm, QuotientGroup.eq, smul_eq_mul, mul_assoc]

include hK in
/-- A point over a representative node is one of the cosets of the stabiliser. -/
theorem exists_eq_of_cosetNode_eq {i : orbitRel.Quotient G α} {b : CosetPoint K m}
    (hb : cosetNode hK b = i.out) :
    ∃ (t : Fin (m i)) (c : stabilizer G i.out), b = ⟨⟨i, t⟩, QuotientGroup.mk (c : G)⟩ := by
  obtain ⟨⟨j, t⟩, q⟩ := b
  induction q using QuotientGroup.induction_on with
  | H h =>
    rw [cosetNode_mk] at hb
    obtain rfl : j = i := by
      rw [← Quotient.out_eq' j, ← Quotient.out_eq' i, ← hb]
      exact Quotient.sound' ⟨h⁻¹, inv_smul_smul h _⟩
    exact ⟨t, ⟨h, hb⟩, rfl⟩

/-- The points over a representative node. -/
theorem finite_ncard_cosetFibre (i : orbitRel.Quotient G α)
    (hfi : (K i).relIndex (stabilizer G i.out) ≠ 0) :
    {b : CosetPoint K m | cosetNode hK b = i.out}.Finite ∧
      {b : CosetPoint K m | cosetNode hK b = i.out}.ncard =
        m i * (K i).relIndex (stabilizer G i.out) := by
  let S := stabilizer G i.out
  let f : Fin (m i) × (S ⧸ (K i).subgroupOf S) → CosetPoint K m := fun p =>
    ⟨⟨i, p.1⟩, Quotient.liftOn' p.2 (fun a : S => QuotientGroup.mk (a : G)) fun a b h => by
      rw [QuotientGroup.leftRel_apply] at h
      exact QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf] using h)⟩
  have hf : Function.Injective f := by
    rintro ⟨t, q⟩ ⟨t', q'⟩ h
    induction q using QuotientGroup.induction_on with
    | H a =>
      induction q' using QuotientGroup.induction_on with
      | H b =>
        simp only [f, Sigma.mk.injEq] at h
        obtain ⟨h1, h2⟩ := h
        obtain rfl : t = t' := by simpa using h1
        refine Prod.ext rfl (QuotientGroup.eq.2 ?_)
        simpa [Subgroup.mem_subgroupOf] using QuotientGroup.eq.1 (eq_of_heq h2)
  have hr : {b : CosetPoint K m | cosetNode hK b = i.out} = Set.range f := by
    refine Set.Subset.antisymm (fun b hb => ?_) ?_
    · obtain ⟨t, c, rfl⟩ := exists_eq_of_cosetNode_eq hK hb
      exact ⟨(t, QuotientGroup.mk c), rfl⟩
    · rintro _ ⟨⟨t, q⟩, rfl⟩
      induction q using QuotientGroup.induction_on with
      | H a => exact a.2
  have : ((K i).subgroupOf S).FiniteIndex := ⟨hfi⟩
  rw [hr]
  refine ⟨Set.finite_range f, ?_⟩
  rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hf, Nat.card_prod, Nat.card_fin]
  rfl

variable {T : SimpleGraph α} (hadj : ∀ (g : G) {a a' : α}, T.Adj a a' → T.Adj (g • a) (g • a'))
  (hinv : ∀ (g : G) {a a' : α}, T.Adj a a' → g • a = a' → g • a' ≠ a)

/-- Translates of fibres of one size are fibres of that size. -/
theorem ncard_cosetFibre_smul (g : G) (a : α) :
    {b : CosetPoint K m | cosetNode hK b = g • a} =
      (g • ·) '' {b : CosetPoint K m | cosetNode hK b = a} := by
  refine Set.ext fun b => ?_
  refine ⟨fun hb => ⟨g⁻¹ • b, ?_, smul_inv_smul g b⟩, ?_⟩
  · simp only [Set.mem_ofPred_eq] at hb ⊢
    rw [cosetNode_smul, hb, inv_smul_smul]
  · rintro ⟨b', hb', rfl⟩
    simp only [Set.mem_ofPred_eq] at hb' ⊢
    rw [cosetNode_smul, hb']

include hK hadj hinv in
/-- **Extension on cosets.** If the `K i` agree on edges and the fibres have one size, every
partial local system on the cosets extends. -/
theorem exists_localSystem_cosetPoint [Finite (orbitRel.Quotient G α)]
    (hloc : ∀ a, ∃ B : Set α, B.Finite ∧ ∀ b, T.Adj a b → ∃ g : G, g • a = a ∧ g • b ∈ B)
    (hfi : ∀ i, (K i).relIndex (stabilizer G i.out) ≠ 0) {c : ℕ}
    (hm : ∀ i, m i * (K i).relIndex (stabilizer G i.out) = c)
    (hcompat : ∀ i j (x : G), T.Adj (Quotient.out i) (x • Quotient.out j) → ∀ k ∈ K i,
      k • x • Quotient.out j = x • Quotient.out j → x⁻¹ * k * x ∈ K j)
    {R : CosetPoint K m → CosetPoint K m → Prop}
    (hR : IsPartialSystem G T (cosetNode hK) R) :
    ∃ L : LocalSystem G T (cosetNode (m := m) hK), ∀ b b', R b b' → L.next b b' := by
  have hfib : ∀ a : α, {b : CosetPoint K m | cosetNode hK b = a}.Finite ∧
      {b : CosetPoint K m | cosetNode hK b = a}.ncard = c := by
    intro a
    obtain ⟨g, hg⟩ := Quotient.exact'
      (Quotient.out_eq' (Quotient.mk'' a : orbitRel.Quotient G α)).symm
    obtain ⟨hfin, hn⟩ := finite_ncard_cosetFibre (m := m) hK (Quotient.mk'' a) (hfi _)
    rw [show a = g • (Quotient.mk'' a : orbitRel.Quotient G α).out from hg.symm,
      ncard_cosetFibre_smul hK]
    refine ⟨hfin.image _, ?_⟩
    rw [Set.ncard_image_of_injective _ (MulAction.injective g), hn, hm]
  choose B hB hBcov using hloc
  refine hR.exists_localSystem (cosetNode_smul hK) hadj hinv (fun a => (hfib a).1)
    (fun a a' _ => (hfib a).2.trans (hfib a').2.symm) ?_
    (P := ⋃ i : orbitRel.Quotient G α, {b | cosetNode hK b = i.out} ×ˢ B i.out)
    (Set.finite_iUnion fun i => (hfib _).1.prod (hB _)) ?_
  · rintro g ⟨⟨i, t⟩, q⟩ ⟨⟨j, t'⟩, q'⟩ ha hgb hga
    induction q using QuotientGroup.induction_on with
    | H h =>
      induction q' using QuotientGroup.induction_on with
      | H h' =>
        simp only [cosetNode_mk] at ha hga
        refine smul_cosetPoint_iff.2 ?_
        have h1 := hcompat i j (h⁻¹ * h') (by simpa [mul_smul] using hadj h⁻¹ ha) _
          (smul_cosetPoint_iff.1 hgb) (by simp [mul_smul, hga])
        simpa [mul_assoc] using h1
  · intro b a ha
    set i : orbitRel.Quotient G α := Quotient.mk'' (cosetNode hK b) with hi
    obtain ⟨g, hg⟩ := Quotient.exact' (Quotient.out_eq' i)
    simp only at hg
    obtain ⟨h, hfix, hmem⟩ := hBcov i.out (g • a) (hg ▸ hadj g ha)
    refine ⟨h * g, Set.mem_iUnion.2 ⟨i, ?_, (mul_smul h g a).symm ▸ hmem⟩⟩
    simp only [Set.mem_ofPred_eq]
    rw [cosetNode_smul, mul_smul, hg, hfix]

end SimpleGraph

namespace SimpleGraph.IsTree

variable {G α : Type*} [Group G] [MulAction G α] {T : SimpleGraph α}

/-- **Normal subgroups from compatible families.** An equivariant family of subgroups of finite
index of node stabilisers that agree on edges contains the intersections with a normal subgroup of
finite index. -/
theorem exists_normal_of_compatible (hT : T.IsTree)
    (hadj : ∀ (g : G) a b, T.Adj a b → T.Adj (g • a) (g • b))
    (hinv : ∀ (g : G) a b, T.Adj a b → g • a = b → g • b ≠ a)
    [Finite (orbitRel.Quotient G α)]
    (hloc : ∀ a, ∃ B : Set α, B.Finite ∧ ∀ b, T.Adj a b → ∃ g : G, g • a = a ∧ g • b ∈ B)
    {M : α → Subgroup G} (hM : ∀ a, M a ≤ stabilizer G a)
    (hfi : ∀ a, (M a).relIndex (stabilizer G a) ≠ 0)
    (hconj : ∀ (g : G) a, ∀ x ∈ M a, g * x * g⁻¹ ∈ M (g • a))
    (hedge : ∀ a b, T.Adj a b → ∀ x ∈ M a, x • b = b → x ∈ M b) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ ∀ a, N ⊓ stabilizer G a ≤ M a := by
  classical
  let K : orbitRel.Quotient G α → Subgroup G := fun i => M i.out
  have hK : ∀ i, K i ≤ stabilizer G i.out := fun i => hM _
  have : Fintype (orbitRel.Quotient G α) := Fintype.ofFinite _
  let q := fun i : orbitRel.Quotient G α => (K i).relIndex (stabilizer G i.out)
  let m := fun i => ∏ j ∈ Finset.univ.erase i, q j
  obtain ⟨L, -⟩ := exists_localSystem_cosetPoint (m := m) hK (fun g {_ _} h => hadj g _ _ h)
    (fun g {_ _} h => hinv g _ _ h) hloc (fun i => hfi _)
    (c := ∏ j, q j) (fun i => Finset.prod_erase_mul _ q (Finset.mem_univ i))
    (fun i j x hx k hk hkx => by
      simpa [K, mul_assoc] using hconj x⁻¹ _ _ (hedge _ _ hx k hk hkx))
    (R := fun _ _ => False)
    ⟨fun h => h.elim, fun h => h, fun _ _ _ h => h, fun h => h.elim⟩
  obtain ⟨o⟩ := hT.connected.nonempty
  obtain ⟨N, hNn, hNf, hN⟩ := L.exists_normal_finiteIndex hT
    (Quotient.mk'' o : orbitRel.Quotient G α).out (finite_ncard_cosetFibre hK _ (hfi _)).1
  have hpos : ∀ i, 0 < m i := fun i => Finset.prod_pos fun j _ => Nat.pos_of_ne_zero (hfi _)
  refine ⟨N, hNn, hNf, fun a k hk => ?_⟩
  obtain ⟨h, hh⟩ := Quotient.exact'
    (Quotient.out_eq' (Quotient.mk'' a : orbitRel.Quotient G α)).symm
  simp only at hh
  let b : CosetPoint K m :=
    ⟨⟨Quotient.mk'' a, ⟨0, hpos _⟩⟩, QuotientGroup.mk h⟩
  have hnode : cosetNode hK (k • b) = cosetNode hK b := by
    rw [cosetNode_smul, cosetNode_mk, hh]; exact hk.2
  have hkb := smul_cosetPoint_iff.1 (L.eq_of_joined hT.isAcyclic ((hN k).1 hk.1 b) hnode)
  have := hconj h _ _ hkb
  rw [hh] at this
  simpa [mul_assoc] using this

/-- In a residually finite group a finite set of non-identity elements misses a normal subgroup
of finite index. -/
theorem exists_normal_forall_notMem {H : Type*} [Group H] [Group.ResiduallyFinite H] {X : Set H}
    (hX : X.Finite) (h1 : (1 : H) ∉ X) :
    ∃ N : Subgroup H, N.Normal ∧ N.FiniteIndex ∧ ∀ x ∈ X, x ∉ N := by
  have := hX.to_subtype
  choose N hN using fun x : X =>
    Group.exists_finiteIndexNormalSubgroup_notMem (x : H) fun h => h1 (h ▸ x.2)
  refine ⟨⨅ x, (N x).toSubgroup, Subgroup.normal_iInf_normal fun x => inferInstance,
    Subgroup.finiteIndex_iInf fun x => (N x).isFiniteIndex', fun x hx h => ?_⟩
  exact hN ⟨x, hx⟩ (Subgroup.mem_iInf.1 h ⟨x, hx⟩)

/-- **Deep normal subgroups.** A group acting cofinitely without inversions on a tree with finite
edge stabilisers and residually finite node stabilisers has normal subgroups of finite index
that meet finitely many node stabilisers inside given subgroups of finite index. -/
theorem exists_normal_deep (hT : T.IsTree)
    (hadj : ∀ (g : G) a b, T.Adj a b → T.Adj (g • a) (g • b))
    (hinv : ∀ (g : G) a b, T.Adj a b → g • a = b → g • b ≠ a)
    [Finite (orbitRel.Quotient G α)]
    (hloc : ∀ a, ∃ B : Set α, B.Finite ∧ ∀ b, T.Adj a b → ∃ g : G, g • a = a ∧ g • b ∈ B)
    (hedge : ∀ a b, T.Adj a b → ((stabilizer G a ⊓ stabilizer G b : Subgroup G) : Set G).Finite)
    (hres : ∀ a : α, Group.ResiduallyFinite (stabilizer G a))
    {δ : Type*} [Finite δ] (pt : δ → α) (U : δ → Subgroup G)
    (hU : ∀ d, (U d).relIndex (stabilizer G (pt d)) ≠ 0) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ ∀ d, N ⊓ stabilizer G (pt d) ≤ U d := by
  classical
  choose B hB hBcov using hloc
  have hgo : ∀ d, ∃ g : G, g • pt d = (Quotient.mk'' (pt d) : orbitRel.Quotient G α).out :=
    fun d => Quotient.exact' (Quotient.out_eq' (Quotient.mk'' (pt d) : orbitRel.Quotient G α))
  choose e he using hgo
  have key : ∀ i : orbitRel.Quotient G α, ∃ C : Subgroup (stabilizer G i.out),
      C.Normal ∧ C.FiniteIndex ∧
      (∀ b ∈ B i.out, T.Adj i.out b → ∀ x ∈ C, (x : G) • b = b → x = 1) ∧
      ∀ d, Quotient.mk'' (pt d) = i → ∀ x ∈ C, (e d)⁻¹ * (x : G) * e d ∈ U d := by
    intro i
    have := hres i.out
    let X : Set (stabilizer G i.out) :=
      {x | x ≠ 1 ∧ ∃ b ∈ B i.out, T.Adj i.out b ∧ (x : G) • b = b}
    have hX : X.Finite := by
      refine ((Set.Finite.biUnion ((hB i.out).subset (Set.sep_subset _ fun b => T.Adj i.out b))
        fun b hb => hedge i.out b hb.2).preimage Subtype.val_injective.injOn).subset ?_
      rintro x ⟨-, b, hb, hab, hxb⟩
      exact Set.mem_biUnion (⟨hb, hab⟩ : b ∈ {b ∈ B i.out | T.Adj i.out b}) ⟨x.2, hxb⟩
    obtain ⟨N₀, hN₀, hN₀', hmiss⟩ := exists_normal_forall_notMem hX fun h => h.1 rfl
    let ψ : {d // (Quotient.mk'' (pt d) : orbitRel.Quotient G α) = i} →
        stabilizer G i.out →* G :=
      fun d => (MulAut.conj (e d)⁻¹).toMonoidHom.comp (Subgroup.subtype _)
    have hψ : ∀ d, ((U d.1).comap (ψ d)).FiniteIndex := fun d => ⟨by
      rw [Subgroup.index_comap]
      refine fun h => hU d.1 (Subgroup.relIndex_eq_zero_of_le_right ?_ h)
      rintro _ ⟨x, rfl⟩
      obtain ⟨d, rfl⟩ := d
      have hx : (x : G) • e d • pt d = e d • pt d := by rw [he d]; exact x.2
      simp [ψ, mul_smul, hx]⟩
    have : (⨅ d, (U d.1).comap (ψ d)).FiniteIndex := Subgroup.finiteIndex_iInf hψ
    refine ⟨N₀ ⊓ (⨅ d, (U d.1).comap (ψ d)).normalCore, inferInstance, inferInstance,
      fun b hb hab x hx hxb => ?_, fun d hd x hx => ?_⟩
    · by_contra hne
      exact hmiss x ⟨hne, b, hb, hab, hxb⟩ hx.1
    · simpa [ψ] using Subgroup.mem_iInf.1 (Subgroup.normalCore_le _ hx.2) ⟨d, hd⟩
  choose C hCn hCf hCB hCU using key
  have hrep : ∀ a : α, ∃ g : G, g • a = (Quotient.mk'' a : orbitRel.Quotient G α).out := fun a =>
    Quotient.exact' (Quotient.out_eq' (Quotient.mk'' a : orbitRel.Quotient G α))
  choose r hr using hrep
  let M : α → Subgroup G := fun a =>
    ((C (Quotient.mk'' a)).map (Subgroup.subtype _)).comap (MulAut.conj (r a)).toMonoidHom
  have hmem : ∀ {a : α} {x : G}, x ∈ M a ↔
      ∃ y ∈ C (Quotient.mk'' a), r a * x * (r a)⁻¹ = y := fun {a x} => by
    simp [M, eq_comm]
  have hM : ∀ a, M a ≤ stabilizer G a := fun a x hx => by
    obtain ⟨y, -, hy⟩ := hmem.1 hx
    have h : (r a * x * (r a)⁻¹) • r a • a = r a • a := by rw [hr, hy]; exact y.2
    simpa [mul_smul] using h
  have hfi : ∀ a, (M a).relIndex (stabilizer G a) ≠ 0 := fun a => by
    simp only [M]
    rw [Subgroup.relIndex_comap, ← stabilizer_smul_eq_stabilizer_map_conj, hr, Subgroup.relIndex,
      Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _)]
    exact (hCf _).index_ne_zero
  have hconj : ∀ (g : G) a, ∀ x ∈ M a, g * x * g⁻¹ ∈ M (g • a) := fun g a x hx => by
    obtain ⟨y, hy, hyx⟩ := hmem.1 hx
    have hi : (Quotient.mk'' (g • a) : orbitRel.Quotient G α) = Quotient.mk'' a :=
      Quotient.sound' ⟨g, rfl⟩
    have hu : r (g • a) * g * (r a)⁻¹ ∈ stabilizer G (Quotient.mk'' a : orbitRel.Quotient G α).out := by
      rw [mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff.2 (hr a).symm, hr, hi]
    refine hmem.2 ?_
    rw [hi]
    refine ⟨⟨_, hu⟩ * y * ⟨_, hu⟩⁻¹, (hCn _).conj_mem y hy _, ?_⟩
    simp [← hyx, mul_assoc]
  have hfree : ∀ a b, T.Adj a b → ∀ x ∈ M a, x • b = b → x = 1 := fun a b hab x hx hxb => by
    obtain ⟨y, hy, hyx⟩ := hmem.1 hx
    obtain ⟨h, hfix, hin⟩ := hBcov _ _ (hr a ▸ hadj (r a) a b hab)
    have hy' := (hCn _).conj_mem y hy ⟨h, hfix⟩
    have := hCB _ _ hin (hfix ▸ hadj h _ _ (hr a ▸ hadj (r a) a b hab)) _ hy'
      (by simp [← hyx, mul_smul, hxb])
    rw [mul_inv_eq_one, mul_eq_left] at this
    rw [this] at hyx
    simpa using hyx
  obtain ⟨N, hNn, hNf, hN⟩ := hT.exists_normal_of_compatible hadj hinv
    (fun a => ⟨B a, hB a, hBcov a⟩) hM hfi hconj
    (fun a b hab x hx hxb => (hfree a b hab x hx hxb).symm ▸ one_mem _)
  refine ⟨N, hNn, hNf, fun d k hk => ?_⟩
  obtain ⟨y, hy, hyk⟩ := hmem.1 (hN _ hk)
  have hu : e d * (r (pt d))⁻¹ ∈
      stabilizer G (Quotient.mk'' (pt d) : orbitRel.Quotient G α).out := by
    rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff.2 (hr _).symm, he]
  have := hCU _ d rfl _ ((hCn _).conj_mem y hy ⟨_, hu⟩)
  simpa [← hyk, mul_assoc] using this

end SimpleGraph.IsTree
