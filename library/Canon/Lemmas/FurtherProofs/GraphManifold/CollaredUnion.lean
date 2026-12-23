/-
The theorem of Seifert and van Kampen for two closed pieces with collars.
-/
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.VanKampen
import Canon.Lemmas.FurtherProofs.GraphManifold.Uniqueness

/-!
# The Seifert-van Kampen theorem for collared pieces

Let a space be the union of two closed pieces whose intersection is collared in both of them.  Then
each piece is a deformation retract of an open set, so the fundamental group of the space is the
amalgam of those of the pieces.

## Main definitions

* `GraphManifold.HasOpenCollar`: subspaces that are the start of an open collar.
* `GraphManifold.pathMap`: the map that a continuous map induces on fundamental groups, with the
  base points joined by a path.

## Main results

* `GraphManifold.exists_retraction_of_collar`: the deformation of a collar.
* `GraphManifold.IsGluedAlong.existsUnique_monoidHom`: the universal property.
-/

open Set Topology unitInterval FundamentalGroup

noncomputable section

namespace FurtherProofs.GraphManifold

/-- The heights of a collar. -/
abbrev CollarHeight : Type := ↥(Ico (0 : ℝ) 1)

/-- The height at which the collar starts. -/
def CollarHeight.zero : CollarHeight := ⟨0, by simp⟩

/-- A height times a number of the unit interval. -/
def CollarHeight.scale (s : I) (r : CollarHeight) : CollarHeight :=
  ⟨s * r, mul_nonneg s.2.1 r.2.1, (mul_le_of_le_one_left r.2.1 s.2.2).trans_lt r.2.2⟩

instance : SimplyConnectedSpace CollarHeight :=
  have := (convex_Ico (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  inferInstance

variable {U P T : Type*} [TopologicalSpace U] [TopologicalSpace P] [TopologicalSpace T]

/-- A closed piece is a deformation retract of its union with a collar outside. -/
theorem exists_retraction_of_collar {i : C(P, U)} {κ : C(T × CollarHeight, U)}
    (hi : IsClosedEmbedding i) (hκ : IsClosedEmbedding κ) (hcov : ∀ u, u ∈ range i ∨ u ∈ range κ)
    (h0 : ∀ t, κ (t, .zero) ∈ range i) (hmeet : ∀ q, κ q ∈ range i → q.2 = .zero) :
    ∃ r : C(U, P), r.comp i = ContinuousMap.id P ∧
      (i.comp r).HomotopicRel (ContinuousMap.id U) (range i) := by
  let q : C((I × P) ⊕ (I × (T × CollarHeight)), I × U) :=
    ⟨Sum.elim (Prod.map id i) (Prod.map id κ), by fun_prop⟩
  have hq : IsQuotientMap q := by
    refine IsClosedMap.isQuotientMap ?_ q.continuous ?_
    · exact (IsClosedEmbedding.id.prodMap hi).isClosedMap.sumElim
        (IsClosedEmbedding.id.prodMap hκ).isClosedMap
    · rintro ⟨s, u⟩
      rcases hcov u with ⟨p, rfl⟩ | ⟨p, rfl⟩
      exacts [⟨.inl (s, p), rfl⟩, ⟨.inr (s, p), rfl⟩]
  let v : C((I × P) ⊕ (I × (T × CollarHeight)), U) :=
    ⟨Sum.elim (fun z => i z.2) fun z => κ (z.2.1, .scale z.1 z.2.2), by
      unfold CollarHeight.scale
      fun_prop⟩
  have hκi : ∀ (s : I) p z, i p = κ z → i p = κ (z.1, .scale s z.2) := fun s p z h => by
    have hz := hmeet z ⟨p, h⟩
    rw [h]
    refine congrArg κ (Prod.ext rfl (Subtype.ext ?_))
    simp [CollarHeight.scale, CollarHeight.zero, hz]
  have hv : Function.FactorsThrough v q := by
    rintro (⟨s, p⟩ | ⟨s, p⟩) (⟨s', p'⟩ | ⟨s', p'⟩) h <;> obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
    exacts [h, hκi _ _ _ h, (hκi _ _ _ h.symm).symm,
      congrArg (fun z => κ (z.1, .scale s z.2)) (hκ.injective h)]
  let H : C(I × U, U) := hq.lift v hv
  have hHi : ∀ s p, H (s, i p) = i p := fun s p =>
    DFunLike.congr_fun (hq.lift_comp v hv) (.inl (s, p))
  have hHκ : ∀ s z, H (s, κ z) = κ (z.1, .scale s z.2) := fun s z =>
    DFunLike.congr_fun (hq.lift_comp v hv) (.inr (s, z))
  have hH0 : ∀ u, H (0, u) ∈ range i := fun u => by
    rcases hcov u with ⟨p, rfl⟩ | ⟨z, rfl⟩
    · exact ⟨p, (hHi 0 p).symm⟩
    · rw [hHκ, show CollarHeight.scale 0 z.2 = .zero from Subtype.ext (zero_mul _)]
      exact h0 _
  let r : C(U, P) := ⟨fun u => hi.isEmbedding.toHomeomorph.symm ⟨H (0, u), hH0 u⟩, by fun_prop⟩
  have hr : ∀ u, i (r u) = H (0, u) := fun u =>
    congrArg Subtype.val (hi.isEmbedding.toHomeomorph.apply_symm_apply ⟨H (0, u), hH0 u⟩)
  refine ⟨r, ContinuousMap.ext fun p => hi.injective ((hr _).trans (hHi 0 p)), ⟨{
    toContinuousMap := H
    map_zero_left := fun u => (hr u).symm
    map_one_left := fun u => ?_
    prop' := ?_ }⟩⟩
  · rcases hcov u with ⟨p, rfl⟩ | ⟨z, rfl⟩
    · exact hHi 1 p
    · exact (hHκ 1 z).trans (congrArg κ (Prod.ext rfl (Subtype.ext (one_mul _))))
  · rintro s _ ⟨p, rfl⟩
    exact (hHi s p).trans ((hr (i p)).trans (hHi 0 p)).symm

/-- A closed piece has the fundamental group of its union with a collar outside. -/
theorem bijective_mapOfEq_of_collar {i : C(P, U)} {κ : C(T × CollarHeight, U)}
    (hi : IsClosedEmbedding i) (hκ : IsClosedEmbedding κ) (hcov : ∀ u, u ∈ range i ∨ u ∈ range κ)
    (h0 : ∀ t, κ (t, .zero) ∈ range i) (hmeet : ∀ q, κ q ∈ range i → q.2 = .zero) {p : P} {u : U}
    (hp : i p = u) : Function.Bijective (mapOfEq i hp) := by
  obtain ⟨r, hr, ⟨H⟩⟩ := exists_retraction_of_collar hi hκ hcov h0 hmeet
  refine bijective_mapOfEq_of_homotopicRel i r hp (hp ▸ DFunLike.congr_fun hr p)
    (hr ▸ .refl _) ⟨H.toHomotopy, fun t x hx => H.prop' t x ?_⟩
  exact ⟨p, hp.trans (mem_singleton_iff.1 hx).symm⟩

section Union

variable {X Q : Type*} [TopologicalSpace X] [TopologicalSpace Q] {i : C(P, X)} {k : C(Q, X)}
  {α : C(T × CollarHeight, P)} {β : C(T × CollarHeight, Q)}

/-- A piece with the collar outside is open. -/
theorem isOpen_union_collar (hk : IsClosedEmbedding k) (hcov : ∀ x, x ∈ range i ∨ x ∈ range k)
    (hβ : IsOpen (range β)) (hmeet : ∀ q, k q ∈ range i → q ∈ range β) :
    IsOpen (range i ∪ range (k ∘ β)) := by
  have h : (range i ∪ range (k ∘ β))ᶜ = k '' (range β)ᶜ := by
    ext x
    constructor
    · intro hx
      obtain ⟨q, rfl⟩ := (hcov x).resolve_left fun h => hx (.inl h)
      exact ⟨q, fun ⟨z, hz⟩ => hx (.inr ⟨z, congrArg k hz⟩), rfl⟩
    · rintro ⟨q, hq, rfl⟩ (h | ⟨z, hz⟩)
      exacts [hq (hmeet q h), hq ⟨z, hk.injective hz⟩]
  exact isClosed_compl_iff.1 (h ▸ hk.isClosedMap _ hβ.isClosed_compl)

/-- A map into a subset. -/
def toSubset (i : C(P, X)) (S : Set X) (h : ∀ p, i p ∈ S) : C(P, S) :=
  ⟨S.codRestrict i h, i.continuous.codRestrict h⟩

/-- The image in the subset. -/
theorem mem_range_toSubset {S : Set X} (h : ∀ p, i p ∈ S) (y : S) :
    y ∈ range (toSubset i S h) ↔ (y : X) ∈ range i :=
  ⟨fun ⟨z, hz⟩ => ⟨z, congrArg Subtype.val hz⟩, fun ⟨z, hz⟩ => ⟨z, Subtype.ext hz⟩⟩

/-- An embedding is closed in a subset in which its image is that of a closed set. -/
theorem isClosedEmbedding_toSubset {S C : Set X} (h : ∀ p, i p ∈ S) (hi : IsEmbedding i)
    (hC : IsClosed C) (hSC : ∀ x ∈ S, x ∈ range i ↔ x ∈ C) :
    IsClosedEmbedding (toSubset i S h) := by
  refine ⟨hi.codRestrict S h, ?_⟩
  rw [show range (toSubset i S h) = Subtype.val ⁻¹' C from
    Set.ext fun y => (mem_range_toSubset h y).trans (hSC y y.2)]
  exact hC.preimage continuous_subtype_val

/-- A map into a subset, followed by the inclusion, induces what the map does. -/
theorem map_val_mapOfEq_toSubset {S : Set X} (h : ∀ p, i p ∈ S) {p : P} {x : X} (hx : x ∈ S)
    (hp : i p = x) (c : FundamentalGroup P p) :
    map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)) ⟨x, hx⟩
      (mapOfEq (toSubset i S h) (Subtype.ext hp : _ = (⟨x, hx⟩ : S)) c) = mapOfEq i hp c := by
  rw [← mapOfEq_rfl_apply]
  exact DFunLike.congr_fun (mapOfEq_comp (toSubset i S h) ⟨Subtype.val, continuous_subtype_val⟩
    (Subtype.ext hp : toSubset i S h p = ⟨x, hx⟩) rfl hp) c

/-- A piece has the fundamental group of the subset that it makes with a collar outside. -/
theorem bijective_mapOfEq_toSubset {κ : C(T × CollarHeight, X)} (hi : IsEmbedding i)
    (hκ : IsEmbedding κ) {S C D : Set X} (hC : IsClosed C) (hD : IsClosed D)
    (hS : S = range i ∪ range κ)
    (hSC : ∀ x ∈ S, x ∈ range i ↔ x ∈ C) (hSD : ∀ x ∈ S, x ∈ range κ ↔ x ∈ D)
    (h0 : ∀ t, κ (t, .zero) ∈ range i) (hmeet : ∀ q, κ q ∈ range i → q.2 = .zero)
    (hiS : ∀ p, i p ∈ S) {p : P} {x : X} (hx : x ∈ S) (hp : i p = x) :
    Function.Bijective (mapOfEq (toSubset i S hiS) (Subtype.ext hp : _ = (⟨x, hx⟩ : S))) := by
  have hκS : ∀ z, κ z ∈ S := fun z => hS ▸ .inr ⟨z, rfl⟩
  refine bijective_mapOfEq_of_collar (κ := toSubset κ S hκS)
    (isClosedEmbedding_toSubset hiS hi hC hSC) (isClosedEmbedding_toSubset hκS hκ hD hSD)
    (fun u => ?_)
    (fun t => (mem_range_toSubset hiS _).2 (h0 t))
    (fun q hq => hmeet q ((mem_range_toSubset hiS _).1 hq)) _
  rw [mem_range_toSubset, mem_range_toSubset]
  exact hS.subset u.2

/-- Two chains of maps that agree induce one map. -/
theorem map_mapOfEq_map_eq {A B C D E : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D] [TopologicalSpace E] (s : C(A, B)) (φ : C(B, C))
    (ι : C(C, D)) (a : C(A, E)) (ψ : C(E, D)) {x : A} {y : C} (hφ : φ (s x) = y)
    (hψ : ψ (a x) = ι y) (h : ∀ z, ι (φ (s z)) = ψ (a z)) (d : FundamentalGroup A x) :
    map ι y (mapOfEq φ hφ (map s x d)) = mapOfEq ψ hψ (map a x d) := by
  subst hφ
  obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective d
  rw [mapOfEq_rfl_apply, mapOfEq_apply]
  show Path.Homotopic.Quotient.mk (((l.map s.continuous).map φ.continuous).map ι.continuous) =
    (Path.Homotopic.Quotient.mk ((l.map a.continuous).map ψ.continuous)).cast hψ.symm hψ.symm
  rw [← Path.Homotopic.Quotient.mk_cast]
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => h (l t)))

/-- The start of a collar. -/
def collarStart (α : C(T × CollarHeight, P)) : C(T, P) :=
  α.comp (sliceLeft .zero)

/-- One of two closed pieces has the fundamental group of its union with a collar in the other. -/
theorem bijective_mapOfEq_union (hi : IsClosedEmbedding i) (hk : IsClosedEmbedding k)
    (hβ : IsEmbedding β) (h0 : ∀ t, k (collarStart β t) ∈ range i)
    (hmeet : ∀ q, k q ∈ range i → q ∈ range (collarStart β)) {S : Set X}
    (hS : S = range i ∪ range (k.comp β)) (hiS : ∀ p, i p ∈ S) {p : P} {x : X} (hx : x ∈ S)
    (hp : i p = x) :
    Function.Bijective (mapOfEq (toSubset i S hiS) (Subtype.ext hp : _ = (⟨x, hx⟩ : S))) := by
  refine bijective_mapOfEq_toSubset hi.isEmbedding (hk.isEmbedding.comp hβ)
    hi.isClosed_range hk.isClosed_range hS (fun x _ => Iff.rfl) (fun x hx => ⟨?_, ?_⟩) h0
    (fun q hq => ?_) hiS hx hp
  · rintro ⟨z, rfl⟩
    exact ⟨β z, rfl⟩
  · rintro ⟨q, rfl⟩
    rcases hS.subset hx with h | h
    · obtain ⟨t, rfl⟩ := hmeet q h
      exact ⟨(t, .zero), rfl⟩
    · exact h
  · obtain ⟨t, ht⟩ := hmeet _ hq
    exact (congrArg Prod.snd (hβ.injective ht)).symm

/-- **The Seifert-van Kampen theorem for two closed pieces** whose intersection is path connected
and collared in both of them: homomorphisms of the fundamental groups of the pieces that agree on
the intersection extend in exactly one way to the fundamental group of the space. -/
theorem IsGluedAlong.existsUnique_monoidHom_of_eq [PathConnectedSpace P] [PathConnectedSpace Q]
    [PathConnectedSpace T] (h : IsGluedAlong i k (collarStart α) (collarStart β))
    (hα : IsOpenEmbedding α) (hβ : IsOpenEmbedding β) (t₀ : T) {x₀ : X}
    (hp : i (collarStart α t₀) = x₀) (hq : k (collarStart β t₀) = x₀) {H : Type*} [Group H]
    (f : FundamentalGroup P (collarStart α t₀) →* H)
    (g : FundamentalGroup Q (collarStart β t₀) →* H)
    (hfg : f.comp (map (collarStart α) t₀) = g.comp (map (collarStart β) t₀)) :
    ∃! h : FundamentalGroup X x₀ →* H, h.comp (mapOfEq i hp) = f ∧ h.comp (mapOfEq k hq) = g := by
  have hi := h.left
  have hk := h.right
  have hcov : ∀ x, x ∈ range i ∨ x ∈ range k := fun x => h.cover.symm.subset (mem_univ x)
  have hαβ : ∀ t, i (collarStart α t) = k (collarStart β t) := fun t =>
    (h.eq_iff _ _).2 ⟨t, rfl, rfl⟩
  have hmeet := fun p q => (h.eq_iff p q).1
  set U := range i ∪ range (k.comp β)
  set V := range k ∪ range (i.comp α)
  have hkU : ∀ q, k q ∈ range i → q ∈ range (collarStart β) := fun q ⟨p, h⟩ =>
    let ⟨t, _, ht⟩ := hmeet p q h
    ⟨t, ht.symm⟩
  have hiV : ∀ p, i p ∈ range k → p ∈ range (collarStart α) := fun p ⟨q, h⟩ =>
    let ⟨t, ht, _⟩ := hmeet p q h.symm
    ⟨t, ht.symm⟩
  have hU : IsOpen U := isOpen_union_collar hk hcov hβ.isOpen_range fun q h => by
    obtain ⟨t, rfl⟩ := hkU q h
    exact ⟨(t, .zero), rfl⟩
  have hV : IsOpen V := isOpen_union_collar hi (fun x => (hcov x).symm) hα.isOpen_range
    fun p h => by
      obtain ⟨t, rfl⟩ := hiV p h
      exact ⟨(t, .zero), rfl⟩
  have hxU : x₀ ∈ U := .inl ⟨_, hp⟩
  have hxV : x₀ ∈ V := .inl ⟨_, hq⟩
  have hiU : ∀ p, i p ∈ U := fun p => .inl ⟨p, rfl⟩
  have hkV : ∀ q, k q ∈ V := fun q => .inl ⟨q, rfl⟩
  have hpU : toSubset i U hiU (collarStart α t₀) = ⟨x₀, hxU⟩ := Subtype.ext hp
  have hqV : toSubset k V hkV (collarStart β t₀) = ⟨x₀, hxV⟩ := Subtype.ext hq
  have hUb := bijective_mapOfEq_union hi hk hβ.isEmbedding (fun t => ⟨_, hαβ t⟩) hkU
    (S := U) rfl hiU hxU hp
  have hVb := bijective_mapOfEq_union hk hi hα.isEmbedding (fun t => ⟨_, (hαβ t).symm⟩) hiV
    (S := V) rfl hkV hxV hq
  have hW : U ∩ V = range (i.comp α) ∪ range (k.comp β) := by
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨⟨p, rfl⟩ | h, ⟨q, hq⟩ | h'⟩
      · obtain ⟨t, rfl⟩ := hiV p ⟨q, hq⟩
        exact .inl ⟨(t, .zero), rfl⟩
      · exact .inl h'
      · exact .inr h
      · exact .inr h
    · rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
      exacts [⟨hiU _, .inr ⟨z, rfl⟩⟩, ⟨.inr ⟨z, rfl⟩, hkV _⟩]
  have hiW : ∀ z, i.comp α z ∈ U ∩ V := fun z => hW ▸ .inl ⟨z, rfl⟩
  have hWb := bijective_mapOfEq_toSubset (i := i.comp α) (κ := k.comp β)
    (hi.isEmbedding.comp hα.isEmbedding) (hk.isEmbedding.comp hβ.isEmbedding) hi.isClosed_range
    hk.isClosed_range hW
    (fun x hx => ⟨fun ⟨z, hz⟩ => ⟨α z, hz⟩, fun ⟨p, h⟩ => by
      rcases hW.subset hx with h' | ⟨z, hz⟩
      · exact h'
      · obtain ⟨t, rfl⟩ := hiV p ⟨β z, hz.trans h.symm⟩
        exact ⟨(t, .zero), h⟩⟩)
    (fun x hx => ⟨fun ⟨z, hz⟩ => ⟨β z, hz⟩, fun ⟨q, h⟩ => by
      rcases hW.subset hx with ⟨z, hz⟩ | h'
      · obtain ⟨t, rfl⟩ := hkU q ⟨α z, hz.trans h.symm⟩
        exact ⟨(t, .zero), h⟩
      · exact h'⟩)
    (fun t => ⟨(t, .zero), hαβ t⟩)
    (fun z ⟨w, h⟩ => by
      obtain ⟨t, ht⟩ := hkU (β z) ⟨α w, h⟩
      exact (congrArg Prod.snd (hβ.injective ht)).symm)
    hiW ⟨hxU, hxV⟩ (p := (t₀, .zero)) hp
  let eU := MulEquiv.ofBijective _ hUb
  let eV := MulEquiv.ofBijective _ hVb
  have hUc : IsPathConnected U := (isPathConnected_range i.continuous).union
    (isPathConnected_range (k.comp β).continuous) ⟨_, ⟨_, hαβ t₀⟩, (t₀, .zero), rfl⟩
  have hVc : IsPathConnected V := (isPathConnected_range k.continuous).union
    (isPathConnected_range (i.comp α).continuous) ⟨_, ⟨_, (hαβ t₀).symm⟩, (t₀, .zero), rfl⟩
  have hWc : IsPathConnected (U ∩ V) := hW ▸ (isPathConnected_range (i.comp α).continuous).union
    (isPathConnected_range (k.comp β).continuous)
      ⟨_, ⟨(t₀, .zero), rfl⟩, (t₀, .zero), (hαβ t₀).symm⟩
  have hUV : U ∪ V = univ := eq_univ_of_forall fun x => (hcov x).imp .inl .inl
  -- the loops of the overlap are those of the intersection
  have hloop : ∀ c, ∃ d : FundamentalGroup T t₀,
      map (ContinuousMap.inclusion inter_subset_left) (⟨x₀, hxU, hxV⟩ : ↥(U ∩ V)) c =
        mapOfEq (toSubset i U hiU) hpU (map (collarStart α) t₀ d) ∧
      map (ContinuousMap.inclusion inter_subset_right) (⟨x₀, hxU, hxV⟩ : ↥(U ∩ V)) c =
        mapOfEq (toSubset k V hkV) hqV (map (collarStart β) t₀ d) := by
    intro c
    obtain ⟨c, rfl⟩ := hWb.2 c
    obtain ⟨d, rfl⟩ := (fstMulEquiv t₀ CollarHeight.zero).symm.surjective c
    rw [fstMulEquiv_symm_apply]
    have h1 : toSubset (i.comp α) (U ∩ V) hiW (sliceLeft .zero t₀) = ⟨x₀, hxU, hxV⟩ :=
      Subtype.ext hp
    exact ⟨d, map_mapOfEq_map_eq _ _ (ContinuousMap.inclusion inter_subset_left) (collarStart α)
      (toSubset i U hiU) h1 hpU (fun t => rfl) d,
      map_mapOfEq_map_eq _ _ (ContinuousMap.inclusion inter_subset_right) (collarStart β)
      (toSubset k V hkV) h1 hqV (fun t => Subtype.ext (hαβ t)) d⟩
  obtain ⟨h, ⟨hf, hg⟩, huniq⟩ := existsUnique_monoidHom_of_isOpen_union hU hV hUV hUc hVc hWc hxU
    hxV (f.comp eU.symm.toMonoidHom) (g.comp eV.symm.toMonoidHom) fun c => by
      obtain ⟨d, hdU, hdV⟩ := hloop c
      rw [hdU, hdV]
      exact (congrArg f (eU.symm_apply_apply _)).trans ((DFunLike.congr_fun hfg d).trans
        (congrArg g (eV.symm_apply_apply _)).symm)
  have hval : ∀ h' : FundamentalGroup X x₀ →* H,
      h'.comp (mapOfEq i hp) = (h'.comp (map ⟨Subtype.val, continuous_subtype_val⟩
        (⟨x₀, hxU⟩ : U))).comp eU.toMonoidHom ∧
      h'.comp (mapOfEq k hq) = (h'.comp (map ⟨Subtype.val, continuous_subtype_val⟩
        (⟨x₀, hxV⟩ : V))).comp eV.toMonoidHom := fun h' =>
    ⟨MonoidHom.ext fun c => congrArg h' (map_val_mapOfEq_toSubset hiU hxU hp c).symm,
      MonoidHom.ext fun c => congrArg h' (map_val_mapOfEq_toSubset hkV hxV hq c).symm⟩
  refine ⟨h, ⟨?_, ?_⟩, fun h' ⟨hf', hg'⟩ => huniq h' ⟨?_, ?_⟩⟩
  · rw [(hval h).1, hf]
    exact MonoidHom.ext fun c => congrArg f (eU.symm_apply_apply c)
  · rw [(hval h).2, hg]
    exact MonoidHom.ext fun c => congrArg g (eV.symm_apply_apply c)
  · rw [← hf', (hval h').1]
    exact MonoidHom.ext fun c => congrArg _ (eU.apply_symm_apply c).symm
  · rw [← hg', (hval h').2]
    exact MonoidHom.ext fun c => congrArg _ (eV.apply_symm_apply c).symm

/-- A subspace that is the start of an open collar. -/
def HasOpenCollar (a : T → P) : Prop :=
  ∃ α : T × CollarHeight → P, IsOpenEmbedding α ∧ ∀ t, α (t, .zero) = a t

/-- The map that a continuous map induces on fundamental groups, with the base points joined by a
path. -/
def pathMap (k : C(Q, X)) {q : Q} {x y : X} (γ : Path x y) (h : k q = y) :
    FundamentalGroup Q q →* FundamentalGroup X x :=
  (fundamentalGroupMulEquivOfPath γ).symm.toMonoidHom.comp (mapOfEq k h)

/-- **The Seifert-van Kampen theorem for two closed pieces** whose intersection is path connected
and collared in both of them, at a base point of the first piece that is joined to the intersection
by a path. -/
theorem IsGluedAlong.existsUnique_monoidHom [PathConnectedSpace P] [PathConnectedSpace Q]
    [PathConnectedSpace T] {a : C(T, P)} {b : C(T, Q)} (h : IsGluedAlong i k a b)
    (ha : HasOpenCollar a) (hb : HasOpenCollar b) {t₀ : T} {p₀ : P} (γ : Path p₀ (a t₀))
    (hab : k (b t₀) = i (a t₀)) {H : Type*} [Group H] (f : FundamentalGroup P p₀ →* H)
    (g : FundamentalGroup Q (b t₀) →* H) (hfg : f.comp (pathMap a γ rfl) = g.comp (map b t₀)) :
    ∃! h : FundamentalGroup X (i p₀) →* H, h.comp (map i p₀) = f ∧
      h.comp (pathMap k (γ.map i.continuous) hab) = g := by
  obtain ⟨α, hα, hα'⟩ := ha
  obtain ⟨β, hβ, hβ'⟩ := hb
  obtain rfl : collarStart ⟨α, hα.continuous⟩ = a := ContinuousMap.ext hα'
  obtain rfl : collarStart ⟨β, hβ.continuous⟩ = b := ContinuousMap.ext hβ'
  let e := fundamentalGroupMulEquivOfPath γ
  let e' := fundamentalGroupMulEquivOfPath (γ.map i.continuous)
  have he : ∀ c, e' (map i p₀ c) = map i _ (e c) := fun c =>
    (map_fundamentalGroupMulEquivOfPath i γ c).symm
  obtain ⟨h, ⟨hf, hg⟩, huniq⟩ := h.existsUnique_monoidHom_of_eq hα hβ t₀ rfl hab
    (f.comp e.symm.toMonoidHom) g (MonoidHom.ext fun c => by
      rw [← hfg]
      exact congrArg (f ∘ e.symm) (mapOfEq_rfl_apply _ c).symm)
  refine ⟨h.comp e'.toMonoidHom, ⟨MonoidHom.ext fun c => ?_, MonoidHom.ext fun c => ?_⟩,
    fun h' ⟨hf', hg'⟩ => ?_⟩
  · show h (e' (map i p₀ c)) = f c
    rw [he, ← mapOfEq_rfl_apply]
    exact (DFunLike.congr_fun hf (e c)).trans (congrArg f (e.symm_apply_apply c))
  · show h (e' (e'.symm (mapOfEq k hab c))) = g c
    rw [e'.apply_symm_apply]
    exact DFunLike.congr_fun hg c
  · rw [← huniq (h'.comp e'.symm.toMonoidHom) ⟨MonoidHom.ext fun c => ?_, hg'⟩]
    · exact MonoidHom.ext fun c => congrArg h' (e'.symm_apply_apply c).symm
    · show h' (e'.symm (mapOfEq i rfl c)) = f (e.symm c)
      rw [mapOfEq_rfl_apply, ← hf']
      refine congrArg h' (e'.symm_apply_eq.2 ?_)
      rw [he, e.apply_symm_apply]

end Union

end FurtherProofs.GraphManifold
