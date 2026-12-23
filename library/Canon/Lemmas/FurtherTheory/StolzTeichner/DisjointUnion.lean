import Canon.Lemmas.FurtherTheory.StolzTeichner.ClosedSurface
import Canon.Lemmas.FurtherTheory.StolzTeichner.GluedOver

/-!
# Disjoint unions of bordisms

Two supermanifolds, families of surfaces, collars or bordisms are indexed by `Bool`, so that what
holds for both parts of their disjoint union is stated once.

## Main definitions

* `FurtherTheory.CSManifold.IsCoproduct a`: the supermanifold `M` is the disjoint union of the
  images of the open embeddings `a i : A i → M`.

## Main results

* `FurtherTheory.Collar.exists_isCoproduct`: two collars have a disjoint union.
* `FurtherTheory.Bordism.Over.exists_union`: two bordisms over a manifold have a disjoint union.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheory

open CSManifold

namespace CSManifold

variable {K L M N W : CSManifold.{u}}

/-- A morphism from the supermanifold without points is an isomorphism onto the empty subset. -/
theorem Hom.isIsoOnto_bot [IsEmpty W.space] (i : Hom W M) : i.IsIsoOnto ⊥ :=
  ⟨fun x => isEmptyElim x, fun _ _ hf =>
    have : IsEmpty _ := ⟨hf⟩
    ⟨default, Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩⟩

/-- A morphism is an embedding if its restrictions to the preimages of open subsets that cover its
image are. -/
theorem Hom.isEmbedding_of_cover {g : Hom K M} (h : ∀ x, ∃ (U : Opens M.space) (N : CSManifold.{u})
    (k : Hom N K), g x ∈ U ∧ k.IsIsoOnto (Opens.comap g.toContinuousMap U) ∧
      (g.comp k).IsEmbedding) : g.IsEmbedding := by
  choose U N k hU hk he using h
  refine ⟨isEmbedding_of_iSup_eq_top_of_preimage_subset_range _ g.toContinuousMap.continuous U
    (range_subset_iff.2 fun x => Opens.mem_iSup.2 ⟨x, hU x⟩) (fun x => (N x).space) (fun x => k x)
    (fun x => (k x).toContinuousMap.continuous) (fun x => (hk x).isOpenEmbedding.2.ge)
    fun x => (he x).isEmbedding, fun V b x hx => ?_⟩
  obtain ⟨y, hy⟩ := (hk x).isOpenEmbedding.2.ge (hU x)
  obtain ⟨W, hW, a, hyW, ha⟩ := (he x).exists_pullback_eq ((k x).pullback V b) y
    ((congrArg (· ∈ V) hy).mpr hx)
  have hle : Opens.comap g.toContinuousMap (W ⊓ U x) ≤ V := fun z hz => by
    obtain ⟨w, rfl⟩ := (hk x).isOpenEmbedding.2.ge hz.2
    exact hW hz.1
  refine ⟨W ⊓ U x, hle, M.restrict inf_le_left a, ⟨(congrArg (g · ∈ W) hy).mp hyW, hU x⟩,
    ((hk x).bijective_pullback (V := Opens.comap g.toContinuousMap (W ⊓ U x))
      fun z hz => hz.2).1 ?_⟩
  rw [g.pullback_restrict, (k x).pullback_restrict, (k x).pullback_restrict]
  exact (congrArg ((N x).restrict _) ha).trans ((N x).restrict_restrict _ _ _)

/-- A morphism after one that is defined on an open subset. -/
theorem LocalHom.ofHom_comp_agreeNear (s : Hom M N) (φ : LocalHom K M) {C : Set K.space}
    (hC : C ⊆ φ.domain) : ((ofHom s).comp φ).AgreeNear C ⟨φ.domain, s.comp φ.map⟩ :=
  ⟨φ.domain, fun _ hx => mem_domain_comp.2 ⟨hx, trivial⟩, le_rfl, hC,
    (comp_map_comp_inclusion (ofHom s) φ _ le_rfl fun _ => trivial).trans (congrArg s.comp
      (incl_comp_lift (φ.map.comp (K.inclusion le_rfl)) (U := ⊤) fun _ => trivial))⟩

theorem LocalHom.agreeNear_comp_toSub {φ : LocalHom K L} {s : Hom M N}
    {b : Hom (K.sub φ.domain) M} {a : Hom L N} (e : s.comp b = a.comp φ.map) {C : Set K.space}
    (hC : C ⊆ φ.domain) : ((ofHom s).comp ((ofHom b).comp (toSub φ.domain))).AgreeNear C
      ((ofHom a).comp φ) :=
  ((AgreeNear.refl (ofHom s) (A := univ) (subset_univ _)).comp
    (ofHom_comp_agreeNear b (toSub φ.domain) hC) (subset_univ _)).trans
      ((ofHom_comp_agreeNear s ⟨φ.domain, b⟩ hC).trans (e ▸ (ofHom_comp_agreeNear a φ hC).symm))

variable {A : Bool → CSManifold.{u}}

/-- The supermanifold `M` is the disjoint union of the images of the open embeddings `a false` and
`a true`. -/
structure IsCoproduct (a : ∀ i, Hom (A i) M) : Prop where
  exists_isIsoOnto : ∀ i, ∃ U, (a i).IsIsoOnto U
  bijective : Function.Bijective fun x : Σ i, (A i).space => a x.1 x.2

theorem IsUnion.isCoproduct [IsEmpty W.space] {a : ∀ i, Hom (A i) M} {i : Hom W (A false)}
    {j : Hom W (A true)} (h : IsUnion (a false) (a true) i j) : IsCoproduct a where
  exists_isIsoOnto := Bool.forall_bool.2 ⟨h.exists_left, h.exists_right⟩
  bijective := by
    have hd (x y) : a false x ≠ a true y := fun e => isEmptyElim (h.apply_eq_iff.1 e).choose
    refine ⟨?_, fun m => ?_⟩
    · rintro ⟨_ | _, x⟩ ⟨_ | _, y⟩ e
      · exact congrArg _ (h.exists_left.choose_spec.isOpenEmbedding.1.injective e)
      · exact (hd _ _ e).elim
      · exact (hd _ _ e.symm).elim
      · exact congrArg _ (h.exists_right.choose_spec.isOpenEmbedding.1.injective e)
    · exact (h.cover.ge (mem_univ m)).elim (fun ⟨x, e⟩ => ⟨⟨_, x⟩, e⟩) fun ⟨x, e⟩ => ⟨⟨_, x⟩, e⟩

namespace IsCoproduct

variable {a : ∀ i, Hom (A i) M} (h : IsCoproduct a)

include h

theorem isUnion [IsEmpty W.space] (i : Hom W (A false)) (j : Hom W (A true)) :
    IsUnion (a false) (a true) i j where
  comm := Subsingleton.elim _ _
  exists_left := h.exists_isIsoOnto _
  exists_right := h.exists_isIsoOnto _
  exists_inter := ⟨⊥, i.isIsoOnto_bot⟩
  cover := eq_univ_of_forall fun m => by
    obtain ⟨⟨_ | _, x⟩, e⟩ := h.bijective.2 m
    exacts [.inl ⟨x, e⟩, .inr ⟨x, e⟩]
  inter := by
    rintro _ ⟨⟨x, rfl⟩, y, e⟩
    cases h.bijective.1 (a₁ := ⟨true, y⟩) (a₂ := ⟨false, x⟩) e

theorem existsUnique_hom (f : ∀ i, Hom (A i) N) : ∃! s : Hom M N, ∀ i, s.comp (a i) = f i := by
  simp only [Bool.forall_bool]
  exact (h.isUnion (W := emptyManifold 0 0) default default).existsUnique_hom
    (Subsingleton.elim _ _)

theorem isOpenEmbedding (i : Bool) : Topology.IsOpenEmbedding (a i) :=
  (h.exists_isIsoOnto i).choose_spec.isOpenEmbedding.1

theorem subset_iff {s t : Set M.space} : s ⊆ t ↔ ∀ i, a i ⁻¹' s ⊆ a i ⁻¹' t := by
  refine ⟨fun h _ => preimage_mono h, fun h' m hm => ?_⟩
  obtain ⟨⟨i, x⟩, rfl⟩ := h.bijective.2 m
  exact h' i hm

theorem set_ext {s t : Set M.space} (e : ∀ i, a i ⁻¹' s = a i ⁻¹' t) : s = t :=
  Subset.antisymm (h.subset_iff.2 fun i => (e i).subset) (h.subset_iff.2 fun i => (e i).superset)

theorem disjoint_iff {s t : Set M.space} :
    Disjoint s t ↔ ∀ i, Disjoint (a i ⁻¹' s) (a i ⁻¹' t) := by
  simp only [← subset_compl_iff_disjoint_right, h.subset_iff, preimage_compl]

theorem preimage_iUnion (Q : ∀ i, Set (A i).space) (i : Bool) :
    a i ⁻¹' (⋃ j, a j '' Q j) = Q i := by
  ext x
  refine ⟨fun hx => ?_, fun hx => mem_iUnion.2 ⟨i, x, hx, rfl⟩⟩
  obtain ⟨j, y, hy, e⟩ := mem_iUnion.1 hx
  cases h.bijective.1 (a₁ := ⟨j, y⟩) (a₂ := ⟨i, x⟩) e
  exact hy

/-- An open subset of each of the two parts. -/
theorem exists_opens (O : ∀ i, Opens (A i).space) :
    ∃ U : Opens M.space, ∀ i, a i ⁻¹' U = O i :=
  ⟨⟨⋃ i, a i '' O i, isOpen_iUnion fun i => (h.isOpenEmbedding i).isOpenMap _ (O i).2⟩,
    h.preimage_iUnion fun i => O i⟩

theorem bijective_sumElim {C : Set M.space} {T : Bool → Type*} {f : ∀ i, T i → C}
    {q : ∀ i, T i → (A i).space} (hq : ∀ i, Function.Injective (q i))
    (hr : ∀ i, range (q i) = a i ⁻¹' C) (hf : ∀ i x, (f i x).1 = a i (q i x)) :
    Function.Bijective (Sum.elim (f false) (f true)) := by
  have hd {i j x y} (e : f i x = f j y) : (⟨i, q i x⟩ : Σ i, (A i).space) = ⟨j, q j y⟩ :=
    h.bijective.1 ((hf i x).symm.trans ((congrArg Subtype.val e).trans (hf j y)))
  have hi (i) : Function.Injective (f i) := fun x y e =>
    hq i (eq_of_heq (Sigma.mk.inj_iff.1 (hd e)).2)
  refine ⟨(hi _).sumElim (hi _) fun x y e => ?_, fun z => ?_⟩
  · cases (Sigma.mk.inj_iff.1 (hd e)).1
  · obtain ⟨⟨i, x⟩, hx⟩ := h.bijective.2 z
    obtain ⟨y, rfl⟩ := (hr i).ge ((congrArg (· ∈ C) hx).mpr z.2)
    have e : f i y = z := Subtype.ext ((hf i y).trans hx)
    cases i
    exacts [⟨.inl y, e⟩, ⟨.inr y, e⟩]

variable {C : Bool → CSManifold.{u}} {k : ∀ i, Hom (C i) K} (hk : IsCoproduct k)
  {f : ∀ i, Hom (C i) (A i)} {g : Hom K M} (e : ∀ i, g.comp (k i) = (a i).comp (f i))

include hk e

theorem preimage_image (P : Set K.space) (i : Bool) : a i ⁻¹' (g '' P) = f i '' (k i ⁻¹' P) := by
  have e' (j x) : g (k j x) = a j (f j x) := congrArg (fun k : Hom (C j) M => k x) (e j)
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz, hx⟩
    obtain ⟨⟨j, y⟩, rfl⟩ := hk.bijective.2 z
    cases h.bijective.1 (a₁ := ⟨j, f j y⟩) (a₂ := ⟨i, x⟩) ((e' j y).symm.trans hx)
    exact ⟨y, hz, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, hy, e' i y⟩

theorem injOn {P : Set K.space} (hf : ∀ i, InjOn (f i) (k i ⁻¹' P)) : InjOn g P := by
  have e' (j x) : g (k j x) = a j (f j x) := congrArg (fun k : Hom (C j) M => k x) (e j)
  intro x hx y hy hxy
  obtain ⟨⟨i, x⟩, rfl⟩ := hk.bijective.2 x
  obtain ⟨⟨j, y⟩, rfl⟩ := hk.bijective.2 y
  obtain ⟨rfl, hxy⟩ := Sigma.mk.inj_iff.1 (h.bijective.1 (a₁ := ⟨i, f i x⟩) (a₂ := ⟨j, f j y⟩)
    ((e' i x).symm.trans (hxy.trans (e' j y))))
  exact congrArg (k i) (hf i hx hy (eq_of_heq hxy))

theorem mem_range {z : K.space} {i : Bool} (hz : g z ∈ range (a i)) : z ∈ range (k i) := by
  obtain ⟨x, hx⟩ := hz
  obtain ⟨⟨j, y⟩, rfl⟩ := hk.bijective.2 z
  cases h.bijective.1 (a₁ := ⟨i, x⟩) (a₂ := ⟨j, f j y⟩)
    (hx.trans (congrArg (fun k : Hom (C j) M => k y) (e j)))
  exact ⟨y, rfl⟩

theorem isEmbedding (hf : ∀ i, (f i).IsEmbedding) : g.IsEmbedding := by
  refine Hom.isEmbedding_of_cover fun x => ?_
  obtain ⟨⟨i, x⟩, rfl⟩ := hk.bijective.2 x
  obtain ⟨U, hU⟩ := h.exists_isIsoOnto i
  obtain ⟨V, hV⟩ := hk.exists_isIsoOnto i
  have e' (j x) : g (k j x) = a j (f j x) := congrArg (fun k : Hom (C j) M => k x) (e j)
  refine ⟨U, C i, k i, (congrArg (· ∈ U) (e' i x)).mpr (hU.1 _), ?_,
    e i ▸ hU.isEmbedding.comp (hf i)⟩
  convert hV
  ext z
  rw [← hV.isOpenEmbedding.2]
  refine ⟨fun hz => h.mem_range hk e (hU.isOpenEmbedding.2.ge hz), ?_⟩
  rintro ⟨y, rfl⟩
  exact (congrArg (· ∈ U) (e' i y)).mpr (hU.1 _)

end IsCoproduct

/-- Two supermanifolds of the same dimension have a disjoint union. -/
theorem exists_isCoproduct {p q : ℕ} (hA : ∀ i, (A i).evenDim = p ∧ (A i).oddDim = q) :
    ∃ (M : CSManifold.{u}) (a : ∀ i, Hom (A i) M), (M.evenDim = p ∧ M.oddDim = q) ∧
      IsCoproduct a := by
  have ht (i) : ∀ x, ∃ t : (A i).Trivialization p q, x ∈ t.domain :=
    (hA i).1 ▸ (hA i).2 ▸ (A i).locallyTrivial
  let W : CSManifold.{u} := emptyManifold 0 0
  obtain ⟨M, a, b, hM, h⟩ := exists_isUnion (default : Hom W (A false)).isIsoOnto_bot
    (default : Hom W (A true)).isIsoOnto_bot (by rw [range_eq_empty]; exact isClosed_empty)
    (ht false) (ht true)
  exact ⟨M, Bool.rec a b, hM, IsUnion.isCoproduct (a := (Bool.rec a b : ∀ i, Hom (A i) M)) h⟩

end CSManifold

/-- A map is proper if it is so on two parts. -/
theorem isProperMap_of_cover {T S : Type*} [TopologicalSpace T] [TopologicalSpace S]
    {T' : Bool → Type*} [∀ i, TopologicalSpace (T' i)] {q : ∀ i, T' i → T}
    (hq : ∀ i, Continuous (q i)) {p : T → S} (hp : Continuous p) (h : ∀ i, IsProperMap (p ∘ q i))
    (hs : ∀ x, ∃ i y, q i y = x) : IsProperMap p := by
  refine isProperMap_of_comp_of_surj ((hq false).sumElim (hq true)) hp
    (Sum.comp_elim p _ _ ▸ isProperMap_sumElim (h _) (h _)) fun x => ?_
  obtain ⟨_ | _, y, e⟩ := hs x
  exacts [⟨.inl y, e⟩, ⟨.inr y, e⟩]

variable {S : CSManifold.{0}}

namespace EuclideanFamily

/-- The isometry from the family without points. -/
def ofEmpty (Y : EuclideanFamily S) : Isometry (.id S) (emptyCollar S).toEuclideanFamily Y :=
  ⟨default, Subsingleton.elim _ _, fun _ h => h.elim⟩

/-- Two families have a disjoint union, each of whose charts belongs to one of them. -/
theorem exists_isCoproduct (Y : Bool → EuclideanFamily S) : ∃ (M : EuclideanFamily S)
    (a : ∀ i, Isometry (.id S) (Y i) M), IsCoproduct (fun i => (a i).map) ∧ ∀ c ∈ M.atlas, ∃ i,
      c.pullback (a i).map ∈ (Y i).atlas ∧ (c.domain : Set M.total.space) ⊆ range (a i).map := by
  obtain ⟨M, a, b, h, hc⟩ := exists_isUnion (Y false).ofEmpty (Y true).ofEmpty
    (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)
    (by rw [range_eq_empty]; exact isClosed_empty)
  refine ⟨M, Bool.rec a b, IsUnion.isCoproduct (a := fun i => (Bool.rec a b i :
    Isometry (.id S) (Y i) M).map) h, fun c h => ?_⟩
  exact (hc c h).elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩

/-- Isometries of the two parts come from an isometry of the union. -/
theorem exists_isometry {Y : Bool → EuclideanFamily S} {M N : EuclideanFamily S}
    {a : ∀ i, Isometry (.id S) (Y i) M} (h : IsCoproduct fun i => (a i).map)
    (f : ∀ i, Isometry (.id S) (Y i) N) :
    ∃ s : Isometry (.id S) M N, ∀ i, s.map.comp (a i).map = (f i).map := by
  obtain ⟨s, hs, -⟩ := existsUnique_isometry (a := a false) (b := a true)
    (h.isUnion (Y false).ofEmpty.map (Y true).ofEmpty.map) (f false) (f true)
    (Subsingleton.elim _ _)
  exact ⟨s, Bool.forall_bool.2 hs⟩

end EuclideanFamily

namespace Collar

/-- An isometry of collars that is defined everywhere is a map if it respects the cores and the
sides. -/
theorem isMap_ofHom_iff {Y Z : Collar S}
    {s : EuclideanFamily.Isometry (.id S) Y.toEuclideanFamily Z.toEuclideanFamily} :
    IsMap (.id S) Y Z (.ofHom s.map) ↔ (∃ c, s.map.comp Y.incl = Z.incl.comp c) ∧
      (Y.plus : Set Y.total.space) ⊆ s.map ⁻¹' Z.plus ∧
        (Y.minus : Set Y.total.space) ⊆ s.map ⁻¹' Z.minus := by
  have e (h) : (LocalHom.ofHom s.map).map.comp (Y.incl.lift h) = s.map.comp Y.incl :=
    congrArg s.map.comp (incl_comp_lift _ _)
  have h (P Q) : (LocalHom.ofHom s.map).image P ⊆ Q ↔ P ⊆ s.map ⁻¹' Q := by
    rw [LocalHom.image_ofHom, image_subset_iff]
  refine ⟨fun ⟨_, ⟨h', c, hc⟩, hp, hm⟩ => ⟨⟨c, (e h').symm.trans hc⟩, (h _ _).1 hp, (h _ _).1 hm⟩,
    fun ⟨⟨c, hc⟩, hp, hm⟩ => ⟨s.isIsometry, ⟨fun _ => trivial, c, (e _).trans hc⟩, (h _ _).2 hp,
      (h _ _).2 hm⟩⟩

/-- Two collars have a disjoint union: an isometry from it is a map if it is so on both parts. -/
theorem exists_isCoproduct (Y : Bool → Collar S) : ∃ (D : Collar S)
    (a : ∀ i, EuclideanFamily.Isometry (.id S) (Y i).toEuclideanFamily D.toEuclideanFamily),
      IsCoproduct (fun i => (a i).map) ∧ (∀ i, IsMap (.id S) (Y i) D (.ofHom (a i).map) ∧
        (a i).map ⁻¹' range D.incl = range (Y i).incl ∧ (a i).map ⁻¹' D.plus = (Y i).plus ∧
          (a i).map ⁻¹' D.minus = (Y i).minus) ∧
      ∀ (Z : Collar S) (s : EuclideanFamily.Isometry (.id S) D.toEuclideanFamily
        Z.toEuclideanFamily), (∀ i, IsMap (.id S) (Y i) Z (.ofHom (s.comp (a i)).map)) →
          IsMap (.id S) D Z (.ofHom s.map) := by
  obtain ⟨M, a, h, hc⟩ := EuclideanFamily.exists_isCoproduct fun i => (Y i).toEuclideanFamily
  obtain ⟨K, k, hK, hk⟩ := CSManifold.exists_isCoproduct fun i =>
    ⟨(Y i).evenDim_core, (Y i).oddDim_core⟩
  obtain ⟨g, hg, -⟩ := hk.existsUnique_hom fun i => (a i).map.comp (Y i).incl
  have hr (i) : (a i).map ⁻¹' range g = range (Y i).incl := by
    rw [← image_univ, h.preimage_image hk hg, preimage_univ, image_univ]
  obtain ⟨plus, hp⟩ := h.exists_opens fun i => (Y i).plus
  obtain ⟨minus, hm⟩ := h.exists_opens fun i => (Y i).minus
  refine ⟨{
    toEuclideanFamily := M
    core := K
    incl := g
    isEmbedding_incl := h.isEmbedding hk hg fun i => (Y i).isEmbedding_incl
    evenDim_core := hK.1
    oddDim_core := hK.2
    z_eq_zbar := fun c hcM => ?_
    isProperMap_core := ?_
    plus := plus
    minus := minus
    disjoint_sides := h.disjoint_iff.2 fun i => hp i ▸ hm i ▸ (Y i).disjoint_sides
    compl_core := ?_
    core_subset_closure := h.subset_iff.2 fun i => ?_ }, a, h, fun i =>
      ⟨isMap_ofHom_iff.2 ⟨⟨k i, (hg i).symm⟩, (hp i).ge, (hm i).ge⟩, hr i, hp i, hm i⟩,
      fun Z s hs => isMap_ofHom_iff.2 ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨i, hi, hr'⟩ := hc c hcM
    obtain ⟨V, hV⟩ := hk.exists_isIsoOnto i
    refine (hV.bijective_pullback (V := Opens.comap g.toContinuousMap c.domain) fun z hz =>
      hV.isOpenEmbedding.2.le (h.mem_range hk hg (hr' hz))).1 ?_
    exact (congrArg (fun f : Hom (Y i).core M.total => (c.pullback f).coords.z =
      (c.pullback f).coords.zbar) (hg i)).mpr ((Y i).z_eq_zbar _ hi)
  · refine isProperMap_of_cover (fun i => (k i).toContinuousMap.continuous)
      (M.proj.comp g).toContinuousMap.continuous (fun i => ?_) fun x => ?_
    · have e := (congrArg M.proj.comp (hg i)).trans
        (congrArg (Hom.comp · (Y i).incl) (a i).proj_comp)
      exact (congrArg (fun f : Hom (Y i).core S => IsProperMap f) e).mpr (Y i).isProperMap_core
    · exact (hk.bijective.2 x).elim fun y e => ⟨y.1, y.2, e⟩
  · exact h.set_ext fun i => by
      rw [preimage_compl, hr, preimage_union, hp, hm, (Y i).compl_core]
  · have e := (h.isOpenEmbedding i).isOpenMap.preimage_closure_eq_closure_preimage
      (h.isOpenEmbedding i).continuous
    rw [preimage_inter, e, e, hr, hp, hm]
    exact (Y i).core_subset_closure
  · choose c hc using fun i => (isMap_ofHom_iff.1 (hs i)).1
    obtain ⟨d, hd, -⟩ := hk.existsUnique_hom c
    refine ⟨d, (hk.existsUnique_hom fun i => Z.incl.comp (c i)).unique (fun i => ?_) fun i =>
      congrArg Z.incl.comp (hd i)⟩
    exact (congrArg s.map.comp (hg i)).trans (hc i)
  · exact h.subset_iff.2 fun i => (hp i).le.trans (isMap_ofHom_iff.1 (hs i)).2.1
  · exact h.subset_iff.2 fun i => (hm i).le.trans (isMap_ofHom_iff.1 (hs i)).2.2

end Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X]

theorem CSManifold.IsCoproduct.exists_smoothMap {A : Bool → CSManifold.{0}} {M : CSManifold.{0}}
    {a : ∀ i, Hom (A i) M} (h : IsCoproduct a) (v : ∀ i, (A i).SmoothMap I X) :
    ∃ u : M.SmoothMap I X, ∀ i, u.comp (a i) = v i := by
  obtain ⟨u, hu⟩ := exists_smoothMap_of_function (v₁ := v false) (v₂ := v true) fun x =>
    (h.isUnion (W := emptyManifold 0 0) default default).existsUnique_function
      (Subsingleton.elim _ _)
  exact ⟨u, Bool.forall_bool.2 hu⟩

theorem CSManifold.Germ.isOver_ofHom {K M : CSManifold.{0}} {a : Hom K M} {v : K.SmoothMap I X}
    {u : M.SmoothMap I X} (e : u.comp a = v) {A : Set K.space} {B : Set M.space}
    (h : A ⊆ (LocalHom.ofHom a).domain ∧ (LocalHom.ofHom a).image A ⊆ B) :
    Germ.IsOver (Quot.mk _ ⟨.ofHom a, h⟩ : Germ A B) v u :=
  ⟨_, rfl, (u.comp_comp _ _).symm.trans (congrArg (SmoothMap.comp · _) e)⟩

theorem CSManifold.Germ.isOver_toSub {K : CSManifold.{0}} (v : K.SmoothMap I X) {U : Opens K.space}
    {A : Set K.space} {B : Set (K.sub U).space}
    (h : A ⊆ (LocalHom.toSub U).domain ∧ (LocalHom.toSub U).image A ⊆ B) :
    Germ.IsOver (Quot.mk _ ⟨.toSub U, h⟩ : Germ A B) v (v.comp (K.incl U)) :=
  ⟨_, rfl, v.comp_comp _ _⟩

namespace Collar

variable {Y : Bool → Collar S} {A : Bool → EuclideanFamily S}
  {φ : ∀ i, LocalHom (Y i).total (A i).total} {M : EuclideanFamily S}

/-- The isometry `s` from `D` to `M` consists of the morphisms `φ i`: the collar `D` is the disjoint
union of the neighbourhoods of the cores of the collars `Y i` on which these are defined, and `M`
that of the families `A i`. -/
structure IsEnd (hφ : ∀ i, range (Y i).incl ⊆ (φ i).domain)
    (a : ∀ i, EuclideanFamily.Isometry (.id S) (A i) M) {D : Collar S}
    (b : ∀ i, EuclideanFamily.Isometry (.id S) ((Y i).sub (hφ i)).toEuclideanFamily
      D.toEuclideanFamily) (s : EuclideanFamily.Isometry (.id S) D.toEuclideanFamily M) : Prop where
  isCoproduct : IsCoproduct fun i => (a i).map
  isCoproduct_collar : IsCoproduct fun i => (b i).map
  isMap : ∀ i, IsMap (.id S) ((Y i).sub (hφ i)) D (.ofHom (b i).map)
  preimage_core : ∀ i, (b i).map ⁻¹' range D.incl = Subtype.val ⁻¹' range (Y i).incl
  preimage_plus : ∀ i, (b i).map ⁻¹' D.plus = Subtype.val ⁻¹' (Y i).plus
  preimage_minus : ∀ i, (b i).map ⁻¹' D.minus = Subtype.val ⁻¹' (Y i).minus
  comp : ∀ i, s.map.comp (b i).map = (a i).map.comp (φ i).map

theorem exists_isEnd (hφ : ∀ i, range (Y i).incl ⊆ (φ i).domain)
    (h : ∀ i, EuclideanFamily.IsIsometry (.id S) (Y i).toEuclideanFamily (A i) (φ i))
    {a : ∀ i, EuclideanFamily.Isometry (.id S) (A i) M} (ha : IsCoproduct fun i => (a i).map) :
    ∃ (D : Collar S) (b : ∀ i, EuclideanFamily.Isometry (.id S) ((Y i).sub (hφ i)).toEuclideanFamily
      D.toEuclideanFamily) (s : EuclideanFamily.Isometry (.id S) D.toEuclideanFamily M),
        IsEnd hφ a b s := by
  obtain ⟨D, b, hb, hD, -⟩ := exists_isCoproduct fun i => (Y i).sub (hφ i)
  obtain ⟨s, hs⟩ := EuclideanFamily.exists_isometry hb fun i => (a i).comp (h i).toIsometry
  exact ⟨D, b, s, ha, hb, fun i => (hD i).1, fun i => (hD i).2.1.trans (Hom.range_lift _ _),
    fun i => (hD i).2.2.1, fun i => (hD i).2.2.2, hs⟩

namespace IsEnd

variable {hφ : ∀ i, range (Y i).incl ⊆ (φ i).domain}
  {a : ∀ i, EuclideanFamily.Isometry (.id S) (A i) M} {D : Collar S}
  {b : ∀ i, EuclideanFamily.Isometry (.id S) ((Y i).sub (hφ i)).toEuclideanFamily
    D.toEuclideanFamily} {s : EuclideanFamily.Isometry (.id S) D.toEuclideanFamily M}
  (h : IsEnd hφ a b s)

include h

theorem preimage_image {P : Set D.total.space} {Q : ∀ i, Set (Y i).total.space}
    (hP : ∀ i, (b i).map ⁻¹' P = Subtype.val ⁻¹' Q i) (i : Bool) :
    (a i).map ⁻¹' (LocalHom.ofHom s.map).image P = (φ i).image (Q i) := by
  rw [LocalHom.image_ofHom, h.isCoproduct.preimage_image h.isCoproduct_collar h.comp, hP]
  rfl

theorem injOn (hi : ∀ i, InjOn (φ i).map (Subtype.val ⁻¹' (Y i).plus)) :
    InjOn (LocalHom.ofHom s.map).map (Subtype.val ⁻¹' D.plus) := fun _ hx _ hy e =>
  Subtype.ext (h.isCoproduct.injOn h.isCoproduct_collar h.comp (P := D.plus)
    (fun i => h.preimage_plus i ▸ hi i) hx hy e)

/-- A neighbourhood of the core consists of neighbourhoods of the cores of both collars. -/
theorem exists_opens {V : Opens D.total.space} (hV : range D.incl ⊆ V) :
    ∃ W : ∀ i, Opens (Y i).total.space, ∀ i, range (Y i).incl ⊆ W i ∧
      (a i).map ⁻¹' (LocalHom.ofHom s.map).image (V ∩ D.plus) = (φ i).image (W i ∩ (Y i).plus) ∧
      (a i).map ⁻¹' (LocalHom.ofHom s.map).image (V ∩ D.minus) =
        (φ i).image (W i ∩ (Y i).minus) := by
  let W (i) : Opens (Y i).total.space := subImage (Opens.comap (b i).map.toContinuousMap V)
  have hW (i) : (b i).map ⁻¹' V = Subtype.val ⁻¹' (W i : Set (Y i).total.space) :=
    (preimage_image_eq _ Subtype.val_injective).symm
  refine ⟨W, fun i => ⟨fun y hy => ⟨⟨y, hφ i hy⟩, hV ((h.preimage_core i).ge hy), rfl⟩,
    h.preimage_image (Q := fun i => W i ∩ (Y i).plus) (fun i => ?_) i,
    h.preimage_image (Q := fun i => W i ∩ (Y i).minus) (fun i => ?_) i⟩⟩
  · rw [preimage_inter, preimage_inter, hW, h.preimage_plus]
    rfl
  · rw [preimage_inter, preimage_inter, hW, h.preimage_minus]
    rfl

/-- The map of one of the two collars. -/
def toMap (i : Bool) : Map (.id S) (Y i) D :=
  Map.comp ⟨Quot.mk _ ⟨_, (h.isMap i).mapsTo⟩, _, rfl, h.isMap i⟩ ((Y i).toSub (hφ i))

theorem isUnion_toMap : (h.toMap false).IsUnion (h.toMap true) :=
  h.isCoproduct_collar.bijective_sumElim (f := fun i => (h.toMap i).germ.toFun)
    (fun i => inclusion_injective (hφ i))
    (fun i => (range_inclusion _).trans (h.preimage_core i).symm) fun _ _ => rfl

theorem exists_isOver (v : ∀ i, (Y i).total.SmoothMap I X) :
    ∃ u : D.total.SmoothMap I X, ∀ i, (h.toMap i).germ.IsOver (v i) u := by
  obtain ⟨u, hu⟩ := h.isCoproduct_collar.exists_smoothMap fun i => (v i).comp ((Y i).total.incl _)
  exact ⟨u, fun i => (Germ.isOver_ofHom (hu i) _).comp (Germ.isOver_toSub (v i) _)⟩

/-- A germ on the union is compatible with smooth maps to a manifold if it is so on both parts. -/
theorem isOver {N : CSManifold.{0}} {C : Set N.space} {g : Germ (range D.incl) C}
    {v : ∀ i, (Y i).total.SmoothMap I X} {u : D.total.SmoothMap I X} {w : N.SmoothMap I X}
    (hu : ∀ i, (h.toMap i).germ.IsOver (v i) u)
    (hg : ∀ i, (g.comp (h.toMap i).germ).IsOver (v i) w) : g.IsOver u w := by
  have hi (i) : EuclideanFamily.IsIsometricGerm (.id S) (Y i).toEuclideanFamily
      D.toEuclideanFamily (h.toMap i).germ :=
    (h.toMap i).exists_isMap.imp fun _ h => ⟨h.1, h.2.1⟩
  refine Germ.isOver_of_cover (hi false) (hi true) (fun y => ?_) (hu _) (hu _) (hg _) (hg _)
  obtain ⟨x | x, e⟩ := h.isUnion_toMap.2 y
  exacts [.inl ⟨x, e⟩, .inr ⟨x, e⟩]

end IsEnd

end Collar

namespace Bordism.Over

theorem exists_union_family {A₀ A₁ : Bool → Collar.Over I X S} (B : ∀ i, Over (A₀ i) (A₁ i)) :
    ∃ (D₀ D₁ : Collar.Over I X S) (D : Over D₀ D₁), Nonempty (Union (B false) (B true) D) := by
  obtain ⟨M, a, ha, -⟩ := EuclideanFamily.exists_isCoproduct fun i => (B i).surface
  obtain ⟨D₀, b, s, h₀⟩ := Collar.exists_isEnd (fun i => (B i).core_subset_source)
    (fun i => (B i).isIsometry_source) ha
  obtain ⟨D₁, c, t, h₁⟩ := Collar.exists_isEnd (fun i => (B i).core_subset_target)
    (fun i => (B i).isIsometry_target) ha
  have hp := h₀.preimage_image h₀.preimage_plus
  have hp' := h₁.preimage_image h₁.preimage_plus
  have hm := h₁.preimage_image h₁.preimage_minus
  have hm' := h₁.preimage_image (P := D₁.minus ∪ range D₁.incl)
    (Q := fun i => (A₁ i).1.minus ∪ range (A₁ i).1.incl) fun i => by
      rw [preimage_union, h₁.preimage_minus, h₁.preimage_core]
      rfl
  have hcore (i) : (a i).map ⁻¹' remainder (.ofHom s.map) (.ofHom t.map) = (B i).core := by
    rw [remainder, preimage_compl, preimage_union, hp, hm]
    rfl
  let D : Bordism D₀ D₁ :=
    { surface := M
      source := .ofHom s.map
      target := .ofHom t.map
      isIsometry_source := s.isIsometry
      isIsometry_target := t.isIsometry
      core_subset_source := fun _ _ => trivial
      core_subset_target := fun _ _ => trivial
      injOn_source := h₀.injOn fun i => (B i).injOn_source
      injOn_target := h₁.injOn fun i => (B i).injOn_target
      disjoint_source := ha.disjoint_iff.2 fun i => by
        rw [hp, hm']
        exact (B i).disjoint_source
      disjoint_target := ha.disjoint_iff.2 fun i => by
        rw [hp', hm']
        exact (B i).disjoint_target
      isProperMap_core := by
        let q (i) (x : (B i).core) : remainder (.ofHom s.map) (.ofHom t.map) :=
          ⟨(a i).map x.1, (hcore i).ge x.2⟩
        refine isProperMap_of_cover (q := q) (fun i => ((a i).map.toContinuousMap.continuous.comp
          continuous_subtype_val).subtype_mk _)
          (M.proj.toContinuousMap.continuous.comp continuous_subtype_val) (fun i => ?_) fun x => ?_
        · exact (congrArg IsProperMap (funext fun x : (B i).core => (a i).proj_apply x.1)).mpr
            (B i).isProperMap_core
        · obtain ⟨⟨i, y⟩, hy⟩ := ha.bijective.2 x
          exact ⟨i, ⟨y, (hcore i).le ((congrArg (· ∈ remainder _ _) hy).mpr x.2)⟩, Subtype.ext hy⟩
      isThickening := fun V₀ V₁ hV₀ hV₁ => ha.subset_iff.2 fun i => by
        obtain ⟨W₀, hW₀⟩ := h₀.exists_opens hV₀
        obtain ⟨W₁, hW₁⟩ := h₁.exists_opens hV₁
        rw [(ha.isOpenEmbedding i).isOpenMap.preimage_interior_eq_interior_preimage
          (ha.isOpenEmbedding i).continuous, preimage_union, preimage_union, hcore, (hW₀ i).2.1,
          (hW₁ i).2.2]
        exact (B i).isThickening _ _ (hW₀ i).1 (hW₁ i).1 }
  let φ (i) : Bordism.Map (.id S) (B i).toBordism D :=
    { onSurface := Quot.mk _ ⟨.ofHom (a i).map, fun _ _ => trivial,
        (LocalHom.image_ofHom _ _).subset.trans (image_subset_iff.2 (hcore i).ge)⟩
      isIsometric := ⟨_, rfl, (a i).isIsometry⟩
      onSource := h₀.toMap i
      onTarget := h₁.toMap i
      incoming_comp := Quot.sound
        (LocalHom.agreeNear_comp_toSub (h₀.comp i) (B i).core_subset_source)
      outgoing_comp := Quot.sound
        (LocalHom.agreeNear_comp_toSub (h₁.comp i) (B i).core_subset_target) }
  obtain ⟨u, hu⟩ := ha.exists_smoothMap fun i => (B i).toTarget
  obtain ⟨u₀, hu₀⟩ := h₀.exists_isOver fun i => (A₀ i).2
  obtain ⟨u₁, hu₁⟩ := h₁.exists_isOver fun i => (A₁ i).2
  have hφ (i) : (φ i).onSurface.IsOver (B i).toTarget u := Germ.isOver_ofHom (hu i) _
  exact ⟨⟨D₀, u₀⟩, ⟨D₁, u₁⟩,
    ⟨D, u, h₀.isOver hu₀ fun i => (φ i).incoming_comp ▸ (hφ i).comp (B i).isOver_incoming,
      h₁.isOver hu₁ fun i => (φ i).outgoing_comp ▸ (hφ i).comp (B i).isOver_outgoing⟩,
    ⟨φ false, φ true, ⟨h₀.isUnion_toMap, h₁.isUnion_toMap, ha.bijective_sumElim
      (f := fun i => (φ i).onSurface.toFun) (fun _ => Subtype.val_injective)
      (fun i => Subtype.range_coe.trans (hcore i).symm) fun _ _ => rfl⟩, hφ _, hφ _⟩⟩

/-- **Bordisms over a manifold have disjoint unions.** -/
theorem exists_union {A₀ A₁ C₀ C₁ : Collar.Over I X S} (B : Over A₀ A₁) (C : Over C₀ C₁) :
    ∃ (D₀ D₁ : Collar.Over I X S) (D : Over D₀ D₁), Nonempty (Union B C D) :=
  exists_union_family (A₀ := Bool.rec A₀ C₀) (A₁ := Bool.rec A₁ C₁) (Bool.rec B C)

end Bordism.Over

end FurtherTheory

end
