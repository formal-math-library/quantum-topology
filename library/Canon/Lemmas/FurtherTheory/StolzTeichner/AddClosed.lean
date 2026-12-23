import Canon.Lemmas.FurtherTheory.StolzTeichner.DisjointUnion
import Canon.Lemmas.FurtherTheory.StolzTeichner.GermPullback
import Canon.Lemmas.FurtherTheory.StolzTeichner.HarmonicSpinors

/-!
# Bordisms with closed components

## Main definitions

* `FurtherTheory.Bordism.addClosed B hX`: the disjoint union of the bordism `B` and the closed
  surfaces `X`, with the ends of `B`.

## Main results

* `FurtherTheory.EuclideanFamily.Isometry.mem_of_pullback`: open embeddings that are isometries
  detect harmonic spinors.
* `FurtherTheory.Bordism.isBoundaryValue_addClosed_iff`: the boundary values of the harmonic spinors
  are those on `B`.
-/

open TopologicalSpace Set Topology

noncomputable section

namespace FurtherTheory

open CSManifold

variable {L M N S : CSManifold.{0}}

section Pullback

variable {φ : Hom M N} {O : Opens N.space}

theorem CSManifold.Hom.IsIsoOnto.hasCoefficient (hφ : φ.IsIsoOnto O) {U V : Opens N.space}
    {a : N.functions U} {θ : N.functions V} {x : M.space} {c : ℂ}
    (h : HasCoefficient (φ.pullback U a) (φ.pullback V θ) x c) : HasCoefficient a θ (φ x) c := by
  obtain ⟨W, hU, hV, g, hxW, hg, e⟩ := h
  obtain ⟨W, hWO, rfl⟩ := hφ.exists_comap W
  obtain ⟨g, rfl⟩ := (hφ.bijective_pullback hWO).2 g
  have hs : ∀ {y}, y ∈ W → ∃ x, φ x = y := fun hy => hφ.isOpenEmbedding.2.symm.subset (hWO hy)
  have h₁ : W ≤ U := fun y hy => by
    obtain ⟨x, rfl⟩ := hs hy
    exact hU hy
  have h₂ : W ≤ V := fun y hy => by
    obtain ⟨x, rfl⟩ := hs hy
    exact hV hy
  refine ⟨W, h₁, h₂, g, hxW, (hasValue_pullback_iff φ hxW).1 hg, (hφ.bijective_pullback hWO).1 ?_⟩
  rw [map_mul, φ.pullback_restrict, φ.pullback_restrict]
  exact e

theorem PlaneChart.IsHarmonicAt.of_pullback (hφ : φ.IsIsoOnto O) {c : PlaneChart N}
    {U : Opens N.space} {a : N.functions U} {x : M.space}
    (h : (c.pullback φ).IsHarmonicAt (φ.pullback U a) x) : c.IsHarmonicAt a (φ x) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f, ?_⟩
  rw [← hφ.isOpenEmbedding.1.map_nhds_eq, Filter.eventually_map]
  filter_upwards [hf] with y ⟨w, L, hw, hc, hL⟩
  have hy : φ y ∈ c.domain := hc.elim fun _ ⟨_, h, _, hy, _⟩ => h hy
  exact ⟨w, L, (hasValue_pullback_iff φ hy).1 hw, hφ.hasCoefficient hc, hL⟩

/-- A function is a harmonic spinor if its pullback along an isometry whose image contains its
domain is one. -/
theorem EuclideanFamily.Isometry.mem_of_pullback (h₀ : S.evenDim = 0) (h₁ : S.oddDim = 0)
    {Y' Y : EuclideanFamily S} (φ : Isometry (.id S) Y' Y) {O : Opens Y.total.space}
    (hφ : φ.map.IsIsoOnto O) {U : Opens Y.total.space} (hU : U ≤ O) {a : Y.total.functions U}
    (ha : φ.map.pullback U a ∈ harmonicSpinors Y' _) : a ∈ harmonicSpinors Y U := by
  refine ⟨(hφ.bijective_pullback hU).1 ?_, fun c hc x hx hxU => ?_⟩
  · exact ((φ.map.pullback U).map_parity a).trans (ha.1.trans (map_neg _ _).symm)
  · obtain ⟨y, rfl⟩ := hφ.isOpenEmbedding.2.ge (hU hxU)
    obtain ⟨c', hc', hy⟩ := Y'.exists_chart y
    exact PlaneChart.IsHarmonicAt.of_pullback hφ (PlaneChart.IsHarmonicAt.pullback (φ := .id _)
      (c := c') h₀ h₁ (φ.isometricAt c' hc' c hc y hy hx).symm (ha.2 c' hc' y hy hxU))

end Pullback

/-- The pullback of a function along the composite of a germ and a morphism. -/
theorem CSManifold.Germ.isPullback_ofHom_comp_iff {f : Hom M N} {A : Set L.space} {B : Set M.space}
    {C : Set N.space} {h : B ⊆ (LocalHom.ofHom f).domain ∧ (LocalHom.ofHom f).image B ⊆ C}
    {φ : Germ A B} {U : Opens N.space} {b : N.functions U} {V : Opens L.space}
    {c : L.functions V} : (Germ.comp (Quot.mk _ ⟨.ofHom f, h⟩ : Germ B C) φ).IsPullback b c ↔
      φ.IsPullback (f.pullback U b) c := by
  obtain ⟨κ, rfl⟩ := Quot.exists_rep φ
  have hκ : A ⊆ κ.1.domain ∧ LocalHom.image ⟨κ.1.domain, f.comp κ.1.map⟩ A ⊆ C := by
    refine ⟨κ.2.1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact h.2 ⟨⟨κ.1.map x, trivial⟩, κ.2.2 ⟨x, hx, rfl⟩, rfl⟩
  have e : Germ.comp (Quot.mk _ ⟨.ofHom f, h⟩ : Germ B C) (Quot.mk _ κ : Germ A B) =
      Quot.mk _ ⟨_, hκ⟩ := Quot.sound (LocalHom.ofHom_comp_agreeNear f κ.1 κ.2.1)
  rw [e, isPullback_mk, isPullback_mk]
  rfl

/-- A function on an open set of the first part of a disjoint union extends by zero to the second
part. -/
theorem CSManifold.IsUnion.exists_extension {K : CSManifold.{0}} [IsEmpty K.space] {a : Hom L N}
    {b : Hom M N} {i : Hom K L} {j : Hom K M} (h : IsUnion a b i j) {U : Opens L.space}
    (s : L.functions U) : ∃ (V : Opens N.space) (e : Opens.comap a.toContinuousMap V = U)
      (t : N.functions V), range b ⊆ V ∧ a.pullback V t = L.restrict e.le s ∧
        b.pullback V t = 0 := by
  obtain ⟨O, ha⟩ := h.exists_left
  obtain ⟨P, hb⟩ := h.exists_right
  obtain ⟨U, hU, rfl⟩ := ha.exists_comap U
  obtain ⟨s, rfl⟩ := (ha.bijective_pullback hU).2 s
  have hd : ∀ x ∈ U, x ∉ P := fun x hx hx' => by
    obtain ⟨y, rfl⟩ := ha.isOpenEmbedding.2.ge (hU hx)
    obtain ⟨z, hz⟩ := hb.isOpenEmbedding.2.ge hx'
    exact isEmptyElim (h.apply_eq_iff.1 hz.symm).choose
  have e : Opens.comap a.toContinuousMap (U ⊔ P) = Opens.comap a.toContinuousMap U :=
    le_antisymm (fun x hx => hx.resolve_right fun hx' => by
      obtain ⟨z, hz⟩ := hb.isOpenEmbedding.2.ge hx'
      exact isEmptyElim (h.apply_eq_iff.1 hz.symm).choose) fun x hx => .inl hx
  obtain ⟨t, ht, -⟩ := existsUnique_glue (M := N) (U := U ⊔ P) (W := fun k => cond k U P)
    (Bool.forall_bool.2 ⟨le_sup_right, le_sup_left⟩)
    (fun x hx => hx.elim (fun hx => ⟨true, hx⟩) fun hx => ⟨false, hx⟩)
    (fun k => match k with | true => s | false => 0) fun k l => by
      rcases eq_or_ne k l with rfl | hkl
      · rfl
      · refine eq_of_locally_eq fun x hx => ?_
        cases k <;> cases l
        exacts [(hkl rfl).elim, (hd x hx.2 hx.1).elim, (hd x hx.1 hx.2).elim, (hkl rfl).elim]
  refine ⟨_, e, t, fun x hx => .inr (hb.isOpenEmbedding.2.le hx), ?_, ?_⟩
  · have h₁ := (a.pullback_restrict (le_sup_left : U ≤ U ⊔ P) t).symm.trans
      (congrArg (a.pullback U) (ht true))
    rw [← h₁, L.restrict_restrict, L.restrict_refl]
  · have h₁ := (b.pullback_restrict (le_sup_right : P ≤ U ⊔ P) t).symm.trans
      ((congrArg (b.pullback P) (ht false)).trans (map_zero _))
    have h₂ : Opens.comap b.toContinuousMap (U ⊔ P) ≤ Opens.comap b.toContinuousMap P :=
      fun x _ => hb.1 x
    have h₃ := congrArg (M.restrict h₂) h₁
    rwa [M.restrict_restrict, M.restrict_refl, map_zero] at h₃

namespace EuclideanFamily

variable (Y X : EuclideanFamily S)

theorem exists_isUnion_ofEmpty : ∃ (M : EuclideanFamily S) (a : Isometry (.id S) Y M)
    (b : Isometry (.id S) X M), IsUnion a.map b.map Y.ofEmpty.map X.ofEmpty.map := by
  obtain ⟨M, a, b, h, -⟩ := exists_isUnion Y.ofEmpty X.ofEmpty
    (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)
    (by rw [range_eq_empty]; exact isClosed_empty)
  exact ⟨M, a, b, h⟩

/-- The disjoint union of two families. -/
def disjointUnion : EuclideanFamily S :=
  (Y.exists_isUnion_ofEmpty X).choose

/-- The first family as a part of the disjoint union. -/
def inl : Isometry (.id S) Y (Y.disjointUnion X) :=
  (Y.exists_isUnion_ofEmpty X).choose_spec.choose

/-- The second family as a part of the disjoint union. -/
def inr : Isometry (.id S) X (Y.disjointUnion X) :=
  (Y.exists_isUnion_ofEmpty X).choose_spec.choose_spec.choose

theorem isUnion_disjointUnion :
    IsUnion (Y.inl X).map (Y.inr X).map Y.ofEmpty.map X.ofEmpty.map :=
  (Y.exists_isUnion_ofEmpty X).choose_spec.choose_spec.choose_spec

theorem isOpenEmbedding_inl : IsOpenEmbedding (Y.inl X).map :=
  (Y.isUnion_disjointUnion X).exists_left.choose_spec.isOpenEmbedding.1

theorem isOpenEmbedding_inr : IsOpenEmbedding (Y.inr X).map :=
  (Y.isUnion_disjointUnion X).exists_right.choose_spec.isOpenEmbedding.1

theorem disjoint_range : Disjoint (range (Y.inl X).map) (range (Y.inr X).map) :=
  disjoint_left.2 fun x hx hx' => by
    obtain ⟨w, -⟩ := (Y.isUnion_disjointUnion X).inter ⟨hx, hx'⟩
    exact isEmptyElim w

variable {Y X} in
/-- The harmonic spinors on an open subset of a disjoint union are the functions whose pullbacks to
the two parts are harmonic spinors. -/
theorem mem_harmonicSpinors_disjointUnion_iff (h₀ : S.evenDim = 0) (h₁ : S.oddDim = 0)
    {U : Opens (Y.disjointUnion X).total.space} {a : (Y.disjointUnion X).total.functions U} :
    a ∈ harmonicSpinors (Y.disjointUnion X) U ↔
      (Y.inl X).map.pullback U a ∈ harmonicSpinors Y _ ∧
        (Y.inr X).map.pullback U a ∈ harmonicSpinors X _ := by
  refine ⟨fun ha => ⟨(Y.inl X).pullback_mem h₀ h₁ ha, (Y.inr X).pullback_mem h₀ h₁ ha⟩,
    fun ha => mem_harmonicSpinors_iff_local.2 fun x hx => ?_⟩
  have h := Y.isUnion_disjointUnion X
  have key {Z : EuclideanFamily S} (i : Isometry (.id S) Z (Y.disjointUnion X))
      (hi : ∃ O, i.map.IsIsoOnto O) (ha : i.map.pullback U a ∈ harmonicSpinors Z _)
      (hx' : x ∈ range i.map) : ∃ (V : Opens (Y.disjointUnion X).total.space) (h : V ≤ U), x ∈ V ∧
        (Y.disjointUnion X).total.restrict h a ∈ harmonicSpinors (Y.disjointUnion X) V := by
    obtain ⟨O, hO⟩ := hi
    refine ⟨U ⊓ O, inf_le_left, ⟨hx, hO.isOpenEmbedding.2.le hx'⟩,
      i.mem_of_pullback h₀ h₁ hO inf_le_right ?_⟩
    rw [i.map.pullback_restrict]
    exact restrict_mem_harmonicSpinors _ ha
  exact (h.cover.ge (mem_univ x)).elim (key _ h.exists_left ha.1) (key _ h.exists_right ha.2)

end EuclideanFamily

namespace Bordism

variable {Y₀ Y₁ : Collar S} (B : Bordism Y₀ Y₁) {X : EuclideanFamily S} (hX : IsProperMap X.proj)

theorem remainder_addClosed : remainder
    ((LocalHom.ofHom (B.surface.inl X).map).comp B.source)
    ((LocalHom.ofHom (B.surface.inl X).map).comp B.target) =
      (B.surface.inl X).map '' B.core ∪ range (B.surface.inr X).map := by
  rw [remainder, LocalHom.image_comp, LocalHom.image_comp, LocalHom.image_ofHom,
    LocalHom.image_ofHom, ← image_union]
  refine subset_antisymm (fun x hx => ?_) ?_
  · rcases (B.surface.isUnion_disjointUnion X).cover.ge (mem_univ x) with ⟨y, rfl⟩ | hx'
    · exact .inl ⟨y, fun hy => hx ⟨y, hy, rfl⟩, rfl⟩
    · exact .inr hx'
  · rintro _ (⟨x, hx, rfl⟩ | ⟨y, rfl⟩) ⟨z, hz, e⟩
    · exact hx ((B.surface.isOpenEmbedding_inl X).injective e ▸ hz)
    · exact disjoint_left.1 (B.surface.disjoint_range X) ⟨z, rfl⟩ ⟨y, e.symm⟩

/-- The disjoint union of a bordism and closed surfaces. -/
def addClosed : Bordism Y₀ Y₁ where
  surface := B.surface.disjointUnion X
  source := (LocalHom.ofHom (B.surface.inl X).map).comp B.source
  target := (LocalHom.ofHom (B.surface.inl X).map).comp B.target
  isIsometry_source := (B.surface.inl X).isIsometry.comp B.isIsometry_source
  isIsometry_target := (B.surface.inl X).isIsometry.comp B.isIsometry_target
  core_subset_source y hy := LocalHom.mem_domain_comp.2 ⟨B.core_subset_source hy, trivial⟩
  core_subset_target y hy := LocalHom.mem_domain_comp.2 ⟨B.core_subset_target hy, trivial⟩
  injOn_source := LocalHom.injOn_comp B.injOn_source
    ((B.surface.isOpenEmbedding_inl X).injective.comp Subtype.val_injective).injOn
  injOn_target := LocalHom.injOn_comp B.injOn_target
    ((B.surface.isOpenEmbedding_inl X).injective.comp Subtype.val_injective).injOn
  disjoint_source := by
    rw [LocalHom.image_comp, LocalHom.image_comp, LocalHom.image_ofHom, LocalHom.image_ofHom,
      disjoint_image_iff (B.surface.isOpenEmbedding_inl X).injective]
    exact B.disjoint_source
  disjoint_target := by
    rw [LocalHom.image_comp, LocalHom.image_comp, LocalHom.image_ofHom, LocalHom.image_ofHom,
      disjoint_image_iff (B.surface.isOpenEmbedding_inl X).injective]
    exact B.disjoint_target
  isProperMap_core := by
    let a := B.surface.inl X
    let b := B.surface.inr X
    rw [remainder_addClosed B]
    refine isProperMap_of_comp_of_surj (f := Sum.elim
      (fun x : B.core => (⟨a.map x.1, .inl ⟨x.1, x.2, rfl⟩⟩ : (a.map '' B.core ∪ range b.map :)))
      fun y => ⟨b.map y, .inr ⟨y, rfl⟩⟩) ?_ ?_ ?_ ?_
    · exact ((a.map.toContinuousMap.continuous.comp continuous_subtype_val).subtype_mk _).sumElim
        (b.map.toContinuousMap.continuous.subtype_mk _)
    · exact (B.surface.disjointUnion X).proj.toContinuousMap.continuous.comp continuous_subtype_val
    · refine (congrArg IsProperMap (funext ?_)).mpr (isProperMap_sumElim B.isProperMap_core hX)
      rintro (x | y)
      exacts [congrArg (fun k : Hom B.surface.total S => k x.1) a.proj_comp,
        congrArg (fun k : Hom X.total S => k y) b.proj_comp]
    · rintro ⟨_, ⟨x, hx, rfl⟩ | ⟨y, rfl⟩⟩
      exacts [⟨.inl ⟨x, hx⟩, rfl⟩, ⟨.inr y, rfl⟩]
  isThickening V₀ V₁ h₀ h₁ := by
    rw [remainder_addClosed B, LocalHom.image_comp, LocalHom.image_comp, LocalHom.image_ofHom,
      LocalHom.image_ofHom]
    refine union_subset ((image_mono (B.isThickening V₀ V₁ h₀ h₁)).trans (interior_maximal ?_
      ((B.surface.isOpenEmbedding_inl X).isOpenMap _ isOpen_interior))) (interior_maximal ?_
        (B.surface.isOpenEmbedding_inr X).isOpen_range)
    · refine (image_mono interior_subset).trans ?_
      rw [image_union, image_union]
      exact union_subset_union_left _ (union_subset_union_left _ subset_union_left)
    · exact subset_union_right.trans (subset_union_left.trans subset_union_left)

theorem core_addClosed :
    (B.addClosed hX).core = (B.surface.inl X).map '' B.core ∪ range (B.surface.inr X).map :=
  remainder_addClosed B

/-- The boundary values of the harmonic spinors on the disjoint union of a bordism and closed
surfaces are those on the bordism. -/
theorem isBoundaryValue_addClosed_iff (h₀ : S.evenDim = 0) (h₁ : S.oddDim = 0)
    {a₁ : Y₁.core.functions ⊤} {a₀ : Y₀.core.functions ⊤} :
    (∃ U : Opens _, (B.addClosed hX).core ⊆ U ∧ ∃ a ∈ harmonicSpinors (B.addClosed hX).surface U,
      ((B.addClosed hX).outgoing.comp Y₁.inclGerm).IsPullback a a₁ ∧
        ((B.addClosed hX).incoming.comp Y₀.inclGerm).IsPullback a a₀) ↔
    ∃ U : Opens _, B.core ⊆ U ∧ ∃ a ∈ harmonicSpinors B.surface U,
      (B.outgoing.comp Y₁.inclGerm).IsPullback a a₁ ∧
        (B.incoming.comp Y₀.inclGerm).IsPullback a a₀ := by
  let i := B.surface.inl X
  have hi : B.core ⊆ (LocalHom.ofHom i.map).domain ∧
      (LocalHom.ofHom i.map).image B.core ⊆ (B.addClosed hX).core := ⟨fun _ _ => trivial,
    (LocalHom.image_ofHom _ _).subset.trans
      (subset_union_left.trans (B.core_addClosed hX).superset)⟩
  let φ : Germ B.core (B.addClosed hX).core := Quot.mk _ ⟨.ofHom i.map, hi⟩
  have e₁ : (B.addClosed hX).outgoing.comp Y₁.inclGerm = φ.comp (B.outgoing.comp Y₁.inclGerm) :=
    Germ.comp_assoc φ B.outgoing Y₁.inclGerm
  have e₀ : (B.addClosed hX).incoming.comp Y₀.inclGerm = φ.comp (B.incoming.comp Y₀.inclGerm) :=
    Germ.comp_assoc φ B.incoming Y₀.inclGerm
  rw [e₁, e₀]
  constructor
  · rintro ⟨U, hU, s, hs, h₁', h₀'⟩
    exact ⟨Opens.comap i.map.toContinuousMap U, fun x hx => hU
      ((B.core_addClosed hX).superset (.inl ⟨x, hx, rfl⟩)), i.map.pullback U s,
        i.pullback_mem h₀ h₁ hs, Germ.isPullback_ofHom_comp_iff.1 h₁',
          Germ.isPullback_ofHom_comp_iff.1 h₀'⟩
  · rintro ⟨U, hU, s, hs, h₁', h₀'⟩
    obtain ⟨V, e, t, hV, ht, ht'⟩ := (B.surface.isUnion_disjointUnion X).exists_extension s
    subst e
    rw [B.surface.total.restrict_refl] at ht
    subst ht
    refine ⟨V, (B.core_addClosed hX).subset.trans (union_subset (image_subset_iff.2 hU) hV), t,
      (EuclideanFamily.mem_harmonicSpinors_disjointUnion_iff h₀ h₁).2 ⟨hs, ht'.symm ▸ zero_mem _⟩,
        Germ.isPullback_ofHom_comp_iff.2 h₁', Germ.isPullback_ofHom_comp_iff.2 h₀'⟩

end Bordism

end FurtherTheory

end
