import Canon.FurtherTheory.StolzTeichner.Bordism
import Canon.Lemmas.FurtherTheory.StolzTeichner.Subfamily
import Mathlib.Topology.LocalAtTarget

/-!
# Neighbourhoods of the core

A collar is isomorphic to every neighbourhood of its core, and so is a bordism.

## Main definitions

* `FurtherTheory.Collar.sub`: neighbourhoods in collars, with the inclusion `Collar.subIncl` and its
  inverse `Collar.toSub`.
* `FurtherTheory.Bordism.sub`: neighbourhoods in bordisms, with the inclusion `Bordism.subIncl` and
  its inverse `Bordism.toSub`.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace FurtherTheory

open CSManifold

/-- A subset of a set, seen in this set. -/
def preimageHomeomorph {α : Type*} [TopologicalSpace α] {s t : Set α} (h : s ⊆ t) :
    (Subtype.val ⁻¹' s : Set t) ≃ₜ s where
  toFun y := ⟨y.1.1, y.2⟩
  invFun y := ⟨⟨y.1, h y.2⟩, y.2⟩
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

namespace CSManifold

variable {M N : CSManifold.{u}}

/-- An embedding with values in an open subset is an embedding in this subset. -/
theorem Hom.IsEmbedding.lift {g : Hom N M} (hg : g.IsEmbedding) {U : Opens M.space}
    (h : ∀ x, g x ∈ U) : (g.lift h).IsEmbedding := by
  refine ⟨hg.isEmbedding.codRestrict _ h, fun V b x hx => ?_⟩
  obtain ⟨W, hW, a, hxW, ha⟩ := hg.exists_pullback_eq b x hx
  refine ⟨Opens.comap (M.incl U).toContinuousMap W, hW, (M.incl U).pullback W a, hxW, ?_⟩
  refine (Hom.pullback_congr (incl_comp_lift g h) W a).trans ?_
  exact (congrArg (N.restrict _) ha).trans (N.restrict_restrict _ _ _)

/-- The identity of an open subset, as a morphism from the whole supermanifold that is defined
there. -/
def LocalHom.toSub (U : Opens M.space) : LocalHom M (M.sub U) :=
  ⟨U, .id _⟩

theorem LocalHom.image_toSub (U : Opens M.space) (A : Set M.space) :
    (toSub U).image A = M.incl U ⁻¹' A :=
  image_id _

theorem LocalHom.image_toSub_comp (U : Opens M.space) (φ : LocalHom N M) (A : Set N.space) :
    ((toSub U).comp φ).image A = M.incl U ⁻¹' φ.image A :=
  (image_comp _ φ A).trans (image_toSub U _)

theorem LocalHom.injOn_comp {L : CSManifold.{u}} {ψ : LocalHom M N} {φ : LocalHom L M}
    {A : Set L.space} (hφ : InjOn φ.map (Subtype.val ⁻¹' A))
    (hψ : InjOn ψ.map (Subtype.val ⁻¹' φ.image A)) :
    InjOn (ψ.comp φ).map (Subtype.val ⁻¹' A) := fun x hx y hy e => by
  have hx' := mem_domain_comp.1 x.2
  have hy' := mem_domain_comp.1 y.2
  have h := hψ (x₁ := ⟨_, hx'.2⟩) ⟨⟨x.1, hx'.1⟩, hx, rfl⟩ (x₂ := ⟨_, hy'.2⟩)
    ⟨⟨y.1, hy'.1⟩, hy, rfl⟩ e
  have h' := hφ (x₁ := ⟨x.1, hx'.1⟩) hx (x₂ := ⟨y.1, hy'.1⟩) hy (congrArg (fun z => z.1) h)
  exact Subtype.ext (congrArg (fun z => z.1) h')

namespace Germ

variable {U : Opens M.space} {A : Set M.space} {A' : Set (M.sub U).space} (hA : A ⊆ U)
  (h : (LocalHom.toSub U).image A ⊆ A') (h' : (LocalHom.ofHom (M.incl U)).image A' ⊆ A)

theorem incl_comp_toSub : Germ.comp (Quot.mk _ ⟨.ofHom (M.incl U), fun _ _ => trivial, h'⟩)
    (Quot.mk _ ⟨.toSub U, hA, h⟩) = Germ.id A := by
  refine Quot.sound ⟨U, fun x hx => LocalHom.mem_domain_comp.2 ⟨hx, trivial⟩, le_top, hA, ?_⟩
  refine (LocalHom.comp_map_comp_inclusion (.ofHom (M.incl U)) (.toSub U) _ le_rfl
    fun _ => trivial).trans ?_
  have e := congrArg (M.incl U).comp (incl_comp_lift (M.inclusion le_rfl) (U := ⊤) fun _ => trivial)
  exact Eq.trans e ((incl_comp_inclusion le_rfl).trans (incl_comp_inclusion le_top).symm)

theorem incl_comp_toSub_comp {C : Set N.space} (φ : Germ C A) :
    Germ.comp (Quot.mk _ ⟨.ofHom (M.incl U), fun _ _ => trivial, h'⟩)
      (Germ.comp (Quot.mk _ ⟨.toSub U, hA, h⟩) φ) = φ :=
  (comp_assoc _ _ φ).symm.trans
    ((congrArg (Germ.comp · φ) (incl_comp_toSub hA h h')).trans (id_comp φ))

theorem toSub_comp_incl : Germ.comp (Quot.mk _ ⟨.toSub U, hA, h⟩)
    (Quot.mk _ ⟨.ofHom (M.incl U), fun _ _ => trivial, h'⟩) = Germ.id A' := by
  refine Quot.sound ⟨⊤, fun x _ => LocalHom.mem_domain_comp.2 ⟨trivial, x.2⟩, le_top,
    subset_univ _, ?_⟩
  refine (LocalHom.comp_map_comp_inclusion (.toSub U) (.ofHom (M.incl U)) _ le_rfl
    fun x => x.1.2).trans ?_
  exact incl_comp_injective (incl_comp_lift _ _)

end Germ

end CSManifold

variable {S : CSManifold.{0}}

theorem EuclideanFamily.isIsometry_toSub (Y : EuclideanFamily S) (U : Opens Y.total.space) :
    IsIsometry (.id S) Y (Y.sub U) (LocalHom.toSub U) := by
  refine ⟨⟨_, rfl, ?_⟩, rfl⟩
  rintro _ ⟨c', hc', rfl⟩ _ ⟨c, hc, rfl⟩ y hy hy'
  exact (Y.isometricAt c' hc' c hc y.1 hy hy').pullback (p := Y.proj) (f := .id S)
    (φ := Y.total.incl U) rfl

theorem CSManifold.Hom.range_lift {M N : CSManifold.{u}} (g : Hom N M) {U : Opens M.space}
    (h : ∀ x, g x ∈ U) : range (g.lift h) = Subtype.val ⁻¹' range g :=
  range_codRestrict h

namespace Collar

/-- A map of collars is defined on the core and sends it to the core. -/
theorem IsMap.mapsTo {S' : CSManifold.{0}} {f : Hom S' S} {Y' : Collar S'} {Y : Collar S}
    {φ : LocalHom Y'.total Y.total} (h : IsMap f Y' Y φ) :
    range Y'.incl ⊆ φ.domain ∧ φ.image (range Y'.incl) ⊆ range Y.incl := by
  obtain ⟨-, ⟨h, g, e⟩, -⟩ := h
  refine ⟨range_subset_iff.2 h, ?_⟩
  rintro _ ⟨⟨_, hy⟩, ⟨y, rfl⟩, rfl⟩
  exact ⟨g y, (congrArg (fun k : Hom Y'.core Y.total => k y) e).symm⟩

variable (Y : Collar S) {U : Opens Y.total.space} (h : range Y.incl ⊆ U)

/-- A neighbourhood of the core of a collar. -/
def sub : Collar S where
  toEuclideanFamily := Y.toEuclideanFamily.sub U
  core := Y.core
  incl := Y.incl.lift fun y => h ⟨y, rfl⟩
  isEmbedding_incl := Y.isEmbedding_incl.lift _
  evenDim_core := Y.evenDim_core
  oddDim_core := Y.oddDim_core
  z_eq_zbar := by
    rintro _ ⟨c, hc, rfl⟩
    exact (congrArg (fun i : Hom Y.core Y.total => (c.pullback i).coords.z =
      (c.pullback i).coords.zbar) (incl_comp_lift _ _)).mpr (Y.z_eq_zbar c hc)
  isProperMap_core := (congrArg (fun i : Hom Y.core Y.total => IsProperMap (Y.proj.comp i))
    (incl_comp_lift _ _)).mpr Y.isProperMap_core
  plus := Opens.comap (Y.total.incl U).toContinuousMap Y.plus
  minus := Opens.comap (Y.total.incl U).toContinuousMap Y.minus
  disjoint_sides := Y.disjoint_sides.preimage _
  compl_core := (congrArg compl (Y.incl.range_lift _)).trans
    (congrArg (Subtype.val ⁻¹' ·) Y.compl_core)
  core_subset_closure := by
    rintro y hy
    have e := U.isOpenEmbedding'.isOpenMap.preimage_closure_eq_closure_preimage
      continuous_subtype_val
    have h := Y.core_subset_closure ((Y.incl.range_lift _).subset hy)
    exact ⟨(e Y.plus).subset h.1, (e Y.minus).subset h.2⟩

theorem isMap_subIncl : IsMap (.id S) (Y.sub h) Y (.ofHom (Y.total.incl U)) :=
  ⟨(Y.toEuclideanFamily.subIncl U).isIsometry, ⟨fun _ => trivial, .id _,
    (congrArg (Y.total.incl U).comp (incl_comp_lift _ _)).trans (incl_comp_lift _ _)⟩,
    by rintro _ ⟨x, hx, rfl⟩; exact hx, by rintro _ ⟨x, hx, rfl⟩; exact hx⟩

theorem isMap_toSub : IsMap (.id S) Y (Y.sub h) (.toSub U) :=
  ⟨Y.toEuclideanFamily.isIsometry_toSub U, ⟨fun y => h ⟨y, rfl⟩, .id _, rfl⟩,
    (LocalHom.image_toSub U _).subset, (LocalHom.image_toSub U _).subset⟩

/-- The inclusion of a neighbourhood of the core in a collar. -/
def subIncl : Map (.id S) (Y.sub h) Y :=
  ⟨Quot.mk _ ⟨.ofHom (Y.total.incl U), (Y.isMap_subIncl h).mapsTo⟩, _, rfl, Y.isMap_subIncl h⟩

/-- The map from a collar to a neighbourhood of its core. -/
def toSub : Map (.id S) Y (Y.sub h) :=
  ⟨Quot.mk _ ⟨.toSub U, (Y.isMap_toSub h).mapsTo⟩, _, rfl, Y.isMap_toSub h⟩

theorem subIncl_comp_toSub : (Y.subIncl h).germ.comp (Y.toSub h).germ = .id _ :=
  Germ.incl_comp_toSub h (Y.isMap_toSub h).mapsTo.2 (Y.isMap_subIncl h).mapsTo.2

theorem toSub_comp_subIncl : (Y.toSub h).germ.comp (Y.subIncl h).germ = .id _ :=
  Germ.toSub_comp_incl h (Y.isMap_toSub h).mapsTo.2 (Y.isMap_subIncl h).mapsTo.2

end Collar

namespace Bordism

variable {Y₀ Y₁ : Collar S} (B : Bordism Y₀ Y₁) {X : Opens B.surface.total.space} (h : B.core ⊆ X)

theorem remainder_toSub : remainder ((LocalHom.toSub X).comp B.source)
    ((LocalHom.toSub X).comp B.target) = B.surface.total.incl X ⁻¹' B.core := by
  rw [remainder, LocalHom.image_toSub_comp, LocalHom.image_toSub_comp]
  rfl

/-- A neighbourhood of the core of a bordism. -/
def sub : Bordism Y₀ Y₁ where
  surface := B.surface.sub X
  source := (LocalHom.toSub X).comp B.source
  target := (LocalHom.toSub X).comp B.target
  isIsometry_source := (B.surface.isIsometry_toSub X).comp B.isIsometry_source
  isIsometry_target := (B.surface.isIsometry_toSub X).comp B.isIsometry_target
  core_subset_source y hy := LocalHom.mem_domain_comp.2
    ⟨B.core_subset_source hy, h (B.image_source_core_subset ⟨_, hy, rfl⟩)⟩
  core_subset_target y hy := LocalHom.mem_domain_comp.2
    ⟨B.core_subset_target hy, h (B.image_target_core_subset ⟨_, hy, rfl⟩)⟩
  injOn_source := LocalHom.injOn_comp B.injOn_source Function.injective_id.injOn
  injOn_target := LocalHom.injOn_comp B.injOn_target Function.injective_id.injOn
  disjoint_source := by
    have h := B.disjoint_source.preimage (B.surface.total.incl X)
    rwa [← LocalHom.image_toSub_comp, ← LocalHom.image_toSub_comp] at h
  disjoint_target := by
    have h := B.disjoint_target.preimage (B.surface.total.incl X)
    rwa [← LocalHom.image_toSub_comp, ← LocalHom.image_toSub_comp] at h
  isProperMap_core := (B.isProperMap_core.comp (preimageHomeomorph h).isProperMap).comp
    (Homeomorph.setCongr B.remainder_toSub).isProperMap
  isThickening V₀ V₁ h₀ h₁ := by
    have h := (preimage_mono (B.isThickening V₀ V₁ h₀ h₁)).trans
      (preimage_interior_subset_interior_preimage
        (B.surface.total.incl X).toContinuousMap.continuous)
    rw [preimage_union, preimage_union, ← LocalHom.image_toSub_comp,
      ← LocalHom.image_toSub_comp] at h
    exact (congrArg (fun s => s ⊆ interior (s ∪ _ ∪ _)) B.remainder_toSub).mpr h

theorem core_sub : (B.sub h).core = B.surface.total.incl X ⁻¹' B.core :=
  B.remainder_toSub

theorem image_toSub_core : (LocalHom.toSub X).image B.core ⊆ (B.sub h).core :=
  ((LocalHom.image_toSub X _).trans (B.core_sub h).symm).subset

theorem image_incl_core : (LocalHom.ofHom (B.surface.total.incl X)).image (B.sub h).core ⊆
    B.core := by
  rintro _ ⟨x, hx, rfl⟩
  exact (B.core_sub h).subset hx

/-- The inclusion of a neighbourhood of the core in a bordism. -/
def subIncl : Map (.id S) (B.sub h) B where
  onSurface := Quot.mk _
    ⟨.ofHom (B.surface.total.incl X), fun _ _ => trivial, B.image_incl_core h⟩
  isIsometric := ⟨_, rfl, (B.surface.subIncl X).isIsometry⟩
  onSource := .id Y₀
  onTarget := .id Y₁
  incoming_comp := (Germ.comp_id _).trans
    (Germ.incl_comp_toSub_comp h (B.image_toSub_core h) (B.image_incl_core h) B.incoming).symm
  outgoing_comp := (Germ.comp_id _).trans
    (Germ.incl_comp_toSub_comp h (B.image_toSub_core h) (B.image_incl_core h) B.outgoing).symm

/-- The map from a bordism to a neighbourhood of its core. -/
def toSub : Map (.id S) B (B.sub h) where
  onSurface := Quot.mk _ ⟨.toSub X, h, B.image_toSub_core h⟩
  isIsometric := ⟨_, rfl, B.surface.isIsometry_toSub X⟩
  onSource := .id Y₀
  onTarget := .id Y₁
  incoming_comp := Germ.comp_id _
  outgoing_comp := Germ.comp_id _

theorem subIncl_comp_toSub : (B.subIncl h).onSurface.comp (B.toSub h).onSurface = .id _ :=
  Germ.incl_comp_toSub h (B.image_toSub_core h) (B.image_incl_core h)

theorem toSub_comp_subIncl : (B.toSub h).onSurface.comp (B.subIncl h).onSurface = .id _ :=
  Germ.toSub_comp_incl h (B.image_toSub_core h) (B.image_incl_core h)

end Bordism

end FurtherTheory

end
