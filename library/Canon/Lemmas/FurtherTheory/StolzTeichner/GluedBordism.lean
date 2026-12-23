import Canon.Lemmas.FurtherTheory.StolzTeichner.ClosedSurface
import Canon.Lemmas.FurtherTheory.StolzTeichner.FamilyUnion
import Canon.Lemmas.FurtherTheory.StolzTeichner.LocalIsometry
import Canon.Lemmas.FurtherTheory.StolzTeichner.SubBordism
import Canon.Lemmas.Topology.ProperNeighbourhood

/-!
# The composition of bordisms

The surfaces of two bordisms are glued along the outer side of the collar in the middle.

## Main results

* `FurtherTheory.Bordism.exists_gluing`: bordisms can be glued.
-/

open TopologicalSpace Set Topology

noncomputable section

namespace FurtherTheory

open CSManifold

variable {S' S : CSManifold.{0}}

namespace EuclideanFamily

variable {f : Hom S' S} {Y' : EuclideanFamily S'} {Y : EuclideanFamily S}

/-- A local isometry, as an isometry on an open subset of its domain. -/
def IsIsometry.restrict {φ : LocalHom Y'.total Y.total} (h : IsIsometry f Y' Y φ)
    {U : Opens Y'.total.space} (hU : U ≤ φ.domain) : Isometry f (Y'.sub U) Y :=
  h.toIsometry.comp ((Y'.subIncl U).lift fun x => hU x.2)

/-- An isometry on an open subset is a local isometry. -/
theorem Isometry.isIsometry_sub {U : Opens Y'.total.space} (φ : Isometry f (Y'.sub U) Y) :
    IsIsometry f Y' Y ⟨U, φ.map⟩ :=
  ⟨φ, rfl⟩

end EuclideanFamily

namespace Bordism

variable {Y₀ Y₁ Y₂ : Collar S}

/-- In every neighbourhood `O` of its core, the collar in the middle of two bordisms has a
neighbourhood `N` of the core, contained in a set that is proper over the parameters, on which the
maps to both surfaces are defined and the first one is injective. -/
theorem exists_middle (B₁ : Bordism Y₀ Y₁) (B₂ : Bordism Y₁ Y₂) {O : Opens Y₁.total.space}
    (hO : range Y₁.incl ⊆ O) :
    ∃ (N : Opens Y₁.total.space) (C : Set Y₁.total.space), N ≤ O ∧ range Y₁.incl ⊆ N ∧ ↑N ⊆ C ∧
      C ⊆ B₁.target.domain ∧ C ⊆ B₂.source.domain ∧ IsProperMap (fun y : C => Y₁.proj y) ∧
        InjOn B₁.target.map (Subtype.val ⁻¹' (N : Set Y₁.total.space)) := by
  let D : Opens Y₁.total.space := B₁.target.domain ⊓ B₂.source.domain ⊓ O
  have hD : range Y₁.incl ⊆ D :=
    subset_inter (subset_inter B₁.core_subset_target B₂.core_subset_source) hO
  let t := B₁.isIsometry_target.restrict (inf_le_left.trans inf_le_left : D ≤ _)
  have : LocallyCompactSpace D := D.2.locallyCompactSpace
  have hr : IsProperMap fun y : range Y₁.incl => Y₁.proj y := by
    let e := Y₁.isEmbedding_incl.1.toHomeomorph
    refine (congrArg IsProperMap (funext fun x => ?_)).mp
      (Y₁.isProperMap_core.comp e.symm.isProperMap)
    exact congrArg (fun x : range Y₁.incl => Y₁.proj x.1) (e.apply_symm_apply x)
  obtain ⟨N, hN, hKN, hNc, hi⟩ := exists_isOpen_isProperMap_closure (p := fun y : D => Y₁.proj y)
    (Y₁.proj.toContinuousMap.continuous.comp continuous_subtype_val)
    (hr.comp (preimageHomeomorph hD).isProperMap) t.map.toContinuousMap.continuous
    (q := B₁.surface.proj) t.proj_apply
    (isLocallyInjective_iff_nhds.1 t.isLocalHomeomorph.isLocallyInjective) fun y hy y' hy' e =>
      Subtype.ext (congrArg (fun z => z.1) (B₁.injective_outgoing (a₁ := ⟨y.1, hy⟩)
        (a₂ := ⟨y'.1, hy'⟩) (Subtype.ext e)))
  refine ⟨⟨Subtype.val '' N, D.2.isOpenMap_subtype_val _ hN⟩, Subtype.val '' closure N, ?_,
    fun y hy => ⟨⟨y, hD hy⟩, hKN hy, rfl⟩, image_mono subset_closure, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    exact y.2.2
  · rintro _ ⟨y, -, rfl⟩
    exact y.2.1.1
  · rintro _ ⟨y, -, rfl⟩
    exact y.2.1.2
  · let e := (IsEmbedding.subtypeVal (p := fun y => y ∈ D)).homeomorphImage (closure N)
    refine (congrArg IsProperMap (funext fun x => ?_)).mp (hNc.comp e.symm.isProperMap)
    exact congrArg (fun x : Subtype.val '' closure N => Y₁.proj x.1) (e.apply_symm_apply x)
  · rintro ⟨_, h⟩ ⟨y, hy, rfl⟩ ⟨_, h'⟩ ⟨y', hy', rfl⟩ e
    exact Subtype.ext (congrArg (fun y : D => y.1) (hi hy hy' e) : y.1 = y'.1)

section Inner

variable (B : Bordism Y₀ Y₁)

/-- The part of a bordism that does not touch the outer side of the outgoing collar. -/
def inner : Opens B.surface.total.space :=
  ⟨(closure (B.target.image (Y₁.minus ∪ range Y₁.incl)))ᶜ, isClosed_closure.isOpen_compl⟩

theorem image_source_subset_inner : B.source.image Y₀.plus ⊆ B.inner :=
  subset_compl_iff_disjoint_right.2 (B.disjoint_source.closure_right
    (B.isIsometry_source.isOpenMap _ (Y₀.plus.2.preimage continuous_subtype_val)))

theorem image_target_subset_inner : B.target.image Y₁.plus ⊆ B.inner :=
  subset_compl_iff_disjoint_right.2 (B.disjoint_target.closure_right
    (B.isIsometry_target.isOpenMap _ (Y₁.plus.2.preimage continuous_subtype_val)))

theorem mem_plus_of_mem_inner {y : B.target.domain} (hy : B.target.map y ∈ B.inner) :
    y.1 ∈ Y₁.plus := by
  by_contra hn
  refine hy (subset_closure ⟨y, ?_, rfl⟩)
  rw [Y₁.minus_union_core]
  exact hn

variable {x : B.surface.total.space}

theorem mem_inner_of_mem_core (hx : x ∈ B.core) (h : x ∉ B.target.image (range Y₁.incl)) :
    x ∈ B.inner := by
  obtain ⟨V, hV, h⟩ := Y₁.exists_compl_image_mem_nhds B.isIsometry_target B.core_subset_target h
  refine interior_compl.subset (mem_interior_iff_mem_nhds.2 ?_)
  filter_upwards [h, mem_interior_iff_mem_nhds.1 (B.isThickening ⊤ V (subset_univ _) hV hx)]
    with z hz hz' hzn
  rcases hz' with (hz' | hz') | hz'
  · obtain ⟨y, hy | hy, rfl⟩ := hzn
    · exact hz' (.inr ⟨y, hy, rfl⟩)
    · exact hz ⟨y, hV hy, rfl⟩
  · exact disjoint_left.1 B.disjoint_source (B.source.image_mono inter_subset_right hz') hzn
  · exact hz (B.target.image_mono inter_subset_left hz')

theorem mem_source_or_of_mem_inner (hx : x ∈ B.inner) : x ∈ B.source.image Y₀.plus ∨
    x ∈ B.core ∧ x ∉ B.target.image (range Y₁.incl) :=
  or_iff_not_imp_left.2 fun h => ⟨fun h' => h'.elim h fun h =>
    hx (subset_closure (B.target.image_mono subset_union_left h)), fun h =>
      hx (subset_closure (B.target.image_mono subset_union_right h))⟩

end Inner

/-- The isometries `φ` and `ψ` glue the surfaces of two bordisms to the surface `M` along the outer
side of the collar in the middle; they agree on the neighbourhood `N` of its core, and functions on
the two surfaces that agree there are glued as well. -/
structure IsPasted (B₁ : Bordism Y₀ Y₁) (B₂ : Bordism Y₁ Y₂) {M : EuclideanFamily S}
    (φ : LocalHom B₁.surface.total M.total) (ψ : LocalHom B₂.surface.total M.total)
    (N : Opens Y₁.total.space) : Prop where
  isIsometry_left : EuclideanFamily.IsIsometry (.id S) B₁.surface M φ
  isIsometry_right : EuclideanFamily.IsIsometry (.id S) B₂.surface M ψ
  inner_le : B₁.inner ≤ φ.domain
  core_subset : B₂.core ⊆ ψ.domain
  domain_subset :
    (ψ.domain : Set _) ⊆ B₂.core ∪ B₂.source.image (N ∩ Y₁.plus) ∪ B₂.target.image Y₂.minus
  injOn : InjOn φ.map (Subtype.val ⁻¹' (B₁.inner : Set B₁.surface.total.space))
  injective : Function.Injective ψ.map
  cover : ∀ m, m ∈ φ.image B₁.inner ∨ m ∈ range ψ.map
  mem_source : ∀ x y, x.1 ∈ B₁.inner → φ.map x = ψ.map y → y.1 ∈ B₂.source.image Y₁.plus
  core_subset_middle : range Y₁.incl ⊆ N
  agree : ∃ (h : N ≤ (φ.comp B₁.target).domain) (h' : N ≤ (ψ.comp B₂.source).domain),
    (φ.comp B₁.target).map.comp (Y₁.total.inclusion h) =
      (ψ.comp B₂.source).map.comp (Y₁.total.inclusion h')
  existsUnique_function : ∀ (f : B₁.surface.total.functions ⊤) (g : B₂.surface.total.functions ⊤),
    (∀ (h : N ≤ B₁.target.domain) (h' : N ≤ B₂.source.domain),
      (B₁.target.map.comp (Y₁.total.inclusion h)).onGlobal f =
        (B₂.source.map.comp (Y₁.total.inclusion h')).onGlobal g) →
    ∃! k : M.total.functions ⊤, φ.map.onGlobal k = (B₁.surface.total.incl φ.domain).onGlobal f ∧
      ψ.map.onGlobal k = (B₂.surface.total.incl ψ.domain).onGlobal g

theorem exists_isPasted (B₁ : Bordism Y₀ Y₁) (B₂ : Bordism Y₁ Y₂) {V : Opens Y₁.total.space}
    (hV : range Y₁.incl ⊆ V) :
    ∃ (M : EuclideanFamily S) (φ : LocalHom B₁.surface.total M.total)
      (ψ : LocalHom B₂.surface.total M.total) (N : Opens Y₁.total.space),
        N ≤ V ∧ IsPasted B₁ B₂ φ ψ N := by
  obtain ⟨N, C, hNV, hKN, hNC, hC₁, hC₂, hC, hN⟩ := exists_middle B₁ B₂ hV
  let O : Opens Y₁.total.space := N ⊓ Y₁.plus
  let X : Opens B₂.surface.total.space :=
    ⟨interior (B₂.core ∪ B₂.source.image (N ∩ Y₁.plus) ∪ B₂.target.image Y₂.minus), isOpen_interior⟩
  have hX : B₂.source.image (N ∩ Y₁.plus) ⊆ X := interior_maximal
    (subset_union_right.trans subset_union_left)
    (B₂.isIsometry_source.isOpenMap _ (O.2.preimage continuous_subtype_val))
  have hcX : B₂.core ⊆ X := (B₂.isThickening N ⊤ hKN (subset_univ _)).trans
    (interior_mono (union_subset_union_right _ (B₂.target.image_mono inter_subset_right)))
  let N' : Opens Y₁.total.space := ((LocalHom.toSub X).comp B₂.source).domain ⊓ N
  have hN₁ : N' ≤ B₁.target.domain := fun x hx => hC₁ (hNC hx.2)
  have hN₂ : N' ≤ B₂.source.domain := fun x hx => hC₂ (hNC hx.2)
  have hKN' : range Y₁.incl ⊆ N' := fun y hy => ⟨LocalHom.mem_domain_comp.2
    ⟨B₂.core_subset_source hy, hcX (B₂.image_source_core_subset ⟨_, hy, rfl⟩)⟩, hKN hy⟩
  have hO : O ≤ N' := fun x hx => ⟨LocalHom.mem_domain_comp.2
    ⟨hC₂ (hNC hx.1), hX ⟨⟨x, hC₂ (hNC hx.1)⟩, hx, rfl⟩⟩, hx.1⟩
  let k : EuclideanFamily.Isometry (.id S) (Y₁.toEuclideanFamily.sub O)
    (Y₁.toEuclideanFamily.sub N') := (Y₁.toEuclideanFamily.subIncl O).lift fun w => hO w.2
  let t := B₁.isIsometry_target.restrict hN₁
  let σ : EuclideanFamily.Isometry (.id S) (Y₁.toEuclideanFamily.sub N') (B₂.surface.sub X) :=
    (B₂.isIsometry_source.restrict hN₂).lift fun w => (LocalHom.mem_domain_comp.1 w.2.1).2
  let i : EuclideanFamily.Isometry (.id S) (Y₁.toEuclideanFamily.sub O)
    (B₁.surface.sub B₁.inner) := (t.comp k).lift fun w =>
      B₁.image_target_subset_inner ⟨⟨w.1, hN₁ (hO w.2)⟩, w.2.2, rfl⟩
  have hi : Function.Injective i.map := fun w w' h => by
    have := B₁.injOn_target (x₁ := ⟨w.1, hN₁ (hO w.2)⟩) w.2.2 (x₂ := ⟨w'.1, hN₁ (hO w'.2)⟩)
      w'.2.2 (congrArg Subtype.val h)
    exact Subtype.ext (congrArg (fun z => z.1) this)
  have hj : Function.Injective (σ.comp k).map := fun w w' h => by
    have := B₂.injOn_source (x₁ := ⟨w.1, hN₂ (hO w.2)⟩) w.2.2 (x₂ := ⟨w'.1, hN₂ (hO w'.2)⟩)
      w'.2.2 (congrArg Subtype.val h)
    exact Subtype.ext (congrArg (fun z => z.1) this)
  have hX' {y} (hy : B₂.source.map y ∈ X) (hy' : y.1 ∈ Y₁.plus) : y.1 ∈ N := by
    rcases interior_subset hy with (h | ⟨y', h, e⟩) | h
    · exact (h (.inl ⟨y, hy', rfl⟩)).elim
    · exact B₂.injOn_source h.2 hy' e ▸ h.1
    · exact (disjoint_left.1 B₂.disjoint_source ⟨y, hy', rfl⟩
        (B₂.target.image_mono subset_union_left h)).elim
  have hclosed : IsClosed (range fun w => (i.map w, (σ.comp k).map w)) := by
    let P : Set C := {y | y.1 ∉ Y₁.minus}
    have hP : IsClosed P := (Y₁.minus.2.preimage continuous_subtype_val).isClosed_compl
    let θ : P → B₁.surface.total.space × B₂.surface.total.space := fun y =>
      (B₁.target.map ⟨y.1.1, hC₁ y.1.2⟩, B₂.source.map ⟨y.1.1, hC₂ y.1.2⟩)
    have hθ : IsProperMap θ := by
      refine isProperMap_of_comp_of_t2 (g := fun x => B₁.surface.proj x.1) ?_
        (B₁.surface.proj.toContinuousMap.continuous.comp continuous_fst) ?_
      · exact (B₁.target.map.toContinuousMap.continuous.comp (by fun_prop)).prodMk
          (B₂.source.map.toContinuousMap.continuous.comp (by fun_prop))
      · exact (congrArg IsProperMap (funext fun y => (B₁.isIsometry_target.proj_apply _).symm)).mp
          (hC.comp hP.isClosedEmbedding_subtypeVal.isProperMap)
    have e : (range fun w => (i.map w, (σ.comp k).map w)) =
        (fun x : B₁.inner × X => (x.1.1, x.2.1)) ⁻¹' range θ := by
      ext ⟨x, y⟩
      constructor
      · rintro ⟨w, hw⟩
        exact ⟨⟨⟨w.1, hNC w.2.1⟩, disjoint_left.1 Y₁.disjoint_sides w.2.2⟩,
          congrArg (fun x : B₁.inner × X => (x.1.1, x.2.1)) hw⟩
      · rintro ⟨w, hw⟩
        have h₁ : B₁.target.map ⟨w.1.1, hC₁ w.1.2⟩ = x.1 := congrArg Prod.fst hw
        have h₂ : B₂.source.map ⟨w.1.1, hC₂ w.1.2⟩ = y.1 := congrArg Prod.snd hw
        have h : w.1.1 ∈ Y₁.plus := B₁.mem_plus_of_mem_inner (h₁ ▸ x.2)
        exact ⟨⟨w.1.1, hX' (h₂ ▸ y.2) h, h⟩, Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)⟩
    exact e ▸ hθ.isClosedMap.isClosed_range.preimage (by fun_prop)
  obtain ⟨M, a, b, hM, -⟩ := EuclideanFamily.exists_isUnion i (σ.comp k) hi hj hclosed
  -- the first surface is glued from its inner part and the middle
  let U : Opens B₁.surface.total.space :=
    B₁.inner ⊔ ⟨range t.map, t.isLocalHomeomorph.isOpenMap.isOpen_range⟩
  let t' : EuclideanFamily.Isometry (.id S) (Y₁.toEuclideanFamily.sub N') (B₁.surface.sub U) :=
    t.lift fun w => .inr ⟨w, rfl⟩
  let i' : EuclideanFamily.Isometry (.id S) (B₁.surface.sub B₁.inner) (B₁.surface.sub U) :=
    (B₁.surface.subIncl B₁.inner).lift fun w => .inl w.2
  have hi' : Function.Injective i'.map := fun x x' h =>
    Subtype.ext (congrArg (fun x : U => x.1) h)
  have ht' : Function.Injective t'.map := fun w w' h => by
    have := hN (x₁ := ⟨w.1, hN₁ w.2⟩) w.2.2 (x₂ := ⟨w'.1, hN₁ w'.2⟩) w'.2.2
      (congrArg Subtype.val h)
    exact Subtype.ext (congrArg (fun z => z.1) this)
  have e₁ : (B₁.surface.total.incl U).comp i'.map = B₁.surface.total.incl B₁.inner :=
    incl_comp_lift _ _
  have e₂ : (B₁.surface.total.incl B₁.inner).comp i.map = t.map.comp k.map := incl_comp_lift _ _
  have e₃ : (B₁.surface.total.incl U).comp t'.map = t.map := incl_comp_lift _ _
  have hk : IsUnion i'.map t'.map i.map k.map :=
    { comm := incl_comp_injective (U := U) (f := i'.map.comp i.map) (g := t'.map.comp k.map)
        ((congrArg (Hom.comp · i.map) e₁).trans
          (e₂.trans (congrArg (Hom.comp · k.map) e₃).symm))
      exists_left := i'.isIsoOnto hi'
      exists_right := t'.isIsoOnto ht'
      exists_inter := i.isIsoOnto hi
      cover := eq_univ_of_forall fun ⟨x, hx⟩ => hx.imp (fun h => ⟨⟨x, h⟩, rfl⟩)
        fun ⟨w, h⟩ => ⟨w, Subtype.ext h⟩
      inter := by
        rintro _ ⟨⟨x, rfl⟩, ⟨w, hw⟩⟩
        have hw' : t.map w = x.1 := congrArg Subtype.val hw
        exact ⟨⟨w.1, w.2.2, B₁.mem_plus_of_mem_inner (y := ⟨w.1, hN₁ w.2⟩) (hw' ▸ x.2)⟩, hw⟩ }
  obtain ⟨s, ⟨hsa, hsb⟩, -⟩ := EuclideanFamily.existsUnique_isometry hk a (b.comp σ) hM.comm
  have hφa (x : B₁.inner) : s.map ⟨x.1, .inl x.2⟩ = a.map x :=
    congrArg (fun f : Hom (B₁.surface.total.sub B₁.inner) M.total => f x) hsa
  have ha : Function.Injective a.map := hM.exists_left.choose_spec.isOpenEmbedding.1.injective
  refine ⟨M, ⟨U, s.map⟩, ⟨X, b.map⟩, N', inf_le_right.trans hNV,
    { isIsometry_left := s.isIsometry_sub
      isIsometry_right := b.isIsometry_sub
      inner_le := le_sup_left
      core_subset := hcX
      domain_subset := interior_subset.trans (union_subset_union_left _
        (union_subset_union_right _ (B₂.source.image_mono fun x hx => ⟨hO hx, hx.2⟩)))
      injOn := fun x hx x' hx' e => Subtype.ext (congrArg (fun x : B₁.inner => x.1)
        (ha ((hφa ⟨x.1, hx⟩).symm.trans (e.trans (hφa ⟨x'.1, hx'⟩)))))
      injective := hM.exists_right.choose_spec.isOpenEmbedding.1.injective
      cover := fun m => (hM.cover.ge (mem_univ m)).imp_left fun ⟨x, hx⟩ =>
        ⟨⟨x.1, .inl x.2⟩, x.2, (hφa x).trans hx⟩
      mem_source := fun x y hx h => ?_
      core_subset_middle := hKN'
      agree := ⟨fun x hx => LocalHom.mem_domain_comp.2 ⟨hN₁ hx, .inr ⟨⟨x, hx⟩, rfl⟩⟩,
        fun x hx => hx.1, ?_⟩
      existsUnique_function := fun f g h => ?_ }⟩
  · obtain ⟨w, -, hw⟩ := hM.apply_eq_iff.1 ((hφa ⟨x.1, hx⟩).symm.trans h)
    exact ⟨⟨w.1, hN₂ (hO w.2)⟩, w.2.2, congrArg Subtype.val hw⟩
  · refine (LocalHom.comp_map_comp_inclusion ⟨U, s.map⟩ B₁.target _ hN₁
      fun w => .inr ⟨w, rfl⟩).trans (Eq.trans ?_ (LocalHom.comp_map_comp_inclusion ⟨X, b.map⟩
        B₂.source _ hN₂ fun w => (LocalHom.mem_domain_comp.1 w.2.1).2).symm)
    exact hsb
  · have hσ : (B₂.surface.total.incl X).comp σ.map =
        B₂.source.map.comp (Y₁.total.inclusion hN₂) := incl_comp_lift _ _
    have hfg : t.map.onGlobal f = σ.map.onGlobal ((B₂.surface.total.incl X).onGlobal g) :=
      (h hN₁ hN₂).trans ((congrArg (fun k => k.onGlobal g) hσ).symm.trans (Hom.onGlobal_comp _ _ g))
    have hf {P : CSManifold.{0}} {l : Hom P (B₁.surface.total.sub U)} {m : Hom P B₁.surface.total}
        (e : (B₁.surface.total.incl U).comp l = m) :
        l.onGlobal ((B₁.surface.total.incl U).onGlobal f) = m.onGlobal f :=
      (Hom.onGlobal_comp _ _ f).symm.trans (congrArg (fun k => k.onGlobal f) e)
    have hi : i.map.onGlobal ((B₁.surface.total.incl B₁.inner).onGlobal f) =
        k.map.onGlobal (t.map.onGlobal f) := (Hom.onGlobal_comp _ _ f).symm.trans
      ((congrArg (fun k => k.onGlobal f) e₂).trans (Hom.onGlobal_comp _ _ f))
    obtain ⟨K, ⟨hKa, hKb⟩, hu⟩ := hM.existsUnique_function
      (hi.trans ((congrArg k.map.onGlobal hfg).trans (Hom.onGlobal_comp _ _ _).symm))
    have hs (K') : i'.map.onGlobal (s.map.onGlobal K') = a.map.onGlobal K' :=
      (Hom.onGlobal_comp _ _ K').symm.trans (congrArg (fun k => k.onGlobal K') hsa)
    refine ⟨K, ⟨?_, hKb⟩, fun K' hK' => hu K' ⟨?_, hK'.2⟩⟩
    · refine (hk.existsUnique_function hi).unique ⟨(hs K).trans hKa, ?_⟩ ⟨hf e₁, hf e₃⟩
      exact (Hom.onGlobal_comp _ _ K).symm.trans ((congrArg (fun k => k.onGlobal K) hsb).trans
        ((Hom.onGlobal_comp b.map σ.map K).trans ((congrArg σ.map.onGlobal hKb).trans hfg.symm)))
    · exact (hs K').symm.trans ((congrArg i'.map.onGlobal hK'.1).trans (hf e₁))

theorem remainder_comp (B₁ : Bordism Y₀ Y₁) (B₂ : Bordism Y₁ Y₂) {M : CSManifold.{0}}
    (φ : LocalHom B₁.surface.total M) (ψ : LocalHom B₂.surface.total M) :
    remainder (φ.comp B₁.source) (ψ.comp B₂.target) =
      (φ.image (B₁.source.image Y₀.plus) ∪ ψ.image (B₂.target.image Y₂.minus))ᶜ := by
  rw [remainder, LocalHom.image_comp, LocalHom.image_comp]

namespace IsPasted

variable {B₁ : Bordism Y₀ Y₁} {B₂ : Bordism Y₁ Y₂} {M : EuclideanFamily S}
  {φ : LocalHom B₁.surface.total M.total} {ψ : LocalHom B₂.surface.total M.total}
  {N : Opens Y₁.total.space} (h : IsPasted B₁ B₂ φ ψ N)

include h

/-- The two isometries agree on the collar in the middle. -/
theorem exists_map_eq {y : Y₁.total.space} (hy : y ∈ N) : ∃ (h₁ : y ∈ B₁.target.domain)
    (h₁' : B₁.target.map ⟨y, h₁⟩ ∈ φ.domain) (h₂ : y ∈ B₂.source.domain)
      (h₂' : B₂.source.map ⟨y, h₂⟩ ∈ ψ.domain), φ.map ⟨_, h₁'⟩ = ψ.map ⟨_, h₂'⟩ := by
  obtain ⟨h₁, h₂, e⟩ := h.agree
  obtain ⟨h₁, h₁'⟩ := LocalHom.mem_domain_comp.1 (h₁ hy)
  obtain ⟨h₂, h₂'⟩ := LocalHom.mem_domain_comp.1 (h₂ hy)
  exact ⟨h₁, h₁', h₂, h₂', congrArg (fun f : Hom (Y₁.total.sub N) M.total => f ⟨y, hy⟩) e⟩

/-- Morphisms on the two surfaces that agree on the collar in the middle are glued. -/
theorem existsUnique_hom {P : CSManifold.{0}} (f : Hom B₁.surface.total P)
    (g : Hom B₂.surface.total P) (h₁ : N ≤ B₁.target.domain) (h₂ : N ≤ B₂.source.domain)
    (e : f.comp (B₁.target.map.comp (Y₁.total.inclusion h₁)) =
      g.comp (B₂.source.map.comp (Y₁.total.inclusion h₂))) :
    ∃! s : Hom M.total P, s.comp φ.map = f.comp (B₁.surface.total.incl φ.domain) ∧
      s.comp ψ.map = g.comp (B₂.surface.total.incl ψ.domain) := by
  refine existsUnique_hom_of_function (eq_univ_of_forall fun m =>
    (h.cover m).imp_left fun ⟨x, _, e⟩ => ⟨x, e⟩) fun x => ?_
  rw [Hom.onGlobal_comp, Hom.onGlobal_comp]
  exact h.existsUnique_function _ _ fun _ _ => (Hom.onGlobal_comp _ _ x).symm.trans
    ((congrArg (fun k => k.onGlobal x) e).trans (Hom.onGlobal_comp _ _ x))

theorem core_subset_left : B₁.core ⊆ φ.domain := fun x hx => by
  by_cases hx' : x ∈ B₁.target.image (range Y₁.incl)
  · obtain ⟨y, hy, rfl⟩ := hx'
    exact (h.exists_map_eq (h.core_subset_middle hy)).choose_spec.choose
  · exact h.inner_le (B₁.mem_inner_of_mem_core hx hx')

theorem image_core_right : ψ.image B₂.core ⊆ remainder (φ.comp B₁.source) (ψ.comp B₂.target) := by
  rw [remainder_comp]
  rintro _ ⟨y, hy, rfl⟩ (⟨x, hx, e⟩ | ⟨y', hy', e⟩)
  · exact hy (.inl (h.mem_source x y (B₁.image_source_subset_inner hx) e))
  · obtain rfl := h.injective e
    exact hy (.inr hy')

theorem image_core_left : φ.image B₁.core ⊆ remainder (φ.comp B₁.source) (ψ.comp B₂.target) := by
  rintro _ ⟨⟨x, hxφ⟩, hx, rfl⟩
  by_cases hx' : x ∈ B₁.target.image (range Y₁.incl)
  · obtain ⟨y, hy, rfl⟩ := hx'
    obtain ⟨h₁, h₁', h₂, h₂', e⟩ := h.exists_map_eq (h.core_subset_middle hy)
    exact h.image_core_right ⟨_, B₂.image_source_core_subset ⟨_, hy, rfl⟩, e.symm⟩
  have hxi := B₁.mem_inner_of_mem_core hx hx'
  rw [remainder_comp]
  rintro (⟨x', hx', e⟩ | ⟨y', hy', e⟩)
  · obtain rfl := h.injOn (B₁.image_source_subset_inner hx') hxi e
    exact hx (.inl hx')
  · exact disjoint_left.1 B₂.disjoint_source (h.mem_source _ y' hxi e.symm)
      (B₂.target.image_mono subset_union_left hy')

/-- The core of the glued surface consists of the cores of both bordisms. -/
theorem exists_of_mem_remainder {m : M.total.space}
    (hm : m ∈ remainder (φ.comp B₁.source) (ψ.comp B₂.target)) :
    (∃ x : φ.domain, (x.1 ∈ B₁.core ∧ x.1 ∉ B₁.target.image (range Y₁.incl)) ∧ φ.map x = m) ∨
      ∃ y : ψ.domain, y.1 ∈ B₂.core ∧ ψ.map y = m := by
  rw [remainder_comp] at hm
  have key {x : φ.domain} (hx : x.1 ∈ B₁.inner) (e : φ.map x = m) :
      ∃ x : φ.domain, (x.1 ∈ B₁.core ∧ x.1 ∉ B₁.target.image (range Y₁.incl)) ∧ φ.map x = m :=
    ⟨x, (B₁.mem_source_or_of_mem_inner hx).resolve_left fun h => hm (.inl ⟨x, h, e⟩), e⟩
  rcases h.cover m with ⟨x, hx, e⟩ | ⟨y, e⟩
  · exact .inl (key hx e)
  · rcases h.domain_subset y.2 with (h' | ⟨w, hw, e'⟩) | h'
    · exact .inr ⟨y, h', e⟩
    · obtain ⟨h₁, h₁', h₂, h₂', e''⟩ := h.exists_map_eq hw.1
      exact .inl (key (B₁.image_target_subset_inner ⟨_, hw.2, rfl⟩)
        (e''.trans ((congrArg ψ.map (Subtype.ext e')).trans e)))
    · exact (hm (.inr ⟨y, h', e⟩)).elim

theorem isProperMap : IsProperMap fun x : remainder (φ.comp B₁.source) (ψ.comp B₂.target) =>
    M.proj x.1 := by
  refine isProperMap_of_comp_of_surj (f := Sum.elim
    (fun x : B₁.core => ⟨φ.map ⟨x.1, h.core_subset_left x.2⟩, h.image_core_left ⟨_, x.2, rfl⟩⟩)
    fun y : B₂.core => ⟨ψ.map ⟨y.1, h.core_subset y.2⟩, h.image_core_right ⟨_, y.2, rfl⟩⟩)
    ?_ ?_ ?_ ?_
  · exact ((φ.map.toContinuousMap.continuous.comp (by fun_prop)).subtype_mk _).sumElim
      ((ψ.map.toContinuousMap.continuous.comp (by fun_prop)).subtype_mk _)
  · exact M.proj.toContinuousMap.continuous.comp continuous_subtype_val
  · refine (congrArg IsProperMap (funext ?_)).mpr
      (isProperMap_sumElim B₁.isProperMap_core B₂.isProperMap_core)
    rintro (x | y)
    exacts [h.isIsometry_left.proj_apply _, h.isIsometry_right.proj_apply _]
  · rintro ⟨m, hm⟩
    rcases h.exists_of_mem_remainder hm with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    exacts [⟨.inl ⟨x, hx.1⟩, rfl⟩, ⟨.inr ⟨y, hy⟩, rfl⟩]

theorem isThickening {V₀ : Opens Y₀.total.space} {V₂ : Opens Y₂.total.space}
    (hV₀ : range Y₀.incl ⊆ V₀) (hV₂ : range Y₂.incl ⊆ V₂) :
    remainder (φ.comp B₁.source) (ψ.comp B₂.target) ⊆
      interior (remainder (φ.comp B₁.source) (ψ.comp B₂.target) ∪
        (φ.comp B₁.source).image (V₀ ∩ Y₀.plus) ∪ (ψ.comp B₂.target).image (V₂ ∩ Y₂.minus)) := by
  intro m hm
  rw [LocalHom.image_comp, LocalHom.image_comp]
  let Q : Opens B₁.surface.total.space := ⟨interior (B₁.core ∪ B₁.source.image (V₀ ∩ Y₀.plus) ∪
    B₁.target.image (N ∩ Y₁.minus)), isOpen_interior⟩
  have hQ : B₁.core ⊆ Q := B₁.isThickening V₀ N hV₀ h.core_subset_middle
  let V₁ : Opens Y₁.total.space := ((LocalHom.toSub Q).comp B₁.target).domain ⊓ N
  have hV₁ : range Y₁.incl ⊆ V₁ := fun y hy => ⟨LocalHom.mem_domain_comp.2
    ⟨B₁.core_subset_target hy, hQ (B₁.image_target_core_subset ⟨_, hy, rfl⟩)⟩,
      h.core_subset_middle hy⟩
  have key {x : φ.domain} (hx : x.1 ∈ B₁.inner) (hxQ : x.1 ∈ Q) : φ.map x ∈
      remainder (φ.comp B₁.source) (ψ.comp B₂.target) ∪
        φ.image (B₁.source.image (V₀ ∩ Y₀.plus)) ∪ ψ.image (B₂.target.image (V₂ ∩ Y₂.minus)) := by
    rcases interior_subset hxQ with (h' | h') | h'
    · exact .inl (.inl (h.image_core_left ⟨x, h', rfl⟩))
    · exact .inl (.inr ⟨x, h', rfl⟩)
    · exact (hx (subset_closure (B₁.target.image_mono
        (inter_subset_right.trans subset_union_left) h'))).elim
  rcases h.exists_of_mem_remainder hm with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
  · refine mem_interior.2 ⟨φ.map '' (Subtype.val ⁻¹' (B₁.inner ⊓ Q : Opens _)), ?_,
      h.isIsometry_left.isOpenMap _ ((B₁.inner ⊓ Q).2.preimage continuous_subtype_val),
      ⟨x, ⟨B₁.mem_inner_of_mem_core hx.1 hx.2, hQ hx.1⟩, rfl⟩⟩
    rintro _ ⟨x', hx', rfl⟩
    exact key hx'.1 hx'.2
  · refine mem_interior.2 ⟨_, ?_,
      h.isIsometry_right.isOpenMap _ (isOpen_interior.preimage continuous_subtype_val),
      ⟨y, B₂.isThickening V₁ V₂ hV₁ hV₂ hy, rfl⟩⟩
    rintro _ ⟨y', hy', rfl⟩
    rcases interior_subset hy' with (h' | ⟨w, hw, e⟩) | h'
    · exact .inl (.inl (h.image_core_right ⟨y', h', rfl⟩))
    · obtain ⟨h₁, h₁', h₂, h₂', e'⟩ := h.exists_map_eq hw.1.2
      have e'' : φ.map ⟨_, h₁'⟩ = ψ.map y' := e'.trans (congrArg ψ.map (Subtype.ext e))
      exact e'' ▸ key (B₁.image_target_subset_inner ⟨_, hw.2, rfl⟩)
        (LocalHom.mem_domain_comp.1 hw.1.1).2
    · exact .inr ⟨y', h', rfl⟩

/-- The bordism that is glued from two others. -/
def bordism : Bordism Y₀ Y₂ where
  surface := M
  source := φ.comp B₁.source
  target := ψ.comp B₂.target
  isIsometry_source := h.isIsometry_left.comp B₁.isIsometry_source
  isIsometry_target := h.isIsometry_right.comp B₂.isIsometry_target
  core_subset_source y hy := LocalHom.mem_domain_comp.2
    ⟨B₁.core_subset_source hy, h.core_subset_left (B₁.image_source_core_subset ⟨_, hy, rfl⟩)⟩
  core_subset_target y hy := LocalHom.mem_domain_comp.2
    ⟨B₂.core_subset_target hy, h.core_subset (B₂.image_target_core_subset ⟨_, hy, rfl⟩)⟩
  injOn_source := LocalHom.injOn_comp B₁.injOn_source
    (h.injOn.mono (preimage_mono B₁.image_source_subset_inner))
  injOn_target := LocalHom.injOn_comp B₂.injOn_target h.injective.injOn
  disjoint_source := by
    rw [LocalHom.image_comp, LocalHom.image_comp, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    exact disjoint_left.1 B₂.disjoint_source
      (h.mem_source x y (B₁.image_source_subset_inner hx) e.symm) hy
  disjoint_target := by
    rw [LocalHom.image_comp, LocalHom.image_comp, disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', e⟩
    obtain rfl := h.injective e
    exact disjoint_left.1 B₂.disjoint_target hy hy'
  isProperMap_core := h.isProperMap
  isThickening _ _ := h.isThickening

/-- The germ of the map of the first bordism. -/
def inl : Germ B₁.core h.bordism.core :=
  Quot.mk _ ⟨φ, h.core_subset_left, h.image_core_left⟩

/-- The germ of the map of the second bordism. -/
def inr : Germ B₂.core h.bordism.core :=
  Quot.mk _ ⟨ψ, h.core_subset, h.image_core_right⟩

/-- This bordism is glued from the two others. -/
theorem isGluing : IsGluing h.inl h.inr := by
  obtain ⟨h₁, h₂, e⟩ := h.agree
  refine ⟨⟨⟨_, rfl, h.isIsometry_left⟩, ⟨_, rfl, h.isIsometry_right⟩⟩,
    ⟨rfl, rfl, Quot.sound ⟨N, h₁, h₂, h.core_subset_middle, e⟩⟩, ?_⟩
  have hx (x : ((range B₁.outgoing.toFun)ᶜ : Set B₁.core)) : x.1.1 ∈ B₁.inner :=
    B₁.mem_inner_of_mem_core x.1.2 fun ⟨y, hy, e⟩ => x.2 ⟨⟨y.1, hy⟩, Subtype.ext e⟩
  refine ⟨.sumElim (fun x x' e => ?_) (fun y y' e => ?_) fun x y e => ?_, fun m => ?_⟩
  · exact Subtype.ext (Subtype.ext (congrArg (fun x : φ.domain => x.1)
      (h.injOn (hx x) (hx x') (congrArg Subtype.val e))))
  · exact Subtype.ext (congrArg (fun y : ψ.domain => y.1) (h.injective (congrArg Subtype.val e)))
  · exact y.2 (.inl (h.mem_source _ _ (hx x) (congrArg Subtype.val e)))
  · rcases h.exists_of_mem_remainder m.2 with ⟨x, hx, e⟩ | ⟨y, hy, e⟩
    · exact ⟨.inl ⟨⟨x.1, hx.1⟩, fun ⟨y, hy⟩ => hx.2 ⟨_, y.2, congrArg Subtype.val hy⟩⟩,
        Subtype.ext e⟩
    · exact ⟨.inr ⟨y.1, hy⟩, Subtype.ext e⟩

end IsPasted

/-- **Bordisms can be glued.** -/
theorem exists_gluing (B₁ : Bordism Y₀ Y₁) (B₂ : Bordism Y₁ Y₂) :
    ∃ (B : Bordism Y₀ Y₂) (g₁ : Germ B₁.core B.core) (g₂ : Germ B₂.core B.core),
      IsGluing g₁ g₂ :=
  have ⟨_, _, _, _, _, h⟩ := exists_isPasted B₁ B₂ (V := ⊤) (subset_univ _)
  ⟨_, _, _, h.isGluing⟩

end Bordism

end FurtherTheory

end
