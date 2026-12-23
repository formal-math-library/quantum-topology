import Canon.Lemmas.FurtherTheory.StolzTeichner.EmptyCollar

/-!
# Closed surfaces

Families of closed surfaces are bordisms from the empty collar to itself.

## Main definitions

* `FurtherTheory.closedBordism Y hY`: the family `Y` of closed surfaces as a bordism.
* `FurtherTheory.closedBordismMap φ`: an isometry of families of closed surfaces as a map of
  bordisms.
* `FurtherTheory.cutFirst`, `FurtherTheory.cutSecond`: the parts of a family of closed surfaces that
  is cut along the core of a collar.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace FurtherTheory

open CSManifold

variable {M N S' S : CSManifold.{u}}

theorem CSManifold.LocalHom.image_ofHom (f : Hom M N) (A : Set M.space) :
    (ofHom f).image A = f '' A := by
  ext x
  exact ⟨fun ⟨y, hy, e⟩ => ⟨y.1, hy, e⟩, fun ⟨y, hy, e⟩ => ⟨⟨y, trivial⟩, hy, e⟩⟩

theorem Bordism.remainder_default {Y₀ Y₁ : Collar S} :
    remainder (default : LocalHom Y₀.total M) (default : LocalHom Y₁.total M) = univ := by
  rw [remainder, LocalHom.image_default, LocalHom.image_default, union_self, compl_empty]

theorem Collar.plus_union_core (Y : Collar S) :
    (Y.plus ∪ range Y.incl : Set Y.total.space) = (Y.minus : Set Y.total.space)ᶜ := by
  refine subset_antisymm (union_subset (disjoint_left.1 Y.disjoint_sides) ?_) fun x hx => ?_
  · exact subset_compl_comm.1 (Y.compl_core ▸ subset_union_right)
  · by_cases h : x ∈ range Y.incl
    · exact .inr h
    · exact .inl ((Y.compl_core.subset h).resolve_right hx)

theorem Collar.minus_union_core (Y : Collar S) :
    (Y.minus ∪ range Y.incl : Set Y.total.space) = (Y.plus : Set Y.total.space)ᶜ := by
  refine subset_antisymm (union_subset (disjoint_right.1 Y.disjoint_sides) ?_) fun x hx => ?_
  · exact subset_compl_comm.1 (Y.compl_core ▸ subset_union_left)
  · by_cases h : x ∈ range Y.incl
    · exact .inr h
    · exact .inl ((Y.compl_core.subset h).resolve_left hx)

/-- A family of closed surfaces as a bordism. -/
def closedBordism (Y : EuclideanFamily S) (hY : IsProperMap Y.proj) :
    Bordism (emptyCollar S) (emptyCollar S) where
  surface := Y
  source := default
  target := default
  isIsometry_source := EuclideanFamily.isIsometry_default _ _ _
  isIsometry_target := EuclideanFamily.isIsometry_default _ _ _
  core_subset_source := range_subset_iff.2 isEmptyElim
  core_subset_target := range_subset_iff.2 isEmptyElim
  injOn_source x := isEmptyElim x
  injOn_target x := isEmptyElim x
  disjoint_source := LocalHom.image_default _ ▸ empty_disjoint _
  disjoint_target := LocalHom.image_default _ ▸ empty_disjoint _
  isProperMap_core := hY.comp (IsClosed.isClosedEmbedding_subtypeVal
    (Bordism.remainder_default.symm ▸ isClosed_univ)).isProperMap
  isThickening _ _ _ _ := by
    rw [Bordism.remainder_default, univ_union, univ_union, interior_univ]

theorem core_closedBordism (Y : EuclideanFamily S) (hY : IsProperMap Y.proj) :
    (closedBordism Y hY).core = univ :=
  Bordism.remainder_default

/-- An isometry of families of closed surfaces as a map of bordisms. -/
def closedBordismMap {f : Hom S' S} {Y' : EuclideanFamily S'} {hY' : IsProperMap Y'.proj}
    {Y : EuclideanFamily S} {hY : IsProperMap Y.proj} (φ : EuclideanFamily.Isometry f Y' Y) :
    Bordism.Map f (closedBordism Y' hY') (closedBordism Y hY) where
  onSurface := Quot.mk _ ⟨.ofHom φ.map, fun _ _ => trivial,
    (subset_univ _).trans (core_closedBordism Y hY).superset⟩
  isIsometric := ⟨_, rfl, φ.isIsometry⟩
  onSource := default
  onTarget := default
  incoming_comp := Subsingleton.elim _ _
  outgoing_comp := Subsingleton.elim _ _

/-- Such a map is fibrewise invertible if the isometry is bijective on the fibres. -/
theorem isFibrewise_closedBordismMap {f : Hom S' S} {Y' : EuclideanFamily S'}
    {hY' : IsProperMap Y'.proj} {Y : EuclideanFamily S} {hY : IsProperMap Y.proj}
    {φ : EuclideanFamily.Isometry f Y' Y}
    (h : ∀ s, BijOn φ.map (Y'.proj ⁻¹' {s}) (Y.proj ⁻¹' {f s})) :
    (closedBordismMap φ (hY' := hY') (hY := hY)).IsFibrewise := by
  refine ⟨Collar.Map.isFibrewise_of_isEmpty _, Collar.Map.isFibrewise_of_isEmpty _,
    fun s => ⟨fun x hx => (h s).mapsTo hx, fun x hx x' hx' e => ?_, fun y hy => ?_⟩⟩
  · exact Subtype.ext ((h s).injOn hx hx' (congrArg Subtype.val e))
  · obtain ⟨x, hx, e⟩ := (h s).surjOn hy
    exact ⟨⟨x, (core_closedBordism Y' hY').superset trivial⟩, hx, Subtype.ext e⟩

section Cut

variable {Y : Collar S} {X : EuclideanFamily S}
  (φ : EuclideanFamily.Isometry (.id S) Y.toEuclideanFamily X) (hφ : IsHomeomorph φ.map)
  (hX : IsProperMap X.proj)

include hφ in
theorem disjoint_image_ofHom : Disjoint ((LocalHom.ofHom φ.map).image Y.plus)
    ((LocalHom.ofHom φ.map).image (Y.minus ∪ range Y.incl)) := by
  rw [LocalHom.image_ofHom, LocalHom.image_ofHom, disjoint_image_iff hφ.injective,
    Y.minus_union_core]
  exact disjoint_compl_right

/-- Let a collar `Y` consist of a family of closed surfaces.  Their positive side is a bordism from
the empty collar to `Y`. -/
def cutFirst : Bordism (emptyCollar S) Y where
  surface := X
  source := default
  target := .ofHom φ.map
  isIsometry_source := EuclideanFamily.isIsometry_default _ _ _
  isIsometry_target := φ.isIsometry
  core_subset_source := range_subset_iff.2 isEmptyElim
  core_subset_target _ _ := trivial
  injOn_source x := isEmptyElim x
  injOn_target := (hφ.injective.comp Subtype.val_injective).injOn
  disjoint_source := LocalHom.image_default _ ▸ empty_disjoint _
  disjoint_target := disjoint_image_ofHom φ hφ
  isProperMap_core := hX.comp (IsClosed.isClosedEmbedding_subtypeVal (by
    rw [Bordism.remainder, LocalHom.image_default, LocalHom.image_ofHom, empty_union]
    exact (hφ.isOpenMap _ Y.minus.2).isClosed_compl)).isProperMap
  isThickening V₀ V₁ _ h₁ := by
    rw [Bordism.remainder, LocalHom.image_default, LocalHom.image_ofHom, LocalHom.image_ofHom,
      empty_union, ← image_compl_eq hφ.bijective, LocalHom.image_default, union_empty,
      ← image_union, ← Y.plus_union_core]
    refine (image_mono (union_subset_union_right _ h₁)).trans (interior_maximal (image_mono ?_)
      (hφ.isOpenMap _ (Y.plus.2.union V₁.2)))
    rw [Y.plus_union_core, union_inter_distrib_left, compl_union_self, inter_univ]
    exact union_subset_union_left _ (disjoint_left.1 Y.disjoint_sides)

/-- The negative side is a bordism from `Y` to the empty collar. -/
def cutSecond : Bordism Y (emptyCollar S) where
  surface := X
  source := .ofHom φ.map
  target := default
  isIsometry_source := φ.isIsometry
  isIsometry_target := EuclideanFamily.isIsometry_default _ _ _
  core_subset_source _ _ := trivial
  core_subset_target := range_subset_iff.2 isEmptyElim
  injOn_source := (hφ.injective.comp Subtype.val_injective).injOn
  injOn_target x := isEmptyElim x
  disjoint_source := LocalHom.image_default _ ▸ disjoint_empty _
  disjoint_target := LocalHom.image_default _ ▸ empty_disjoint _
  isProperMap_core := hX.comp (IsClosed.isClosedEmbedding_subtypeVal (by
    rw [Bordism.remainder, LocalHom.image_default, LocalHom.image_ofHom, union_empty]
    exact (hφ.isOpenMap _ Y.plus.2).isClosed_compl)).isProperMap
  isThickening V₀ V₁ h₀ _ := by
    rw [Bordism.remainder, LocalHom.image_default, LocalHom.image_ofHom, LocalHom.image_ofHom,
      union_empty, ← image_compl_eq hφ.bijective, LocalHom.image_default, union_empty,
      ← image_union, ← Y.minus_union_core]
    refine (image_mono (union_subset_union_right _ h₀)).trans (interior_maximal (image_mono ?_)
      (hφ.isOpenMap _ (Y.minus.2.union V₀.2)))
    rw [Y.minus_union_core, union_inter_distrib_left, compl_union_self, inter_univ]
    exact union_subset_union_left _ (disjoint_right.1 Y.disjoint_sides)

theorem core_cutFirst : (cutFirst φ hφ hX).core = φ.map '' (Y.minus : Set Y.total.space)ᶜ := by
  rw [image_compl_eq hφ.bijective, ← LocalHom.image_ofHom]
  exact congrArg compl ((congrArg (· ∪ _) (LocalHom.image_default _)).trans (empty_union _))

theorem core_cutSecond : (cutSecond φ hφ hX).core = φ.map '' (Y.plus : Set Y.total.space)ᶜ := by
  rw [image_compl_eq hφ.bijective, ← LocalHom.image_ofHom]
  exact congrArg compl ((congrArg (_ ∪ ·) (LocalHom.image_default _)).trans (union_empty _))

/-- The closed surfaces are glued from the two sides. -/
theorem isGluing_cut : Bordism.IsGluing (B₁ := cutFirst φ hφ hX) (B₂ := cutSecond φ hφ hX)
    (B := closedBordism X hX) (.ofSubset ((subset_univ _).trans (core_closedBordism X hX).superset))
    (.ofSubset ((subset_univ _).trans (core_closedBordism X hX).superset)) := by
  refine ⟨⟨⟨_, rfl, X.isIsometry_id⟩, _, rfl, X.isIsometry_id⟩,
    ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, rfl⟩, ?_⟩
  have h₁ (x : ((range (cutFirst φ hφ hX).outgoing.toFun)ᶜ : Set (cutFirst φ hφ hX).core)) :
      x.1.1 ∈ φ.map '' Y.plus := by
    obtain ⟨y, hy, e⟩ := (core_cutFirst φ hφ hX).subset x.1.2
    refine ⟨y, (Y.plus_union_core.superset hy).resolve_right fun h => x.2 ⟨⟨y, h⟩, ?_⟩, e⟩
    exact Subtype.ext e
  have h₂ (x : (cutSecond φ hφ hX).core) : x.1 ∉ φ.map '' Y.plus :=
    (image_compl_eq hφ.bijective).subset ((core_cutSecond φ hφ hX).subset x.2)
  refine ⟨.sumElim (fun x y e => ?_) (fun x y e => ?_) fun x y e => ?_, fun x => ?_⟩
  · exact Subtype.ext (Subtype.ext (congrArg (fun z => z.1) e))
  · exact Subtype.ext (congrArg (fun z => z.1) e)
  · exact h₂ y ((congrArg (fun z => z.1) e : x.1.1 = y.1) ▸ h₁ x)
  · by_cases hx : x.1 ∈ φ.map '' Y.plus
    · refine ⟨.inl ⟨⟨x.1, (core_cutFirst φ hφ hX).superset (image_mono
        (disjoint_left.1 Y.disjoint_sides) hx)⟩, ?_⟩, rfl⟩
      rintro ⟨y, e⟩
      obtain ⟨z, hz, e'⟩ := hx
      obtain rfl : y.1 = z := hφ.injective ((congrArg (fun z => z.1) e).trans e'.symm)
      exact disjoint_left.1 Y.disjoint_plus_core hz y.2
    · refine ⟨.inr ⟨x.1, (core_cutSecond φ hφ hX).superset ?_⟩, rfl⟩
      exact (image_compl_eq hφ.bijective).superset hx

end Cut

end FurtherTheory

end
