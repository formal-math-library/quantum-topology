import Mathlib.AlgebraicGeometry.AffineSpace

/-!
# Coordinate subspaces of affine space

An injective map of the sets of coordinates gives a closed immersion of affine spaces: the other
coordinates vanish on its image.
-/

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {J B C : Type u} (S : Scheme.{u})

/-- The morphism of affine spaces at which the coordinates in the image of `σ` are the given ones
and the other coordinates vanish. -/
noncomputable def coordinateInclusion (σ : B → J) : 𝔸(B; S) ⟶ 𝔸(J; S) :=
  homOfVector (𝔸(B; S) ↘ S) (Function.extend σ (coord S) 0)

/-- The inclusion of a coordinate subspace is a morphism over the base. -/
@[reassoc (attr := simp)]
theorem coordinateInclusion_over (σ : B → J) :
    coordinateInclusion S σ ≫ 𝔸(J; S) ↘ S = 𝔸(B; S) ↘ S :=
  homOfVector_over _ _

/-- The coordinate with number `σ b` restricts to the coordinate with number `b`. -/
theorem coordinateInclusion_appTop_coord {σ : B → J} (hσ : Function.Injective σ) (b : B) :
    (coordinateInclusion S σ).appTop (coord S (σ b)) = coord S b :=
  (homOfVector_appTop_coord _ _ _).trans (hσ.extend_apply _ _ _)

/-- The other coordinates vanish on the coordinate subspace. -/
theorem coordinateInclusion_appTop_coord_of_notMem {σ : B → J} {j : J} (hj : j ∉ Set.range σ) :
    (coordinateInclusion S σ).appTop (coord S j) = 0 :=
  (homOfVector_appTop_coord _ _ _).trans (Function.extend_apply' _ _ _ hj)

/-- The projection to the coordinates in the image of `σ` is a left inverse of the inclusion. -/
@[reassoc]
theorem coordinateInclusion_reindex {σ : B → J} (hσ : Function.Injective σ) :
    coordinateInclusion S σ ≫ reindex σ S = 𝟙 _ := by
  refine hom_ext (by simp) fun b ↦ ?_
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, reindex_appTop_coord,
    coordinateInclusion_appTop_coord S hσ, Scheme.Hom.id_appTop, CommRingCat.id_apply]

/-- Coordinate subspaces are closed. -/
theorem isClosedImmersion_coordinateInclusion {σ : B → J} (hσ : Function.Injective σ) :
    IsClosedImmersion (coordinateInclusion S σ) := by
  have : IsSeparated (reindex σ S ≫ 𝔸(B; S) ↘ S) := by
    rw [reindex_over]
    infer_instance
  have : IsSeparated (reindex σ S) := IsSeparated.of_comp _ (𝔸(B; S) ↘ S)
  have : IsClosedImmersion (coordinateInclusion S σ ≫ reindex σ S) := by
    rw [coordinateInclusion_reindex S hσ]
    infer_instance
  exact IsClosedImmersion.of_comp _ (reindex σ S)

/-- The image of a coordinate subspace is the set where the other coordinates vanish. -/
theorem mem_range_coordinateInclusion_iff {σ : B → J} (hσ : Function.Injective σ) (x : 𝔸(J; S)) :
    x ∈ Set.range (coordinateInclusion S σ) ↔
      ∀ j ∉ Set.range σ, x ∉ 𝔸(J; S).basicOpen (coord S j) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨y, rfl⟩ j hj hy
    have := (Scheme.preimage_basicOpen_top (coordinateInclusion S σ) (coord S j)).le hy
    rw [coordinateInclusion_appTop_coord_of_notMem S hj, Scheme.basicOpen_zero] at this
    exact this
  · let f := 𝔸(J; S).fromSpecResidueField x
    have hf : f = (f ≫ reindex σ S) ≫ coordinateInclusion S σ := by
      refine hom_ext (by simp) fun j ↦ ?_
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      by_cases hj : j ∈ Set.range σ
      · obtain ⟨b, rfl⟩ := hj
        rw [coordinateInclusion_appTop_coord S hσ, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
          reindex_appTop_coord]
      · rw [coordinateInclusion_appTop_coord_of_notMem S hj, map_zero, ← basicOpen_eq_bot_iff,
          ← Scheme.preimage_basicOpen_top]
        refine eq_bot_iff.2 fun y hy ↦ h j hj ?_
        rwa [Scheme.Hom.mem_preimage, Scheme.fromSpecResidueField_apply] at hy
    obtain ⟨y⟩ : Nonempty (Spec (𝔸(J; S).residueField x)) := inferInstance
    refine ⟨(f ≫ reindex σ S) y, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← hf, Scheme.fromSpecResidueField_apply]

/-- A coordinate subspace of a coordinate subspace is a coordinate subspace. -/
theorem coordinateInclusion_comp {σ : B → J} (hσ : Function.Injective σ) {τ : J → C}
    (hτ : Function.Injective τ) :
    coordinateInclusion S σ ≫ coordinateInclusion S τ = coordinateInclusion S (τ ∘ σ) := by
  refine hom_ext (by simp) fun c ↦ ?_
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  by_cases hc : c ∈ Set.range τ
  · obtain ⟨j, rfl⟩ := hc
    rw [coordinateInclusion_appTop_coord S hτ]
    by_cases hj : j ∈ Set.range σ
    · obtain ⟨b, rfl⟩ := hj
      exact (coordinateInclusion_appTop_coord S hσ b).trans
        (coordinateInclusion_appTop_coord S (hτ.comp hσ) b).symm
    · rw [coordinateInclusion_appTop_coord_of_notMem S hj,
        coordinateInclusion_appTop_coord_of_notMem S]
      rintro ⟨b, hb⟩
      exact hj ⟨b, hτ hb⟩
  · rw [coordinateInclusion_appTop_coord_of_notMem S hc, map_zero,
      coordinateInclusion_appTop_coord_of_notMem S]
    rintro ⟨b, hb⟩
    exact hc ⟨σ b, hb⟩

/-- A bijection of the coordinates gives an isomorphism. -/
theorem isIso_coordinateInclusion {σ : B → J} (hσ : Function.Bijective σ) :
    IsIso (coordinateInclusion S σ) := by
  refine ⟨reindex σ S, coordinateInclusion_reindex S hσ.1, hom_ext (by simp) fun j ↦ ?_⟩
  obtain ⟨b, rfl⟩ := hσ.2 j
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, coordinateInclusion_appTop_coord S hσ.1,
    reindex_appTop_coord, Scheme.Hom.id_appTop, CommRingCat.id_apply]

/-- An affine space with one more coordinate is a line over the given affine space. -/
noncomputable def optionIso (B : Type u) : 𝔸(Option B; S) ≅ 𝔸(PUnit.{u + 1}; 𝔸(B; S)) where
  hom := homOfVector (reindex some S) fun _ ↦ coord S none
  inv := homOfVector (𝔸(PUnit.{u + 1}; 𝔸(B; S)) ↘ 𝔸(B; S) ≫ 𝔸(B; S) ↘ S) fun b ↦
    b.elim (coord 𝔸(B; S) PUnit.unit) fun b ↦
      (𝔸(PUnit.{u + 1}; 𝔸(B; S)) ↘ 𝔸(B; S)).appTop (coord S b)
  hom_inv_id := by
    refine hom_ext ?_ fun b ↦ ?_
    · rw [Category.assoc, homOfVector_over, homOfVector_over_assoc, reindex_over, Category.id_comp]
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, homOfVector_appTop_coord,
      Scheme.Hom.id_appTop, CommRingCat.id_apply]
    obtain _ | b := b
    · exact homOfVector_appTop_coord _ _ _
    · rw [Option.elim_some, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, homOfVector_over,
        reindex_appTop_coord]
  inv_hom_id := by
    refine hom_ext ?_ fun _ ↦ ?_
    · rw [Category.assoc, homOfVector_over, Category.id_comp]
      refine hom_ext (by simp) fun b ↦ ?_
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, reindex_appTop_coord,
        homOfVector_appTop_coord, Option.elim_some]
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, homOfVector_appTop_coord,
        homOfVector_appTop_coord, Scheme.Hom.id_appTop, CommRingCat.id_apply, Option.elim_none]

/-- The projection of the line to the given affine space forgets the new coordinate. -/
@[reassoc]
theorem optionIso_hom_over (B : Type u) :
    (optionIso S B).hom ≫ 𝔸(PUnit.{u + 1}; 𝔸(B; S)) ↘ 𝔸(B; S) = reindex some S :=
  homOfVector_over _ _

/-- The hyperplane where the additional coordinate vanishes is the zero section of the line. -/
theorem coordinateInclusion_some_optionIso_hom (B : Type u) :
    coordinateInclusion S some ≫ (optionIso S B).hom = homOfVector (𝟙 𝔸(B; S)) 0 := by
  refine hom_ext ?_ fun _ ↦ ?_
  · rw [Category.assoc, optionIso_hom_over, homOfVector_over,
      coordinateInclusion_reindex S (Option.some_injective B)]
  · have h : (optionIso S B).hom.appTop (coord _ PUnit.unit) = coord S none :=
      homOfVector_appTop_coord _ _ _
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h, homOfVector_appTop_coord,
      coordinateInclusion_appTop_coord_of_notMem S (by simp), Pi.zero_apply]

end ComparisonTheorems.GeometricCanonicalBasis
