import Canon.Lemmas.Links3.Geometry.Refinement
import Canon.Published3.PointConfiguration.FlipStep

/-!
# Triangulations of labelled points

A triangulation of a configuration of labelled points, in terms of the labels.
-/

namespace Published3.PointConfiguration

variable {J E : Type*} [AddCommGroup E] [Module ℝ E] {p : J → E} {A : Set J} {T : Set (Set J)}

/-- A triangulation consists of sets of labels of affinely independent points with the affine span of
the configuration. Their convex hulls cover that of the configuration, and two of them meet in the
convex hull of the points with common labels. -/
theorem isTriangulation_iff : IsTriangulation p A T ↔
    (∀ C ∈ T, C ⊆ A ∧ AffineIndependent ℝ (fun j : C => p j) ∧
      affineSpan ℝ (p '' C) = affineSpan ℝ (p '' A)) ∧
    convexHull ℝ (p '' A) ⊆ ⋃ C ∈ T, convexHull ℝ (p '' C) ∧
    ∀ C ∈ T, ∀ D ∈ T, convexHull ℝ (p '' C) ∩ convexHull ℝ (p '' D) ⊆
      convexHull ℝ (p '' (C ∩ D)) := by
  have hi {C : Set J} (hC : Set.InjOn p C) : AffineIndependent ℝ (fun j : C => p j) ↔
      AffineIndependent ℝ ((↑) : ↥(p '' C) → E) :=
    affineIndependent_equiv (p := ((↑) : ↥(p '' C) → E)) (Equiv.Set.imageOfInjOn p C hC)
  rw [IsTriangulation, RegularFlip.isTriangulation_iff]
  simp only [Set.forall_mem_image, Set.biUnion_image]
  constructor
  · rintro ⟨hp, hA, h1, h2, h3⟩
    refine ⟨fun C hC => ⟨hA C hC, (hi (hp.mono (Set.subset_sUnion_of_mem hC))).2 (h1 hC).2.1,
      (h1 hC).2.2⟩, h2, fun C hC D hD => ?_⟩
    rw [hp.image_inter (Set.subset_sUnion_of_mem hC) (Set.subset_sUnion_of_mem hD)]
    exact h3 hC hD
  · rintro ⟨h1, h2, h3⟩
    have key {C D : Set J} (hC : C ∈ T) (hD : D ∈ T) {a : J} (ha : a ∈ C) (h : p a ∈ p '' D) :
        a ∈ D := by
      have h4 := convexHull_subset_affineSpan _ (h3 C hC D hD
        ⟨subset_convexHull ℝ _ ⟨a, ha, rfl⟩, subset_convexHull ℝ _ h⟩)
      rw [← Subtype.image_preimage_coe, ← Set.image_comp] at h4
      exact ((h1 C hC).2.1.mem_affineSpan_iff ⟨a, ha⟩ _).1 h4
    have hp : Set.InjOn p (⋃₀ T) := by
      rintro a ⟨C, hC, ha⟩ b ⟨D, hD, hb⟩ hab
      exact congrArg Subtype.val ((h1 D hD).2.1.injective
        (a₁ := ⟨a, key hC hD ha ⟨b, hb, hab.symm⟩⟩) (a₂ := ⟨b, hb⟩) hab)
    refine ⟨hp, fun C hC => (h1 C hC).1, fun C hC => ⟨Set.image_mono (h1 C hC).1,
      (hi (hp.mono (Set.subset_sUnion_of_mem hC))).1 (h1 C hC).2.1, (h1 C hC).2.2⟩, h2,
      fun C hC D hD => ?_⟩
    rw [← hp.image_inter (Set.subset_sUnion_of_mem hC) (Set.subset_sUnion_of_mem hD)]
    exact h3 C hC D hD

end Published3.PointConfiguration
