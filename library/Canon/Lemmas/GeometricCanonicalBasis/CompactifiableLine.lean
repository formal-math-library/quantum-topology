import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.ProjectiveLine
import Canon.Lemmas.GeometricCanonicalBasis.IsCompactifiable
import Canon.Lemmas.GeometricCanonicalBasis.ZeroSectionComplement

/-!
# Affine spaces are compactifiable

We show that the compositions of projections of affine spaces and compactifiable morphisms are
compactifiable.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [IsAlgClosed k] [NeZero (ℓ : k)]
  {X S : Scheme.{u}}

/-- The composition of the projection of a line and a compactifiable morphism is compactifiable. -/
theorem isCompactifiable_line_comp (f : X ⟶ S) [h : IsCompactifiable ℓ k f] :
    IsCompactifiable ℓ k (𝔸(PUnit.{u + 1}; X) ↘ X ≫ f) := by
  obtain ⟨s, _, _⟩ := h.exists_locallyOfFiniteType
  obtain ⟨c⟩ := h.nonempty_compactification
  obtain ⟨P, p, ⟨L⟩⟩ := exists_projectiveLine c.scheme
  have : IsOpenImmersion (AffineSpace.map PUnit.{u + 1} c.ι) :=
    MorphismProperty.of_isPullback (AffineSpace.isPullback_map c.ι).flip inferInstance
  have := (MorphismProperty.comp_mem (@IsGood ℓ _ k _) _ _ L.isGood c.isGood).isCompactifiable s
  have hc : (AffineSpace.map PUnit.{u + 1} c.ι ≫ L.z) ≫ p ≫ c.π = 𝔸(PUnit.{u + 1}; X) ↘ X ≫ f := by
    rw [Category.assoc, reassoc_of% L.z_comp, AffineSpace.map_over_assoc, c.ι_π]
  exact hc ▸ inferInstance

/-- The composition of the projection of an affine space and a compactifiable morphism is
compactifiable. -/
instance (n : Type u) [Finite n] (f : X ⟶ S) [IsCompactifiable ℓ k f] :
    IsCompactifiable ℓ k (𝔸(n; X) ↘ X ≫ f) := by
  refine Finite.induction_empty_option (P := fun n ↦ IsCompactifiable ℓ k (𝔸(n; X) ↘ X ≫ f)) ?_
    inferInstance ?_ n
  · intro J B e h
    have := isIso_coordinateInclusion X e.symm.bijective
    rw [← coordinateInclusion_over X e.symm, Category.assoc]
    infer_instance
  · intro B _ h
    have := isCompactifiable_line_comp (ℓ := ℓ) (k := k) (𝔸(B; X) ↘ X ≫ f)
    rw [← AffineSpace.reindex_over some X, ← optionIso_hom_over_assoc, Category.assoc,
      Category.assoc]
    infer_instance

instance (n : Type u) [Finite n] [IsOfFiniteType k S] : IsCompactifiable ℓ k (𝔸(n; S) ↘ S) := by
  rw [← Category.comp_id (𝔸(n; S) ↘ S)]
  infer_instance

end ComparisonTheorems.GeometricCanonicalBasis
