import Canon.Lemmas.GeometricCanonicalBasis.ConstructibleShriek
import Canon.Lemmas.GeometricCanonicalBasis.Fourier.Coordinates
import Canon.Lemmas.GeometricCanonicalBasis.Linear

/-!
# Direct images along sections of a line

We study the direct image along a section of a morphism, for instance of an affine line, as a
functor between categories of constructible complexes.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] {X Y Z : Scheme.{u}}

/-- The zero section of the affine line. -/
noncomputable abbrev lineZero (X : Scheme.{u}) : X ⟶ AffineLine X := affinePoint (𝟙 X) 0

instance : IsClosedImmersion (lineZero X) := isClosedImmersion_affinePoint 0

namespace ConstructibleComplex

/-- The direct image with compact support along the identity is the identity. -/
theorem nonempty_lowerShriek_id_iso [IsCompactifiable ℓ k (𝟙 X)] :
    Nonempty (lowerShriek ℓ k (𝟙 X) ≅ 𝟭 (ConstructibleComplex ℓ X)) := by
  obtain ⟨e⟩ := nonempty_lowerShriek_iso_extendByZero (ℓ := ℓ) (k := k) (f := 𝟙 X)
  exact ⟨e ≪≫ restrictConstructibleIso (G := 𝟭 _) (AdicComplex.extendByZeroId ℓ X).hom
    fun _ _ ↦ inferInstance⟩

/-- The direct image with compact support along a morphism is a left inverse of the direct image
along a section of the morphism. -/
theorem nonempty_pushforward_lowerShriek_iso {s : X ⟶ Y} {q : Y ⟶ X} (h : s ≫ q = 𝟙 X)
    [IsClosedImmersion s] [hq : IsCompactifiable ℓ k q]
    [KeepsConstructible (AdicComplex.pushforward ℓ s)] :
    Nonempty (restrictConstructible (AdicComplex.pushforward ℓ s) ⋙ lowerShriek ℓ k q ≅ 𝟭 _) := by
  have : IsOfFiniteType k Y := ⟨IsCompactifiable.exists_locallyOfFiniteType_source ℓ q⟩
  obtain ⟨e⟩ := nonempty_lowerShriek_iso_pushforward (ℓ := ℓ) (k := k) (.of_isClosedImmersion s)
  have h₀ {f : X ⟶ X} (hf : f = 𝟙 X) [IsCompactifiable ℓ k f] :
      Nonempty (lowerShriek ℓ k f ≅ 𝟭 (ConstructibleComplex ℓ X)) := by
    subst hf
    exact nonempty_lowerShriek_id_iso
  obtain ⟨e'⟩ := h₀ h
  exact ⟨Functor.isoWhiskerRight e.symm _ ≪≫ lowerShriekComp ℓ k s q ≪≫ e'⟩

end ConstructibleComplex

end ComparisonTheorems.GeometricCanonicalBasis
