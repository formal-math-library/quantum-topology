import Canon.Lemmas.GeometricCanonicalBasis.LowerShriek
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.ExtendByZero

/-!
# Base change for direct images with compact support

We show that the direct image with compact support commutes with every base change of finite type.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] {X S X' S' : Scheme.{u}} {g' : X' ⟶ X}
  {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S} [LocallyOfFiniteType g] [QuasiCompact g]

omit [LocallyOfFiniteType g] [QuasiCompact g] in
/-- A base change of a compactification. -/
theorem Compactification.exists_isPullback (sq : IsPullback g' f' f g)
    (c : Compactification ℓ k f) :
    ∃ (c' : Compactification ℓ k f') (h : c'.scheme ⟶ c.scheme),
      IsPullback g' c'.ι c.ι h ∧ IsPullback h c'.π c.π g := by
  obtain ⟨P, h, p, j, w, sq₁, sq₂⟩ := exists_isPullback_comp (p := c.π) (q := c.ι)
    (by rwa [c.ι_π])
  exact ⟨⟨P, j, p, MorphismProperty.of_isPullback sq₂ inferInstance,
    MorphismProperty.of_isPullback sq₂ inferInstance,
      MorphismProperty.of_isPullback (P := @IsGood ℓ _ k _) sq₁ c.isGood, w⟩, h, sq₂, sq₁⟩

/-- Base changes of compactifiable morphisms are compactifiable. -/
theorem IsCompactifiable.of_isPullback (sq : IsPullback g' f' f g) [h : IsCompactifiable ℓ k f] :
    IsCompactifiable ℓ k f' := by
  obtain ⟨c⟩ := h.nonempty_compactification
  obtain ⟨s, _, _⟩ := h.exists_locallyOfFiniteType
  obtain ⟨c', -⟩ := c.exists_isPullback sq
  exact ⟨⟨c'⟩, g ≫ s, inferInstance, inferInstance⟩

/-- Base change for the direct images with compact support of a compactification and its base
change. -/
theorem Compactification.nonempty_baseChange_iso [hf : IsCompactifiable ℓ k f]
    [IsCompactifiable ℓ k f'] (c : Compactification ℓ k f) (c' : Compactification ℓ k f')
    {h : c'.scheme ⟶ c.scheme} (sq : IsPullback g' c'.ι c.ι h) (sq' : IsPullback h c'.π c.π g) :
    Nonempty (restrictConstructible (c.lowerShriek ⋙ AdicComplex.pullback ℓ g) ≅
      restrictConstructible (AdicComplex.pullback ℓ g' ⋙ c'.lowerShriek)) := by
  obtain ⟨s, _, _⟩ := hf.exists_locallyOfFiniteType
  have := c.isGood.keepsConstructible s
  have := c'.isGood.keepsConstructible (g ≫ s)
  let e₁ := restrictConstructibleIso (Functor.whiskerLeft (AdicComplex.extendByZero ℓ c.ι)
    (AdicComplex.baseChange (ℓ := ℓ) sq'.w)) fun K hK ↦ c.isGood.isIso_baseChange
      (IsPullback.id_horiz c.π) sq' s (isConstructible_extendByZero c.ι hK)
  let e₂ := restrictConstructibleIso (Functor.whiskerRight
    (AdicComplex.extendByZeroBaseChange (ℓ := ℓ) sq.w) (AdicComplex.pushforward ℓ c'.π)) fun K _ ↦
      have := AdicComplex.isIso_extendByZeroBaseChange sq K
      inferInstanceAs (IsIso ((AdicComplex.pushforward ℓ c'.π).map _))
  exact ⟨e₁ ≪≫ e₂.symm⟩

/-- The direct image with compact support commutes with base change. -/
theorem nonempty_lowerShriek_baseChange_iso (sq : IsPullback g' f' f g) [h : IsCompactifiable ℓ k f]
    [IsCompactifiable ℓ k f'] :
    Nonempty (restrictConstructible (AdicComplex.lowerShriek ℓ k f) ⋙
        restrictConstructible (AdicComplex.pullback ℓ g) ≅
      restrictConstructible (AdicComplex.pullback ℓ g') ⋙
        restrictConstructible (AdicComplex.lowerShriek ℓ k f')) := by
  obtain ⟨c⟩ := h.nonempty_compactification
  obtain ⟨c', h, sq₁, sq₂⟩ := c.exists_isPullback sq
  obtain ⟨e⟩ := c.nonempty_baseChange_iso c' sq₁ sq₂
  obtain ⟨e₁⟩ := c.nonempty_lowerShriek_iso
  obtain ⟨e₂⟩ := c'.nonempty_lowerShriek_iso
  exact ⟨Functor.isoWhiskerRight e₁ _ ≪≫ (restrictConstructibleComp _ _).symm ≪≫ e ≪≫
    restrictConstructibleComp _ _ ≪≫ (Functor.isoWhiskerLeft _ e₂).symm⟩

end ComparisonTheorems.GeometricCanonicalBasis
