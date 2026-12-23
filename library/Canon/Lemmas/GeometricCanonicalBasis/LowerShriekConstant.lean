import Canon.Lemmas.GeometricCanonicalBasis.IsCompactifiable
import Canon.Lemmas.GeometricCanonicalBasis.LowerShriekBaseChange
import Canon.Lemmas.GeometricCanonicalBasis.LowerShriekComp

/-!
# Direct images with compact support of constant sheaves

We study the complexes that are isomorphic to the direct image with compact support of the constant
sheaf along a given morphism.

## Main definitions

* `IsConstantImage`: these complexes.

## Main results

* `IsConstantImage.pullback`, `IsConstantImage.comp`, `IsConstantImage.comp_of_isGood`: inverse
  images and compositions.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] {T X Y T' X' : Scheme.{u}}

variable (ℓ k) in
/-- The complex `K` is the direct image with compact support of the constant sheaf along `g`. -/
def IsConstantImage (g : T ⟶ X) (K : AdicComplex ℓ X) : Prop :=
  ∃ _ : IsCompactifiable ℓ k g,
    Nonempty ((AdicComplex.lowerShriek ℓ k g).obj (AdicComplex.constant ℓ T) ≅ K)

/-- The constant sheaf as a constructible complex. -/
noncomputable abbrev constructibleConstant (X : Scheme.{u}) : ConstructibleComplex ℓ X :=
  ⟨AdicComplex.constant ℓ X, isConstructible_constant⟩

namespace IsConstantImage

variable {g : T ⟶ X} {K K' : AdicComplex ℓ X}

/-- The direct image with compact support of the constant sheaf is constructible. -/
theorem isConstructible (hK : IsConstantImage ℓ k g K) : K.IsConstructible := by
  obtain ⟨_, ⟨e⟩⟩ := hK
  exact isConstructible_complex_of_iso e
    (KeepsConstructible.isConstructible isConstructible_constant)

/-- Two direct images with compact support along the same morphism are isomorphic. -/
theorem nonempty_iso (hK : IsConstantImage ℓ k g K) (hK' : IsConstantImage ℓ k g K') :
    Nonempty (K ≅ K') := by
  obtain ⟨_, ⟨e⟩⟩ := hK
  obtain ⟨_, ⟨e'⟩⟩ := hK'
  exact ⟨e.symm ≪≫ e'⟩

/-- A complex isomorphic to a direct image with compact support is one as well. -/
theorem of_iso (hK : IsConstantImage ℓ k g K) (e : K ≅ K') : IsConstantImage ℓ k g K' := by
  obtain ⟨_, ⟨e'⟩⟩ := hK
  exact ⟨‹_›, ⟨e' ≪≫ e⟩⟩

/-- Base change. -/
theorem pullback (hK : IsConstantImage ℓ k g K) {h' : T' ⟶ T} {g' : T' ⟶ X'} {h : X' ⟶ X}
    [LocallyOfFiniteType h] [QuasiCompact h] (sq : IsPullback h' g' g h) :
    IsConstantImage ℓ k g' ((AdicComplex.pullback ℓ h).obj K) := by
  obtain ⟨_, ⟨e⟩⟩ := hK
  have := IsCompactifiable.of_isPullback (ℓ := ℓ) (k := k) sq
  obtain ⟨i⟩ := nonempty_lowerShriek_baseChange_iso (ℓ := ℓ) (k := k) sq
  exact ⟨this, ⟨(AdicComplex.lowerShriek ℓ k g').mapIso
    (AdicComplex.pullbackConstantIso ℓ h').symm ≪≫ (ObjectProperty.ι _).mapIso
      (i.symm.app (constructibleConstant T)) ≪≫ (AdicComplex.pullback ℓ h).mapIso e⟩⟩

/-- The source may be replaced by an isomorphic scheme. -/
theorem isIso_comp (hK : IsConstantImage ℓ k g K) (e : T' ⟶ T) [IsIso e] :
    IsConstantImage ℓ k (e ≫ g) K :=
  (hK.pullback (h' := e) (g' := e ≫ g) (h := 𝟙 X) (.of_horiz_isIso ⟨by simp⟩)).of_iso
    ((AdicComplex.pullbackId ℓ).app K)

/-- Compositions. -/
theorem comp (hK : IsConstantImage ℓ k g K) (p : X ⟶ Y) [IsCompactifiable ℓ k p]
    [IsCompactifiable ℓ k (g ≫ p)] :
    IsConstantImage ℓ k (g ≫ p) ((AdicComplex.lowerShriek ℓ k p).obj K) := by
  obtain ⟨_, ⟨e⟩⟩ := hK
  obtain ⟨i⟩ := nonempty_lowerShriek_comp_iso (ℓ := ℓ) (k := k) g p
  exact ⟨‹_›, ⟨(ObjectProperty.ι _).mapIso (i.app (constructibleConstant T)) ≪≫
    (AdicComplex.lowerShriek ℓ k p).mapIso e⟩⟩

/-- Compositions with good morphisms. -/
theorem comp_of_isGood (hK : IsConstantImage ℓ k g K) {p : X ⟶ Y} (hp : IsGood ℓ k p)
    (y : Y ⟶ Spec (.of k)) [LocallyOfFiniteType y] [QuasiCompact y] :
    IsConstantImage ℓ k (g ≫ p) ((AdicComplex.pushforward ℓ p).obj K) := by
  have := hK.choose
  have := hp.isCompactifiable y
  have := IsCompactifiable.comp_of_isGood g hp y
  have := hp.keepsConstructible y
  obtain ⟨i⟩ := nonempty_lowerShriek_iso_pushforward hp
  exact (hK.comp p).of_iso ((ObjectProperty.ι _).mapIso (i.app ⟨K, hK.isConstructible⟩))

end IsConstantImage

end ComparisonTheorems.GeometricCanonicalBasis
