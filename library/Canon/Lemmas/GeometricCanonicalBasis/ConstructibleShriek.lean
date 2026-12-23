import Canon.Lemmas.GeometricCanonicalBasis.LowerShriekTriangle

/-!
# Functors between categories of constructible complexes

We collect the inverse images and the direct images with compact support as functors between the
categories of constructible complexes.

## Main definitions

* `ConstructibleComplex.pullback`, `ConstructibleComplex.lowerShriek`: the two functors.
* `ConstructibleComplex.lowerShriekComp`: direct images with compact support along compositions.
* `ConstructibleComplex.baseChange`: base change.
* `ConstructibleComplex.closedUnit`: the restriction to a closed subscheme.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis.ConstructibleComplex

attribute [local instance] HasDerivedCategory.standard

variable (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] {X Y Z S U X' Y' : Scheme.{u}}

/-- The inverse image of constructible complexes. -/
abbrev pullback (f : Y ⟶ X) : ConstructibleComplex ℓ X ⥤ ConstructibleComplex ℓ Y :=
  restrictConstructible (AdicComplex.pullback ℓ f)

/-- The inverse image along the identity. -/
def pullbackId : pullback ℓ (𝟙 X) ≅ 𝟭 (ConstructibleComplex ℓ X) :=
  restrictConstructibleIso (G := 𝟭 _) (AdicComplex.pullbackId ℓ).hom fun _ _ ↦ inferInstance

/-- The inverse image along a composition. -/
def pullbackComp (g : Z ⟶ Y) (f : Y ⟶ X) :
    pullback ℓ f ⋙ pullback ℓ g ≅ pullback ℓ (g ≫ f) :=
  (restrictConstructibleComp _ _).symm ≪≫
    restrictConstructibleIso (AdicComplex.pullbackComp' rfl).inv fun _ _ ↦ inferInstance

/-- The direct image with compact support of constructible complexes. -/
abbrev lowerShriek (f : Y ⟶ X) [IsCompactifiable ℓ k f] :
    ConstructibleComplex ℓ Y ⥤ ConstructibleComplex ℓ X :=
  restrictConstructible (AdicComplex.lowerShriek ℓ k f)

/-- The direct image with compact support along a composition. -/
def lowerShriekComp (g : Z ⟶ Y) (f : Y ⟶ X) [IsCompactifiable ℓ k g] [IsCompactifiable ℓ k f]
    [IsCompactifiable ℓ k (g ≫ f)] :
    lowerShriek ℓ k g ⋙ lowerShriek ℓ k f ≅ lowerShriek ℓ k (g ≫ f) :=
  (nonempty_lowerShriek_comp_iso g f).some.symm

/-- Base change for direct images with compact support. -/
def baseChange {f : Y ⟶ X} {g : X' ⟶ X} {g' : Y' ⟶ Y} {f' : Y' ⟶ X'} (sq : IsPullback g' f' f g)
    [LocallyOfFiniteType g] [QuasiCompact g] [IsCompactifiable ℓ k f] [IsCompactifiable ℓ k f'] :
    lowerShriek ℓ k f ⋙ pullback ℓ g ≅ pullback ℓ g' ⋙ lowerShriek ℓ k f' :=
  (nonempty_lowerShriek_baseChange_iso sq).some

section Closed

variable (i : Z ⟶ X) [IsClosedImmersion i] [h : IsCompactifiable ℓ k i]

include k h in
/-- The direct image along a closed immersion keeps constructible complexes. -/
theorem keepsConstructible_pushforward : KeepsConstructible (AdicComplex.pushforward ℓ i) := by
  obtain ⟨s, _, _⟩ := h.exists_locallyOfFiniteType
  exact (IsGood.of_isClosedImmersion i).keepsConstructible s

/-- The unit of the adjunction between inverse and direct images on constructible complexes. -/
def pushforwardUnit [KeepsConstructible (AdicComplex.pushforward ℓ i)] :
    𝟭 (ConstructibleComplex ℓ X) ⟶
      pullback ℓ i ⋙ restrictConstructible (AdicComplex.pushforward ℓ i) where
  app K := ObjectProperty.homMk ((AdicComplex.pullbackPushforwardAdjunction ℓ i).unit.app K.obj)
  naturality _ _ f := ObjectProperty.hom_ext _
    ((AdicComplex.pullbackPushforwardAdjunction ℓ i).unit.naturality f.hom)

/-- The restriction of complexes to a closed subscheme. -/
def closedUnit : 𝟭 (ConstructibleComplex ℓ X) ⟶ pullback ℓ i ⋙ lowerShriek ℓ k i :=
  have := keepsConstructible_pushforward ℓ k i
  pushforwardUnit ℓ i ≫ Functor.whiskerLeft _
    (nonempty_lowerShriek_iso_pushforward (.of_isClosedImmersion i)).some.inv

variable {ℓ k i} {j : U ⟶ X} [IsOpenImmersion j] (hij : IsCompl (Set.range i) (Set.range j))
  (f : X ⟶ S) [IsCompactifiable ℓ k f] [IsCompactifiable ℓ k (j ≫ f)]

include hij in
/-- The restriction to a closed subscheme becomes invertible under the direct image with compact
support along `f` if the direct image with compact support from the complement vanishes. -/
theorem isIso_map_closedUnit {K : ConstructibleComplex ℓ X}
    (hK : IsZero ((pullback ℓ j ⋙ lowerShriek ℓ k (j ≫ f)).obj K)) :
    IsIso ((lowerShriek ℓ k f).map ((closedUnit ℓ k i).app K)) := by
  obtain ⟨s, _, _⟩ := h.exists_locallyOfFiniteType
  have := isNoetherian_of_finiteType s
  have := keepsConstructible_pushforward ℓ k i
  have : IsIso ((ObjectProperty.ι _).map ((lowerShriek ℓ k f).map ((pushforwardUnit ℓ i).app K))) :=
    AdicComplex.isIso_lowerShriek_map_unit hij f K.property ((ObjectProperty.ι _).map_isZero hK)
  have := isIso_of_reflects_iso ((lowerShriek ℓ k f).map ((pushforwardUnit ℓ i).app K))
    (ObjectProperty.ι _)
  rw [closedUnit, NatTrans.comp_app, Functor.map_comp]
  infer_instance

end Closed

end ComparisonTheorems.GeometricCanonicalBasis.ConstructibleComplex
