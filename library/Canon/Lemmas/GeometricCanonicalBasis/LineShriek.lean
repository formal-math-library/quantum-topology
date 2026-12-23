import Canon.Lemmas.GeometricCanonicalBasis.CompactifiableLine
import Canon.Lemmas.GeometricCanonicalBasis.ConstructibleShriek
import Canon.Lemmas.GeometricCanonicalBasis.Duality.LineBaseChange
import Canon.Lemmas.GeometricCanonicalBasis.LowerShriekAdjunction

/-!
# Direct images with compact support along lines

We show that the direct image with compact support along the projection of an affine line has a
fully faithful right adjoint, the inverse image, shifted by two.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [IsAlgClosed k] [NeZero (ℓ : k)]
  (X : Scheme.{u}) [h : IsOfFiniteType k X]

/-- A scheme of finite type over a field is a noetherian space. -/
theorem IsOfFiniteType.noetherianSpace (k : Type u) [Field k] (X : Scheme.{u})
    [h : IsOfFiniteType k X] : TopologicalSpace.NoetherianSpace X := by
  obtain ⟨s, _, _⟩ := h.exists_locallyOfFiniteType
  have := isNoetherian_of_finiteType s
  infer_instance

namespace ConstructibleComplex

/-- The direct image with compact support along a line is left adjoint to the shifted inverse image.
-/
theorem nonempty_line_adjunction [TopologicalSpace.NoetherianSpace X] :
    Nonempty (lowerShriek ℓ k (𝔸(PUnit.{u + 1}; X) ↘ X) ⊣
      shiftFunctor _ (2 : ℤ) ⋙ pullback ℓ (𝔸(PUnit.{u + 1}; X) ↘ X)) := by
  obtain ⟨s, _, _⟩ := h.exists_locallyOfFiniteType
  have := isNoetherian_of_finiteType s
  obtain ⟨P, f, ⟨L⟩⟩ := exists_projectiveLine X
  have hf : IsGood ℓ k f := L.isGood
  have := hf.keepsConstructible s
  have := hf.isProper
  have := isNoetherian_of_finiteType f
  have : TopologicalSpace.NoetherianSpace 𝔸(PUnit.{u + 1}; X) :=
    L.z.isEmbedding.isInducing.noetherianSpace
  have : QuasiCompact L.z := quasiCompact_of_noetherianSpace_source L.z
  obtain ⟨ξ, hξ⟩ := L.exists_isDirectSum (ℓ := ℓ) s
  have hξ (N : ConstructibleComplex ℓ X) := hξ _ (N.property.isGenerated s)
  obtain ⟨adj⟩ := nonempty_pushforward_adjunction 2 ξ hξ fun K N ↦
    have := hξ N
    L.bijective_map_comp_directSumSnd s (K.property.isGenerated (f ≫ s))
      (N.property.isGenerated s) _
  exact nonempty_lowerShriek_adjunction L.z_comp hf adj

instance : (lowerShriek ℓ k (𝔸(PUnit.{u + 1}; X) ↘ X)).IsLeftAdjoint :=
  have := IsOfFiniteType.noetherianSpace k X
  (nonempty_line_adjunction ℓ k X).some.isLeftAdjoint

/-- The right adjoint of the direct image with compact support along a line. -/
def lineUpper : ConstructibleComplex ℓ X ⥤ ConstructibleComplex ℓ 𝔸(PUnit.{u + 1}; X) :=
  (lowerShriek ℓ k (𝔸(PUnit.{u + 1}; X) ↘ X)).rightAdjoint

/-- The adjunction for a line. -/
def lineAdj : lowerShriek ℓ k (𝔸(PUnit.{u + 1}; X) ↘ X) ⊣ lineUpper ℓ k X :=
  Adjunction.ofIsLeftAdjoint _

section

variable [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace 𝔸(PUnit.{u + 1}; X)]

/-- The right adjoint is the inverse image, shifted by two. -/
def lineIso : lineUpper ℓ k X ≅
    pullback ℓ (𝔸(PUnit.{u + 1}; X) ↘ X) ⋙ shiftFunctor _ (2 : ℤ) :=
  (lineAdj ℓ k X).rightAdjointUniq (nonempty_line_adjunction ℓ k X).some ≪≫
    (pullback ℓ (𝔸(PUnit.{u + 1}; X) ↘ X)).commShiftIso (2 : ℤ)

instance : (lineUpper ℓ k X).CommShift ℤ := (lineAdj ℓ k X).rightAdjointCommShift ℤ

instance : (lineAdj ℓ k X).CommShift ℤ := (lineAdj ℓ k X).commShift_of_leftAdjoint ℤ

instance : (lineUpper ℓ k X).IsTriangulated := (lineAdj ℓ k X).isTriangulated_rightAdjoint

end

/-- The right adjoint of the direct image with compact support along a line is fully faithful. -/
theorem nonempty_fullyFaithful_lineUpper : Nonempty (lineUpper ℓ k X).FullyFaithful := by
  obtain ⟨s, _, _⟩ := h.exists_locallyOfFiniteType
  have := isNoetherian_of_finiteType s
  obtain ⟨h'⟩ := nonempty_fullyFaithful_pullback fun K : ConstructibleComplex ℓ X ↦
    (K.property.isGenerated s).isIso_unit_line s
  exact ⟨((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor _ (2 : ℤ))).comp h').ofIso
    ((nonempty_line_adjunction ℓ k X).some.rightAdjointUniq (lineAdj ℓ k X))⟩

/-- The inverse image on a line, followed by the direct image with compact support, is a shift. -/
theorem nonempty_pullback_lowerShriek_line_iso [TopologicalSpace.NoetherianSpace X] :
    Nonempty (pullback ℓ (𝔸(PUnit.{u + 1}; X) ↘ X) ⋙ lowerShriek ℓ k (𝔸(PUnit.{u + 1}; X) ↘ X) ≅
      shiftFunctor _ (-2 : ℤ)) := by
  obtain ⟨s, _, _⟩ := h.exists_locallyOfFiniteType
  have := isNoetherian_of_finiteType s
  exact nonempty_pullback_lowerShriek_iso
    (fun K ↦ (K.property.isGenerated s).isIso_unit_line s) 2 (nonempty_line_adjunction ℓ k X).some

instance : (lineUpper ℓ k X).Full := (nonempty_fullyFaithful_lineUpper ℓ k X).some.full

instance : (lineUpper ℓ k X).Faithful := (nonempty_fullyFaithful_lineUpper ℓ k X).some.faithful

end ConstructibleComplex

/-- The direct image with compact support of the constant sheaf along a line. -/
theorem AdicComplex.nonempty_lowerShriek_line_constant_iso :
    Nonempty ((lowerShriek ℓ k (𝔸(PUnit.{u + 1}; X) ↘ X)).obj (constant ℓ _) ≅
      (constant ℓ X)⟦(-2 : ℤ)⟧) := by
  have := IsOfFiniteType.noetherianSpace k X
  obtain ⟨e⟩ := ConstructibleComplex.nonempty_pullback_lowerShriek_line_iso ℓ k X
  let C : ConstructibleComplex ℓ X := ⟨constant ℓ X, isConstructible_constant⟩
  exact ⟨(lowerShriek ℓ k (𝔸(PUnit.{u + 1}; X) ↘ X)).mapIso (pullbackConstantIso ℓ _).symm ≪≫
    (ObjectProperty.ι _).mapIso (e.app C) ≪≫ ((ObjectProperty.ι _).commShiftIso (-2 : ℤ)).app C⟩

end ComparisonTheorems.GeometricCanonicalBasis
