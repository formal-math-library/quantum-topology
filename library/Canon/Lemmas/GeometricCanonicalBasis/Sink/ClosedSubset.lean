import Canon.Lemmas.GeometricCanonicalBasis.GoodDescent
import Canon.Lemmas.GeometricCanonicalBasis.OpenBaseChange
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.Complex

/-!
# The part of a complex with support in a closed subset

Let `i : Z ⟶ X` be the inclusion of a closed subset of a scheme, with the reduced structure. The
part of a complex with support in `Z` is its image under the right adjoint of `i_*`, followed by
`i_*`. We compute it for direct images along morphisms `f : Y ⟶ X`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Pretriangulated Scheme IdealSheafData

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}} (f : Y ⟶ X) (Z : Closeds X)

/-- The reduced closed subscheme and the open subscheme of a closed subset are complementary. -/
theorem isCompl_range_subschemeι : IsCompl (Set.range (vanishingIdeal Z).subschemeι)
    (Set.range (Scheme.Opens.ι (X := X) Z.compl)) := by
  rw [range_subschemeι, coe_support_vanishingIdeal, Scheme.Opens.range_ι]
  exact isCompl_compl

/-- The closed subscheme of the empty subset is empty. -/
theorem isEmpty_subscheme_bot : IsEmpty (vanishingIdeal (⊥ : Closeds X)).subscheme := by
  have h := range_subschemeι (vanishingIdeal (⊥ : Closeds X))
  rw [coe_support_vanishingIdeal] at h
  exact Set.range_eq_empty_iff.1 h

namespace AdicComplex

variable [IsLocallyNoetherian X]

/-- A direct image along a morphism into a closed subset vanishes on the complement. -/
theorem isZero_pullback_pushforward_of_subset (h : Set.range f ⊆ Z) (K : AdicComplex ℓ Y) :
    IsZero ((pullback ℓ (Scheme.Opens.ι (X := X) Z.compl)).obj ((pushforward ℓ f).obj K)) := by
  let U : X.Opens := Z.compl
  have : IsEmpty (f ⁻¹ᵁ U) := ⟨fun y ↦ y.2 (h ⟨y.1, rfl⟩)⟩
  exact isZero_pullback_pushforward_of_isPullback (isPullback_morphismRestrict f U).flip
    (isZero_of_isEmpty _)

variable {Z} in
/-- A complex that vanishes outside a closed subset is its own part with support in this subset. -/
theorem nonempty_upperShriek_iso_of_isZero {K : AdicComplex ℓ X}
    (h : IsZero ((pullback ℓ (Scheme.Opens.ι (X := X) Z.compl)).obj K)) :
    Nonempty ((pushforward ℓ (vanishingIdeal Z).subschemeι).obj
      ((upperShriek ℓ (vanishingIdeal Z).subschemeι).obj K) ≅ K) := by
  obtain ⟨δ, hT⟩ := exists_triangle_upperShriek (isCompl_range_subschemeι Z) K
  have h₁ := (pushforward ℓ (Scheme.Opens.ι (X := X) Z.compl)).map_isZero h
  have : IsIso ((upperShriekAdjunction ℓ (vanishingIdeal Z).subschemeι).counit.app K) :=
    (Triangle.isZero₃_iff_isIso₁ _ hT).1 h₁
  exact ⟨asIso ((upperShriekAdjunction ℓ (vanishingIdeal Z).subschemeι).counit.app K)⟩

/-- The part with support in a closed subset of a direct image from the complement vanishes. -/
theorem isZero_upperShriek_pushforward (K : AdicComplex ℓ (f ⁻¹ᵁ Z.compl)) :
    IsZero ((upperShriek ℓ (vanishingIdeal Z).subschemeι).obj
      ((pushforward ℓ ((f ⁻¹ᵁ Z.compl).ι ≫ f)).obj K)) := by
  let U : X.Opens := Z.compl
  have e := (pushforwardComp' (isPullback_morphismRestrict f U).w).app K
  have h := (isRecollement (ℓ := ℓ) (isCompl_range_subschemeι Z)).isZero_obj_rightAdjoint
    (upperShriekAdjunction ℓ (vanishingIdeal Z).subschemeι) ((pushforward ℓ (f ∣_ U)).obj K)
  exact h.of_iso ((upperShriek ℓ _).mapIso e.symm)

/-- A direct image is built from its part with support in a closed subset and from the direct image
of the restriction to the part over the complement. -/
theorem prop_pushforward_iff_of_upperShriek (K : AdicComplex ℓ Y)
    {Q : ObjectProperty (AdicComplex ℓ X)} [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms]
    (hZ : Q ((pushforward ℓ (vanishingIdeal Z).subschemeι).obj
      ((upperShriek ℓ (vanishingIdeal Z).subschemeι).obj ((pushforward ℓ f).obj K)))) :
    Q ((pushforward ℓ f).obj K) ↔
      Q ((pushforward ℓ ((f ⁻¹ᵁ Z.compl).ι ≫ f)).obj ((pullback ℓ (f ⁻¹ᵁ Z.compl).ι).obj K)) := by
  let U : X.Opens := Z.compl
  obtain ⟨δ, hT⟩ := exists_triangle_upperShriek (isCompl_range_subschemeι Z)
    ((pushforward ℓ f).obj K)
  have sq := (isPullback_morphismRestrict f U).flip
  have := isIso_baseChange_of_isOpenImmersion sq K
  have e₁ : (pullback ℓ U.ι).obj ((pushforward ℓ f).obj K) ≅
      (pushforward ℓ (f ∣_ U)).obj ((pullback ℓ (f ⁻¹ᵁ U).ι).obj K) :=
    asIso ((baseChange sq.w).app K)
  have e := (pushforward ℓ U.ι).mapIso e₁ ≪≫ (pushforwardComp' sq.w.symm).app _
  have h₂ := Q.ext_of_isTriangulatedClosed₂ _ hT hZ
  have h₃ := Q.ext_of_isTriangulatedClosed₃ _ hT hZ
  exact ⟨fun h ↦ Q.prop_of_iso e (h₃ h), fun h ↦ h₂ (Q.prop_of_iso e.symm h)⟩

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis
