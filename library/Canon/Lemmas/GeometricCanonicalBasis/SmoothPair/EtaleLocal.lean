import Canon.Lemmas.GeometricCanonicalBasis.Recollement.BaseChange
import Canon.Lemmas.GeometricCanonicalBasis.WeaklyEtaleBaseChange

/-!
# Extraordinary inverse images along closed immersions are local for the étale topology

The right adjoint of the direct image along a closed immersion commutes with weakly étale base
change.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

namespace AdicComplex

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Z X' Z' : Scheme.{u}} [IsLocallyNoetherian X]
  {g' : Z' ⟶ Z} {i' : Z' ⟶ X'} {i : Z ⟶ X} {g : X' ⟶ X} [IsClosedImmersion i]
  [IsClosedImmersion i'] (sq : IsPullback g' i' i g)

include sq

/-- The direct image along a base change of a closed immersion into a locally noetherian scheme has
a right adjoint. -/
theorem isLeftAdjoint_pushforward_of_isPullback : (pushforward ℓ i').IsLeftAdjoint := by
  obtain ⟨V, h⟩ := exists_isCompl_range_ι i
  exact (isRecollement (isCompl_of_isPullback sq (IsPullback.of_hasPullback g V.ι).flip
    h)).isLeftAdjoint

/-- The right adjoint of the direct image along a closed immersion commutes with weakly étale base
change. -/
theorem nonempty_pullback_upperShriek_iso [(pushforward ℓ i').IsLeftAdjoint] [WeaklyEtale g]
    (K : AdicComplex ℓ X) :
    Nonempty ((pullback ℓ g').obj ((upperShriek ℓ i).obj K) ≅
      (upperShriek ℓ i').obj ((pullback ℓ g).obj K)) := by
  obtain ⟨V, h⟩ := exists_isCompl_range_ι i
  have sq' := (IsPullback.of_hasPullback g V.ι).flip
  have h' := isRecollement (ℓ := ℓ) (isCompl_of_isPullback sq sq' h)
  obtain ⟨δ, hT⟩ := exists_triangle_upperShriek h K
  have := isIso_baseChange_of_isClosedImmersion sq ((upperShriek ℓ i).obj K)
  have := isIso_baseChange_of_weaklyEtale sq' ((pullback ℓ V.ι).obj K)
  have h₁ : IsZero ((upperShriek ℓ i').obj ((pullback ℓ g).obj
      ((pushforward ℓ V.ι).obj ((pullback ℓ V.ι).obj K)))) :=
    (h'.isZero_obj_rightAdjoint (upperShriekAdjunction ℓ i') _).of_iso
      ((upperShriek ℓ i').mapIso (asIso ((baseChange sq'.w).app ((pullback ℓ V.ι).obj K))))
  have h₂ : IsIso ((upperShriek ℓ i').map ((pullback ℓ g).map
      ((upperShriekAdjunction ℓ i).counit.app K))) :=
    (Triangle.isZero₃_iff_isIso₁ _ ((upperShriek ℓ i').map_distinguished _
      ((pullback ℓ g).map_distinguished _ hT))).1 h₁
  exact ⟨asIso ((upperShriekAdjunction ℓ i').unit.app ((pullback ℓ g').obj _)) ≪≫
    (upperShriek ℓ i').mapIso
    (asIso ((baseChange sq.w).app ((upperShriek ℓ i).obj K))).symm ≪≫ @asIso _ _ _ _ _ h₂⟩

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis
