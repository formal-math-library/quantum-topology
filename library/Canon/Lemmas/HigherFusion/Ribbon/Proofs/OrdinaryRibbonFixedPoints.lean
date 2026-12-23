import Canon.HigherFusion.Ribbon.Proofs.OrdinaryFromTurn
import Canon.HigherFusion.Ribbon.Proofs.RecoveredRibbon
import Canon.Lemmas.HigherFusion.Ribbon.Proofs.FixedPointDiagram
import Canon.Lemmas.HigherFusion.Ribbon.Proofs.ReadingEquivalence
import Canon.Lemmas.HigherFusion.Ribbon.Proofs.RibbonTruncation

/-!
# Ordinary ribbon categories and homotopy fixed points

Every ordinary ribbon category is the truncation of a ribbon (∞,1)-category with homotopically
discrete spaces of morphisms, by `HigherFusion.exists_complete_ribbonCategory_of_isRibbon`.  Here we
show that it determines the homotopy fixed point: the fixed points over ordinary categories are the
ordinary ribbon categories, up to equivalence (Lurie, Example 4.4.14).

## Main results

* `HigherFusion.RibbonCategory.isRibbon_of_fullTurn`
* `HigherFusion.RibbonCategory.mk_fixedPoint_eq_iff`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

namespace RibbonCategory

variable {D D' : RibbonCategory} [i₁ : MonoidalCategory (BraidedTruncation D.Y)]
  [i₂ : BraidedCategory (BraidedTruncation D.Y)]
  {θ : 𝟭 (BraidedTruncation D.Y) ≅ 𝟭 (BraidedTruncation D.Y)} (B : D.FullTurnTwistComparisons θ)

include B in
/-- The twist of the full turn is a ribbon structure on the truncation. -/
theorem isRibbon_of_fullTurn [RigidCategory (BraidedTruncation D.Y)] : TensorCat.IsRibbon θ := by
  obtain ⟨m, b, r, φ, ⟨B'⟩, hφ⟩ := D.isFixedPoint.exists_isRibbon_truncation
  obtain ⟨K, hK, eK, h⟩ := @RotatedPictureExtension.exists_braidedEquivalence
    D.toRotatedPictureExtension D.toRotatedPictureExtension i₁ i₂ m b θ φ B B' D.isKMonoidal
    D.hasAdjoints (cobar.unit D.G) (cobar.isWeakEquivalence_unit_app D.G)
  exact @TensorCat.IsRibbon.of_preservesTwist _ _ i₁ i₂ _ _ _ m b _ K hK θ φ _ h hφ

variable [MonoidalCategory (BraidedTruncation D'.Y)] [BraidedCategory (BraidedTruncation D'.Y)]
  {θ' : 𝟭 (BraidedTruncation D'.Y) ≅ 𝟭 (BraidedTruncation D'.Y)}
  (B' : D'.FullTurnTwistComparisons θ')

include B B' in
/-- **Ordinary ribbon categories are the homotopy fixed points over ordinary categories.**  Two
ribbon (∞,1)-categories with homotopically discrete spaces of morphisms have homotopic fixed points
exactly when their truncations are equivalent by a braided functor that preserves the twists. -/
theorem mk_fixedPoint_eq_iff
    (hD : ∀ x y : ((firstDirection D.Y ⦋1⦌).obj (op ⦋1⦌)).Obj,
      IsHomotopicallyDiscrete (((firstDirection D.Y ⦋1⦌).obj (op ⦋1⦌)).homSpace x y).core)
    (hD' : ∀ x y : ((firstDirection D'.Y ⦋1⦌).obj (op ⦋1⦌)).Obj,
      IsHomotopicallyDiscrete (((firstDirection D'.Y ⦋1⦌).obj (op ⦋1⦌)).homSpace x y).core) :
    SSet.π₀.mk D.fixedPoint = SSet.π₀.mk D'.fixedPoint ↔
      ∃ (K : BraidedTruncation D.Y ⥤ BraidedTruncation D'.Y) (_ : K.Braided), K.IsEquivalence ∧
        TensorCat.PreservesTwist K θ θ' := by
  refine ⟨fun h => ?_, fun ⟨K, _, _, hK⟩ => ?_⟩
  · obtain ⟨w, hw⟩ := (exists_eq_fixedPoint_and_homotopic_iff.2 D D').1 h
    exact RotatedPictureExtension.exists_braidedEquivalence B B' D.isKMonoidal D.hasAdjoints w hw
  · obtain ⟨r⟩ := nonempty_rigidCategory_braidedTruncation D'.isPresentation.1
      D'.isPresentation.2.1 D'.hasAdjoints B'.braided
    have hv := isEquivalence_value_of_isRibbon (isRibbon_of_fullTurn B')
    let S := sectionDiagram θ'
    have hr := RotatedPictureExtension.isWeakEquivalence_twistedReadings B K hK hv
      (isWeakEquivalence_readingMap_app _ D.isKMonoidal hD _ _)
    have hr' := RotatedPictureExtension.isWeakEquivalence_twistedReadings B' (𝟭 _)
      (TensorCat.PreservesTwist.id θ') hv
      (isWeakEquivalence_readingMap_app _ D'.isKMonoidal hD' _ _)
    refine (D.presents.mk_eq_iff D'.presents
      (isInjectivelyFibrant_cobar (kanComplex_sectionDiagram θ'))
      (RotatedPictureExtension.twistedReadings B' (𝟭 _) (TensorCat.PreservesTwist.id θ') ≫
        cobar.unit S) fun X => (hr' X).comp (cobar.isWeakEquivalence_unit_app S X)).2
      ⟨RotatedPictureExtension.twistedReadings B K hK ≫ cobar.unit S, fun X =>
        (hr X).comp (cobar.isWeakEquivalence_unit_app S X)⟩

end RibbonCategory

end HigherFusion

end
