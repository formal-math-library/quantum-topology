import Canon.Lemmas.ClassicalLanglands.Picard.AbelJacobiUnique
import Canon.Lemmas.ClassicalLanglands.Picard.AffineLine

/-!
# The Abel–Jacobi map of the affine line

Every point of the affine line is a principal divisor, also in families. So the map that sends every
point to the trivial line bundle is an Abel–Jacobi map.

## Main results

* `RefinedNotions.isDiagonalMap_affineLine`: the constant map is an Abel–Jacobi map.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement

namespace RefinedNotions

/-- The constant map with value the trivial line bundle is an Abel–Jacobi map of the affine line. -/
theorem isDiagonalMap_affineLine (k : CommRingCat.{u}) :
    IsDiagonalMap (toPicardPrestack (pointOfBundle
      (Scheme.LineBundle.trivial (AffineLine.line k ⊗ AffineLine.line k).left))) := by
  obtain ⟨e⟩ := AffineLine.nonempty_idealModule_graph_iso (.of k (Polynomial k))
    (𝟙 (AffineLine.line k))
  exact ⟨_, (Scheme.LineBundle.trivial _).2, ⟨Scheme.Modules.tensorUnitIso _ ≪≫ e⟩, ⟨Iso.refl _⟩⟩

end RefinedNotions
