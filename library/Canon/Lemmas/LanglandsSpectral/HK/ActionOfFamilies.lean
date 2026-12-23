import Canon.LanglandsStatement.GlobalAutomorphicFamily
import Canon.LanglandsStatement.SatakeFunctor.SatakeMap
import Canon.Lemmas.LanglandsSpectral.HK.ColouredFibration
import Canon.Lemmas.LanglandsSpectral.HK.CommutingSquares

/-!
# An action from its three families

The automorphic family with the sources of a Satake functor as colours is a coCartesian fibration
over the operations as soon as the automorphic family, its local part and the family of
representations are coCartesian fibrations and restriction to colours carries coCartesian edges to
locally coCartesian ones and is fibred in isofibrations.

## Main results

* `LanglandsSpectral.isCoCartesianFibration_of_families`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial InfinityCat DerivedGeometry
  LanglandsStatement ClassicalLanglands

namespace LanglandsSpectral

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  (hχ : IsDetRatio χ) {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  (hB : IsCoCartesianFibration (automorphicFamily.proj k H X))
  (hR : IsCoCartesianFibration (representationFamily.proj X BG))
  (hK : ∀ e, IsCoCartesianEdge (globalAutomorphicFamily.proj χ hχ) e →
    IsLocallyCoCartesianEdge (automorphicFamily.proj k H X)
      ((globalAutomorphicFamily.keepColours χ hχ).app _ e))
  [InnerFibration (pullback.lift (globalAutomorphicFamily.keepColours χ hχ)
    (globalAutomorphicFamily.proj χ hχ) (globalAutomorphicFamily.keepColours_proj χ hχ))]
  (hiso : ∀ s, InfinityCat.IsIsofibration
    (fibreMap (pullback.lift (globalAutomorphicFamily.keepColours χ hχ)
      (globalAutomorphicFamily.proj χ hχ) (globalAutomorphicFamily.keepColours_proj χ hχ))
      (pullback.lift_snd _ _ _) s))

include hS hA hB hR hK hiso

/-- **The action from its families**: the automorphic family over the sources of `S` is a
coCartesian fibration over the operations, and the colours of its values are values. -/
theorem isCoCartesianFibration_of_families :
    pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S ≫ representationFamily.proj X BG =
        (pullback.fst (globalAutomorphicFamily.keepColours χ hχ) S ≫
          globalAutomorphicFamily.proj χ hχ) ≫ nerveMap HeckeActionOperad.algebraPart ∧
      IsCoCartesianFibration (pullback.fst (globalAutomorphicFamily.keepColours χ hχ) S ≫
        globalAutomorphicFamily.proj χ hχ) ∧
      ∀ e, IsCoCartesianEdge (pullback.fst (globalAutomorphicFamily.keepColours χ hχ) S ≫
          globalAutomorphicFamily.proj χ hχ) e →
        IsLocallyCoCartesianEdge (representationFamily.proj X BG)
          ((pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S).app _ e) := by
  obtain ⟨hSq, hSe, -⟩ := hS
  have hS' : ∀ e, IsCoCartesianEdge (representationFamily.proj X BG) e →
      IsLocallyCoCartesianEdge (automorphicFamily.proj k H X) (S.app _ e) := fun e he =>
    hSe e ((isCoCartesianEdge_iff_isLocallyCoCartesianEdge hR e).1 he)
  refine ⟨?_, isCoCartesianFibration_colourPullback
      (globalAutomorphicFamily.keepColours_proj χ hχ) hSq hA hB hR hK hS' hiso,
    isLocallyCoCartesianEdge_colour (globalAutomorphicFamily.keepColours_proj χ hχ) hSq hA hB hR
      hK hS' hiso⟩
  rw [← hSq, ← Category.assoc, ← pullback.condition, Category.assoc,
    globalAutomorphicFamily.keepColours_proj]
  exact (Category.assoc _ _ _).symm

end LanglandsSpectral
