import Canon.Lemmas.LanglandsTheory.Hecke.Unit.FromOneLabel
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.UnitSection
import Canon.Lemmas.LanglandsTheory.Tori.SatakeSourceFibration

/-!
# The unit clause for the sources of a map of colours

For the automorphic family with representations as colours the structure sheaves are a section of
the colours with coCartesian edges, so the unit clause follows from its case of one label, the
detection of objects by colours and forgetting, and the identification of trivial representations
with structure sheaves.

## Main results

* `LanglandsTheory.isUnitalAt_satakeFamily_of_oneLabel`.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial InfinityCat DerivedGeometry
  LanglandsStatement LanglandsStatement.HeckeActionOperad ClassicalLanglands LanglandsSpectral

noncomputable section

namespace LanglandsTheory

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  (hχ : IsDetRatio χ) {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)

include hS in
/-- The colours of the sources lie over forgetting the module and the scalars. -/
theorem satakeFamily_colours_proj :
    (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) ≫ representationFamily.proj X BG =
      satakeFamily.proj hχ S ≫ nerveMap algebraPart := by
  rw [← hS.choose, ← Category.assoc, ← pullback.condition, Category.assoc, Category.assoc]
  rfl

variable (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))

include hS hG hL hA in
/-- **The unit clause of the sources from one label.** -/
theorem isUnitalAt_satakeFamily_of_oneLabel {U : ℕ → (representationFamily X BG) _⦋0⦌ → Prop}
    (hU : ∀ n v, U n v →
      ∃ v' : (colourFibre (representationFamily.proj X BG) (heckeObject n)) _⦋0⦌, v'.1 = v ∧
        AreNaturallyEquivalent (SSet.const v' : Δ[0] ⟶ _)
          (SSet.const (sectionColour (unitRepresentations X BG) (unitRepresentations_proj X BG)
            (heckeObject n))))
    (hdet : ∀ n, DetectsBy (satakeFamily_colours_proj hχ hS) (forgetHecke.{u + 1} n))
    (hdet' : ∀ n, DetectsBy (satakeFamily_colours_proj hχ hS) (forgetLater.{u + 1} 0 n))
    (hlift : ∀ n, LiftsAlong (satakeFamily_colours_proj hχ hS)
      (forgetFirst 0 n ≫ forgetHecke.{u + 1} n))
    (hone : ActsAsProjection (satakeFamily_colours_proj hχ hS) 0
      (sectionColour (unitRepresentations X BG) (unitRepresentations_proj X BG) (heckeObject 0))) :
    IsUnitalAt (satakeFamily.proj hχ S)
      (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) U :=
  isUnitalAt_of_actsAsProjection (isCoCartesianFibration_satakeFamily hχ hS hG hL hA)
    (isCoCartesianFibration_representationFamily X BG)
    (fun e he => (isCoCartesianEdge_iff_isLocallyCoCartesianEdge
      (isCoCartesianFibration_representationFamily X BG) _).2
        (isLocallyCoCartesianEdge_satakeFamily_colour hχ hS hG hL hA e he))
    (unitRepresentations X BG) (unitRepresentations_proj X BG)
    (isCoCartesianEdge_unitRepresentations X BG) hU hdet hdet' hlift hone

end LanglandsTheory

end
