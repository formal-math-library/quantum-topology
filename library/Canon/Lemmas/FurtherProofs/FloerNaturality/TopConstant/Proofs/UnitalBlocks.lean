/-
All triples of a block are unital.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.TripleProperties
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.SlideTriples

/-!
# The triples of a block

Unital triples are a property of triples of families of circles that holds for circles with a short
step and for circles with a handleslide of them.  So all triples of a block are unital, for all data
and at all regular paths.

## Main results

* `FurtherProofs.FloerNaturality.isTripleProperty_isUnitalTriple`: the property.
* `FurtherProofs.FloerNaturality.IsBlock.hasUnit`: the triples of a block.
-/

open FloerAnalysis FurtherTheory.FloerNaturality FloerTheory.AbsoluteGrading
open FloerAnalysis.Isotopy (withCircles)
open RefinedNotions.SignedNaturality (IsTripleProperty)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {δ : PointedDegree} (hδ : IsMoveDegree δ)
  (hδ' : HasProductDegree δ)

include hδ hδ'

/-- **Unital triples** are a property of triples. -/
theorem isTripleProperty_isUnitalTriple {E : PointedDiagram} (hk : E.k = 1) :
    IsTripleProperty E (IsUnitalTriple δ E) where
  of_range_eq := IsUnitalTriple.of_range_eq hδ
  and_iff h hB := h.isUnitalTriple_and_iff hδ hδ' hB (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  step s p := by
    obtain ⟨Q, G, r, hr, hr1, hQ, hw, hG, h0, h1, hoff⟩ := s.exists_bands
    exact AreUnital.of_withCircles (isUnitalTriple_of_bands hδ hδ'
      (D := withCircles s.lower s.left s.crosses_left) hk
      ⟨s.left.1, s.left.2, s.left.3, s.left.4⟩ ⟨s.right.1, s.right.2, s.right.3, s.right.4⟩
      s.crosses_left s.crosses_right hQ hw hG h0 hr hr1 h1 hoff p.joined)
  slide := exists_isUnitalTriple_of_handleslide hδ hδ' hk

/-- **All triples of a block are unital**, for all data and at all regular paths. -/
theorem IsBlock.hasUnit {N : ℕ} {D : MultiDiagram N} (h : IsBlock D) (Δ : MultiAnalyticData D)
    {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {P Q R : D.PathOn}
    (hP : Δ.IsRegularPath 3 i j hij P) (hQ : Δ.IsRegularPath 3 j l hjl Q)
    (hR : Δ.IsRegularPath 3 i l hil R) : HasUnit (topChains δ) Δ hij hjl hil P Q R :=
  have hF := areFamilies_curve D hij
  (hF.isUnitalTriple_iff hδ hδ' h hij hjl hil hP hQ hR).1
    ((isTripleProperty_isUnitalTriple hδ hδ' h.k_eq).of_isBlock hF h hij hjl hil)

end FurtherProofs.FloerNaturality
