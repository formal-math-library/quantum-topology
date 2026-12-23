/-
The laws of the canonical grading of instanton homology.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Function
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Proofs.ProductBetti
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Proofs.TwistedPolynomial
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Proofs.TwistedProducts

/-!
# The laws of the canonical grading

The Euler characteristics of products are the last law of the canonical grading modulo two.  It
follows from the others if the top line of each product is odd and one middle coefficient is known.

## Main results

* `InstantonKnot.ValueLaws.canonicalLaws`: all laws.
-/

open scoped LaurentPolynomial Manifold ContDiff
open Set LaurentPolynomial InstantonFloer.Admissible
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

attribute [local instance] Marked.finiteDimensional_homology

/-- The polynomial of a surface only depends on its class. -/
theorem Laws.euler_of_sameClassOn (L : Laws) {A : Marked} {a : FloerData A.orientation A.curve}
    (d : OrientationData a) {ε : a.CriticalClass → ZMod 2} (hε : d.IsParity ε) {θ η : A.Y → ℂ}
    (hθ : IsCircleMap θ) (hη : IsCircleMap η) (h : SameClassOn univ θ η) :
    (L.fibreOperators d hε hθ).euler 1 = (L.fibreOperators d hε hη).euler 1 :=
  GradedOperators.euler_congr rfl fun i => by
    rw [summand_fibreOperators, summand_fibreOperators,
      (L.isAdditive_mu d).eq_of_sameClassOn hθ hη h]

/-- **The laws of the canonical grading** follow from those without products, if the top lines of
twisted products are odd, and from one product of genus two. -/
theorem ValueLaws.canonicalLaws (V : ValueLaws) (G : GradingLaws)
    (htop : ∀ {A : Marked} {g : ℕ}, 0 < g → A.IsTwistedProduct g →
      ∀ {a : FloerData A.orientation A.curve} (d : OrientationData a)
        {ε : a.CriticalClass → ZMod 2}, GaugeAnalysis.IsCanonicalParity d ε →
          topEigenspace (d.muOfMap A.surface) d.muPoint g ≤ d.degreePart ε 1)
    (hmid : ∃ (A : Marked) (a : FloerData A.orientation A.curve) (d : OrientationData a)
      (ε : a.CriticalClass → ZMod 2), A.IsTwistedProduct 2 ∧ GaugeAnalysis.IsCanonicalParity d ε ∧
        gradedDifference (jointEigenspace (d.muOfMap A.surface) d.muPoint 0 2)
            (d.degreePart ε) = 2) :
    CanonicalLaws V.laws where
  __ := G
  euler_of_isProduct {A} hA a d ε hc hε := by
    obtain ⟨hS, g, θ, hθ, hT, h⟩ := hA.exists_isTwistedProduct
    obtain ⟨hg, hb⟩ := hT.betti_eq
    have hb' : A.betti = 2 * g + 1 := hb
    rw [V.laws.euler_operators d hε hS, show (A.betti - 3) / 2 = g - 1 by omega]
    refine .trans ?_ (V.euler_of_isTwistedProduct G htop hmid hg hT d hε hc)
    obtain h | h := h
    · exact V.laws.euler_of_sameClassOn d hε _ hθ.toIsCircleMap h
    · rw [← V.laws.euler_mul d hε A.isCircleMap_grading ⟨A.isCircleMap_surface, .inr hS⟩]
      exact V.laws.euler_of_sameClassOn d hε _ hθ.toIsCircleMap h

end FurtherProofs.InstantonKnot
