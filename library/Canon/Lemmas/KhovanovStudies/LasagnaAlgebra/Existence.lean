/-
The lasagna algebra of foam homology from a product of separated links.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaAlgebra.Readings
import Canon.Lemmas.FloerLinks.LasagnaMachine.Ball.Product

/-!
# The lasagna algebra of foam homology

A product of separated links on the mirrored theory of foam homology, adding both degrees, gives
a lasagna algebra.  It is that of foam homology once straight split diagrams send two classes to
their split product.

## Main results

* `KhovanovStudies.LasagnaAlgebra.exists_isFoamKhRAlgebra_of_splitProduct`
-/

open FoamCat Knot Lasagna Lasagna.GlTwo FloerLinks FloerLinks.Ball
open FurtherProofs.LasagnaAlgebra
open scoped Manifold ContDiff

noncomputable section

namespace KhovanovStudies.LasagnaAlgebra

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- A product on the mirrored theory that adds degrees and is read as the split product on
straight split diagrams gives a lasagna algebra of foam homology. -/
theorem exists_isFoamKhRAlgebra_of_splitProduct {N : ℕ} {k : Type} [Field k]
    (hM : Ball.HasLinkMaps N k) (hN : 2 ≤ N) (hblind : ∀ n, SphereBlind (linkFunctor hM n))
    (hturn : ∀ n, ForgetsTurns (linkFunctor hM n)) (hO : Ball.HasOneMovieMap N k)
    (hD : Ball.HasMovieDegree N k)
    (P : LasagnaMachine.SplitProduct (mirrorTheory hM hN hblind hturn))
    (hP : (mirrorGrading hM hN hblind hturn).AddsSplitDegrees P)
    (hside : ∀ (X Y Z : DrawnLink) (L : Bool → SphereLink) (T : SphereLink)
      (hX : IsVerticalLink (L false) X.link) (hY : IsVerticalLink (L true) Y.link)
      (hZ : IsVerticalLink T Z.link) (E : Lasagna.Diagram L T),
      IsSplitUnion X Y Z → IsStraightSplit E →
      ∀ {a : Bool → ℤ} {m : ℤ} (e : ∑ b, a b = m)
        (v : ∀ b, (Grading.sphereTheory (mirrorTheory hM hN hblind hturn)).space
          (mirrorRound (L b)) (a b))
        (z : KhR N k Z.diagram),
        IsSplitProduct N k
          (readAt hM hN hblind hturn (Grading.sphereTheory _) X hX _ (v false))
          (readAt hM hN hblind hturn (Grading.sphereTheory _) Y hY _ (v true)) z →
          readAt hM hN hblind hturn (Grading.sphereTheory _) Z hZ m
            (LasagnaMachine.standardValue E (Grading.sphereTheory (mirrorTheory hM hN hblind hturn))
              (LasagnaMachine.SphereTheory.ballProduct
                (Grading.sphereTheory (mirrorTheory hM hN hblind hturn)) P)
              e v) = z) :
    ∃ A : Lasagna.Theory.{0} k N, IsFoamKhRAlgebra A :=
  ⟨_, isFoamKhRAlgebra_of_readAt hM hN hblind hturn hO hD
    ((mirrorGrading hM hN hblind hturn).addsDegrees_ballProduct hP) hside⟩

end KhovanovStudies.LasagnaAlgebra

end
