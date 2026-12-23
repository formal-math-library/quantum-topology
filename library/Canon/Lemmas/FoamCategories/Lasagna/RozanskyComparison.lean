/-
The homology of a drawn link is the Khovanov–Rozansky homology of its code.
-/
import Canon.Lemmas.FoamCategories.Lasagna.DrawingCode.Code
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComparisonPieces
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceBraidlikeForms
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceOfMoves
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelPair
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdWord

/-!
# Foams and matrix factorizations compute one homology of drawn links

Over the rational numbers the homology of a drawn link that is defined by foams is, in every
bidegree, the homology that Khovanov and Rozansky define by matrix factorizations from a code of the
link, without mirror and with the same degrees.

* `Supplements.exists_specialHomology_equiv_linkHomology`: the comparison.
-/

open GlFoam FoamCat Diagram
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

-- With these imports `EuclideanSpace` would otherwise find another chart than the links do.
attribute [local instance 2000] chartedSpaceSelf

namespace Supplements

/-- The homotopy type of the complex of an uncoloured diagram is an invariant of the link. -/
theorem gradedHomotopyEquivalent_of_isDiagramOf {N n : ℕ} (hN : 2 ≤ N)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (D D' : DrawnDiagram) (P P' : PD) (o : P.Orientation) (o' : P'.Orientation)
    (hD : ∀ e, D.colour e = 1) (hD' : ∀ e, D'.colour e = 1) (hP : D.IsCodedBy P o)
    (hP' : D'.IsCodedBy P' o') (hL : P.IsDiagramOf o L) (hL' : P'.IsDiagramOf o' L) :
    DrawnDiagram.GradedHomotopyEquivalent N ℤ D D' :=
  have hcode := fun (D D' : DrawnDiagram) (P P' : PD) (o : P.Orientation) (o' : P'.Orientation)
    hD hD' hP hP' hi => gradedHomotopyEquivalent_of_isoCarrying N (D := D) (D' := D') (P := P)
      (P' := P') (o := o) (o' := o') hD hD' hP hP' hi
  (invariant_of_isDiagramOf hcode (fun _ _ _ _ _ _ _ hD hD' hP hP' hm =>
    gradedHomotopyEquivalent_of_forms hcode (fun _ hτ => gradedHomotopyEquivalent_of_basicForm hN
      (fun _ hDp _ _ b _ _ hga hlo hup => (b.isBraidWord hga).hasMatchedCubes hDp N
        (DrawnDiagram.isPositive_three hlo hup)) hτ) hD hD' hP hP' hm) hD hD' hP hP' hL hL' ℤ).1

/-- **Foams and matrix factorizations compute one homology:** every drawn link has an oriented
code, read off the diagram and a diagram of the link, whose Khovanov–Rozansky homology is the
rational homology of the drawn link in every bidegree. -/
theorem exists_specialHomology_equiv_linkHomology {N : ℕ} (hN : 1 ≤ N) (X : DrawnLink) :
    ∃ (P : PD) (o : P.Orientation), P.IsDiagramOf o X.link ∧ X.diagram.IsCodedBy P o ∧
      ∀ i j : ℤ, Nonempty (X.diagram.specialHomology N ℤ ℚ i j ≃ₗ[ℚ]
        KhovanovRozansky.linkHomology N P o i j) := by
  obtain ⟨P, o, hP, hc⟩ := DrawingCode.exists_code X
  exact ⟨P, o, hP, hc, (nonempty_specialHomology_equiv_linkHomology_of_invariance N hN
    (fun h2 {_} => gradedHomotopyEquivalent_of_isDiagramOf h2) X.link P o X.diagram hP
    X.uncoloured hc).2⟩

end Supplements
