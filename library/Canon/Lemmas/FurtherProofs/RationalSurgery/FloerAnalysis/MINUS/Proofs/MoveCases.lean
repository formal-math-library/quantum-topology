/-
The single moves assembled into the inputs of the chain.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.Handleslide
import Canon.Lemmas.FloerAnalysis.MINUS.Normalisation
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Moves.Isotopy
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.ValidDiagram

/-!
# The five kinds of moves

A move is a diffeomorphism, an isotopy, a handleslide, a stabilisation or a destabilisation.  Each
gives equivalences up to shifts between good paths, and on valid diagrams these give corresponding
complexes.

## Main definitions

* `FloerAnalysis.MinusLaws.CaseInputs`: what the single moves and paths have to give.

## Main results

* `FloerAnalysis.MinusLaws.CaseInputs.areEquivalentForGoodPaths_of_isMove`: one move.
* `FloerAnalysis.MinusLaws.CaseInputs.moveInputs`: the inputs of the chain.
-/

open Set
open scoped Manifold ContDiff
open Metric (sphere)
open HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MinusLaws

open _root_.FloerAnalysis _root_.FloerAnalysis.MinusLaws
open FurtherProofs.RationalSurgery

/-- What the invariance takes from the single moves, for a class `Good` of paths: the inputs of
the isotopies, the hat invariance and the comparisons of slides, diffeomorphisms, stabilisations,
the change of data and path, and the connectedness of diagrams of a knot by moves. -/
structure CaseInputs (Good : ∀ P : DoublyPointed, AnalyticData P.D → P.Path → Prop) : Prop where
  /-- Paths, gradings, biholomorphisms, the interchange and short steps. -/
  isotopy : MinusMoves.IsotopyInputs Good
  /-- Isotopies keep the hat complex. -/
  hatIsotopy : ∀ P Q : DoublyPointed, P.IsValid → Q.IsValid →
    P.D.IsIsotopic {P.z} Q.D {Q.z} → ∀ (A : AnalyticData P.D) (A' : AnalyticData Q.D),
      AreHatEquivalentForGenericPaths A {P.z} A' {Q.z}
  /-- Slides of upper circles have comparisons. -/
  comparison : ∀ (P Q : DoublyPointed) (e : P.D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Q.D.Surface),
    P.IsValid → Q.IsValid → e '' range P.D.w = range Q.D.w → e '' {P.z} = {Q.z} →
    range (fun i => range (e ∘ P.D.lower i)) = range (range ∘ Q.D.lower) →
    IsSmoothHandleslide (range Q.D.w ∪ {Q.z}) (fun i => e ∘ P.D.upper i) Q.D.upper →
    DoublyPointed.HasSlideComparison DoublyPointed.IsValid Good P Q
  /-- Diffeomorphisms keep the minus complex. -/
  diffeomorphism : ∀ P Q : DoublyPointed, P.IsValid → Q.IsValid →
    P.D.AreDiffeomorphic {P.z} Q.D {Q.z} → P.AreEquivalentForGoodPaths Good Q
  /-- Stabilisation keeps the minus complex. -/
  stabilisation : ∀ P Q : DoublyPointed, P.IsValid → Q.IsValid →
    P.D.IsStabilisation {P.z} Q.D {Q.z} → P.AreEquivalentForGoodPaths Good Q
  /-- Change of data and of the path. -/
  refl : ∀ P : DoublyPointed, P.IsValid → P.AreEquivalentForGoodPaths Good P
  /-- Admissible diagrams of a knot are joined by admissible moves. -/
  joined : ∀ K : Knot.Link (𝓡 3) ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
    K.IsNullHomologous →
    ∀ (D D' : PointedDiagram) (z : Fin D.k → D.Surface) (z' : Fin D'.k → D'.Surface),
      D.k = 1 → D'.k = 1 → D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K →
        D'.IsKnotDiagramOf (Manifold.sphereOrientation 3) z' K →
          D.IsAdmissible → D'.IsAdmissible →
            D.AreJoinedByAdmissibleMoves (Set.range z) D' (Set.range z')

namespace CaseInputs

variable {Good : ∀ P : DoublyPointed, AnalyticData P.D → P.Path → Prop} (I : CaseInputs Good)
  {P Q : DoublyPointed}

include I

/-- What the reduction of handleslides takes. -/
theorem slideInputs : DoublyPointed.SlideInputs DoublyPointed.IsValid Good where
  generic := I.isotopy.generic
  gradings := I.isotopy.gradings
  isotopy _ _ hP _ h := MinusMoves.areEquivalentForGoodPaths_of_isIsotopic I.isotopy hP h
  hatIsotopy := I.hatIsotopy
  valid_dual _ hP := DoublyPointed.isValid_dual_iff.2 hP
  dual := I.isotopy.dual
  comparison := I.comparison

/-- **One move** gives equivalent minus complexes for good paths. -/
theorem areEquivalentForGoodPaths_of_isMove (hP : P.IsValid) (hQ : Q.IsValid)
    (h : DoublyPointed.IsMove P Q) : P.AreEquivalentForGoodPaths Good Q := by
  rcases h with h | h | h | h | h
  · exact I.diffeomorphism P Q hP hQ h
  · exact MinusMoves.areEquivalentForGoodPaths_of_isIsotopic I.isotopy hP h
  · exact fun A A' J J' hJ hJ' =>
      I.slideInputs.areRelativelyEquivalent_of_isHandleslide hP hQ h hJ hJ'
  · exact I.stabilisation P Q hP hQ h
  · exact (I.stabilisation Q P hQ hP h).symm

/-- Equivalences for good paths of valid diagrams give corresponding complexes. -/
theorem areCorresponding (hP : P.IsValid) (hQ : Q.IsValid)
    (h : P.AreEquivalentForGoodPaths Good Q) {A : AnalyticData P.D} {A' : AnalyticData Q.D}
    {J : P.Path} {J' : Q.Path} (hJ : Good P A J) (hJ' : Good Q A' J') :
    P.AreCorresponding J Q J' :=
  (h A A' J J' hJ hJ').areCorresponding (I.isotopy.gradings P hP) (I.isotopy.gradings Q hQ)
    hP.mem_offCurves hQ.mem_offCurves

/-- **The inputs of the chain**, given that good paths of diagrams of knots have gradings and
give minus complexes. -/
theorem moveInputs
    (gradings : ∀ P K, IsDoublyPointedDiagramOf P K → ∀ (A : AnalyticData P.D) J, Good P A J →
      ∃ M L, P.IsKnotGrading J M L)
    (complex : ∀ (D : SphereDiagram) (hd : 0 < D.genus + 1 - 1) (z : D.Surface) (K),
      IsDiagramOfKnot D z K →
      ∀ J, Good (DoublyPointed.ofAnalytic D hd z) (AnalyticBridge.data D hd) J →
        IsMinusComplex D z J) :
    MoveInputs DoublyPointed.IsValid Good where
  valid _ _ h := isValid_of_isDoublyPointedDiagramOf h
  keep _ _ hP h := hP.of_isMove h
  generic := I.isotopy.generic
  complex := complex
  gradings := gradings
  refl _ hP _ _ _ _ hJ hJ' := I.areCorresponding hP hP (I.refl _ hP) hJ hJ'
  move _ _ hP hQ h _ _ _ _ hJ hJ' :=
    I.areCorresponding hP hQ (I.areEquivalentForGoodPaths_of_isMove hP hQ h) hJ hJ'
  joined := I.joined

end CaseInputs

end FurtherProofs.RationalSurgery.FloerAnalysis.MinusLaws
