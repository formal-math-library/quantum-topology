/-
From invariance under one move to invariance of the homology of a link.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.GradedHomotopyComplex
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodedRealisation
import Canon.LinkPoly.FoamEvaluation.Coded
import Canon.Diagram.Presents
import Canon.Lemmas.Diagram.ThirdMoveForms
import Canon.Lemmas.Reidemeister.Assembly

/-!
# From moves to links

By Reidemeister's theorem two codes of diagrams of one link are joined by moves, and every code
on the way is that of an uncoloured drawn diagram.  So a homotopy equivalence for every move,
together with one for two diagrams with isomorphic codes, gives
isomorphic homology for all uncoloured diagrams of one oriented link.

Every oriented third move is a composite of second moves and of the one with three positive
crossings, so only that form is needed.

* `GlFoam.gradedHomotopyEquivalent_of_equivalentWithin`: the equivalence along a chain of moves.
* `GlFoam.gradedHomotopyEquivalent_of_forms`: every move from the curls, the bigons and one form
  of the third move.
* `GlFoam.gradedHomotopyEquivalent_of_isDiagramOf`: the equivalence for two diagrams of a link.
* `GlFoam.invariant_of_isDiagramOf`: with it both equivalences and the homologies.
-/

open Diagram
open scoped Manifold ContDiff

namespace GlFoam

variable {N : ℕ} {k : Type} [CommRing k]
  (hcode : ∀ (D D' : DrawnDiagram) (P P' : PD) (o : P.Orientation) (o' : P'.Orientation),
    (∀ e, D.colour e = 1) → (∀ e, D'.colour e = 1) → D.IsCodedBy P o → D'.IsCodedBy P' o' →
      PD.IsoCarrying P P' o.out o'.out → DrawnDiagram.GradedHomotopyEquivalent N k D D')

section Within

include hcode

/-- Diagrams whose codes are joined by moves of the forms in `S` are homotopy equivalent when
isomorphic codes and the moves of these forms give equivalences. -/
theorem gradedHomotopyEquivalent_of_equivalentWithin
    {S : Set (Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool)}
    (hstep : ∀ τ ∈ S, ∀ (D D' : DrawnDiagram) (P P' : PD) (o : P.Orientation)
      (o' : P'.Orientation), (∀ e, D.colour e = 1) → (∀ e, D'.colour e = 1) →
        D.IsCodedBy P o → D'.IsCodedBy P' o' → PD.IsOrientedReidemeisterMove τ ⟨P, o⟩ ⟨P', o'⟩ →
          DrawnDiagram.GradedHomotopyEquivalent N k D D')
    {D D' : DrawnDiagram} {X Y : Σ Q : PD, Q.Orientation}
    (h : PD.OrientedReidemeisterEquivalent S X Y) (hD : ∀ e, D.colour e = 1)
    (hD' : ∀ e, D'.colour e = 1) (hP : D.IsCodedBy X.1 X.2) (hP' : D'.IsCodedBy Y.1 Y.2) :
    DrawnDiagram.GradedHomotopyEquivalent N k D D' := by
  suffices hh : ∀ E : DrawnDiagram, (∀ e, E.colour e = 1) → E.IsCodedBy Y.1 Y.2 →
      DrawnDiagram.GradedHomotopyEquivalent N k D E from hh D' hD' hP'
  clear hP'
  induction h with
  | refl =>
    intro E hE hPE
    exact hcode D E _ _ _ _ hD hE hP hPE (PD.IsoCarrying.refl _ _)
  | @tail Y Z _ hYZ ih =>
    intro E hE hPE
    obtain ⟨M, hM, hPM⟩ := exists_drawnDiagram_isCodedBy Y.1 Y.2
    refine (ih M hM hPM).trans ?_
    rcases hYZ with h | ⟨τ, hτ, h⟩
    · exact hcode M E Y.1 Z.1 Y.2 Z.2 hM hE hPM hPE h
    · exact hstep τ hτ M E Y.1 Z.1 Y.2 Z.2 hM hE hPM hPE h

/-- Two diagrams that differ by a move are homotopy equivalent when isomorphic codes, the curls,
the bigons and the third move with three positive crossings give equivalences. -/
theorem gradedHomotopyEquivalent_of_forms
    (hform : ∀ τ ∈ Set.range Sum.inl ∪ PD.braidlikeForms, ∀ (D D' : DrawnDiagram) (P P' : PD)
      (o : P.Orientation) (o' : P'.Orientation), (∀ e, D.colour e = 1) → (∀ e, D'.colour e = 1) →
        D.IsCodedBy P o → D'.IsCodedBy P' o' → PD.IsOrientedMove τ ⟨P, o⟩ ⟨P', o'⟩ →
          PD.LoopsAmong ⟨P', o'⟩ ⟨P, o⟩ → DrawnDiagram.GradedHomotopyEquivalent N k D D')
    {D D' : DrawnDiagram} {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}
    {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool}
    (hD : ∀ e, D.colour e = 1) (hD' : ∀ e, D'.colour e = 1) (hP : D.IsCodedBy P o)
    (hP' : D'.IsCodedBy P' o') (hm : PD.IsOrientedReidemeisterMove τ ⟨P, o⟩ ⟨P', o'⟩) :
    DrawnDiagram.GradedHomotopyEquivalent N k D D' := by
  have hstep : ∀ τ ∈ Set.range Sum.inl ∪ PD.braidlikeForms, ∀ (D D' : DrawnDiagram) (P P' : PD)
      (o : P.Orientation) (o' : P'.Orientation), (∀ e, D.colour e = 1) → (∀ e, D'.colour e = 1) →
        D.IsCodedBy P o → D'.IsCodedBy P' o' → PD.IsOrientedReidemeisterMove τ ⟨P, o⟩ ⟨P', o'⟩ →
          DrawnDiagram.GradedHomotopyEquivalent N k D D' := by
    rintro τ hτ D D' P P' o o' hD hD' hP hP' (⟨hm, hl⟩ | ⟨hm, hl⟩)
    · exact hform τ hτ D D' P P' o o' hD hD' hP hP' hm hl
    · exact (hform τ hτ D' D P' P o' o hD' hD hP' hP hm hl).symm
  rcases τ with τ | τ | τ
  · exact hstep _ (.inl ⟨τ, rfl⟩) D D' P P' o o' hD hD' hP hP' hm
  · exact hstep _ (.inr (.inr ⟨τ, rfl⟩)) D D' P P' o o' hD hD' hP hP' hm
  · exact gradedHomotopyEquivalent_of_equivalentWithin hcode
      (fun σ hσ => hstep σ (.inr hσ)) hm.orientedReidemeisterEquivalent_braidlike hD hD' hP hP'

end Within

variable
  (hmove : ∀ (D D' : DrawnDiagram) (P P' : PD) (o : P.Orientation) (o' : P'.Orientation)
    (τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool),
    (∀ e, D.colour e = 1) → (∀ e, D'.colour e = 1) → D.IsCodedBy P o → D'.IsCodedBy P' o' →
      PD.IsOrientedReidemeisterMove τ ⟨P, o⟩ ⟨P', o'⟩ →
        DrawnDiagram.GradedHomotopyEquivalent N k D D')
  {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {D D' : DrawnDiagram} {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}
  (hD : ∀ e, D.colour e = 1) (hD' : ∀ e, D'.colour e = 1) (hP : D.IsCodedBy P o)
  (hP' : D'.IsCodedBy P' o') (hL : P.IsDiagramOf o L) (hL' : P'.IsDiagramOf o' L)

include hcode hmove hD hD' hP hP' hL hL'

/-- Two uncoloured diagrams of one link are homotopy equivalent when isomorphic codes
and moves give equivalences. -/
theorem gradedHomotopyEquivalent_of_isDiagramOf :
    DrawnDiagram.GradedHomotopyEquivalent N k D D' := by
  exact gradedHomotopyEquivalent_of_equivalentWithin hcode
    (fun τ _ D D' P P' o o' hD hD' hP hP' h => hmove D D' P P' o o' τ hD hD' hP hP' h)
    (hL.orientedReidemeisterEquivalent hL') hD hD' hP hP'

/-- Two uncoloured diagrams of one link have complexes that are homotopy equivalent keeping the
degrees, before and after setting the variables to zero, and isomorphic homology in every
bidegree, when every move gives an equivalence and so does every renumbering of a code. -/
theorem invariant_of_isDiagramOf (A : Type) [CommRing A] [Algebra k A] :
    DrawnDiagram.GradedHomotopyEquivalent N k D D' ∧
      DrawnDiagram.SpecialHomotopyEquivalent N k A D D' ∧
      ∀ i j : ℤ, Nonempty (D.foamHomology N k i j ≃ₗ[k] D'.foamHomology N k i j) ∧
        Nonempty (D.specialHomology N k A i j ≃ₗ[A] D'.specialHomology N k A i j) :=
  have h := gradedHomotopyEquivalent_of_isDiagramOf hcode hmove hD hD' hP hP' hL hL'
  ⟨h, h.special A, fun i j =>
    ⟨h.nonempty_foamHomology_equiv i j, h.nonempty_specialHomology_equiv A i j⟩⟩

end GlFoam
