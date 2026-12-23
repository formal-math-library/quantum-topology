import Canon.Lemmas.FiniteTypeFoundations.QTangle.HeightOrder
import Canon.Lemmas.Links2.Proofs.Jacobi.Sites
import Canon.Lemmas.Links2.Proofs.StrandChord.Words
import Canon.Other.Proofs.FiniteType.Jacobi.ChordInclusion
import Canon.Published2.ChordsAsJacobi

/-!
# Chord diagrams as Jacobi diagrams

The proofs write a chord diagram on circles and intervals by words, which name the chords along each
component, and read it as a numbered Jacobi diagram without trivalent vertices. This is the official
Jacobi diagram of the chord diagram of these words, and the classes of the two agree.

## Main statements

* `Published2.Links.Jacobi.diagram_ofWords`: the Jacobi diagrams of a chord diagram.
* `Published2.Links.Jacobi.spaceEquiv_toClosedJacobiSpace`: their classes.
-/

noncomputable section

open Jacobi Canon.FiniteType Canon.FiniteType.JacobiDiagram StrandChord
open Published2.Links.StrandWords

namespace Published2.Links.Jacobi

variable {X : Skeleton} {n : ℕ}

/-- The sites of a diagram without free legs are the components of its skeleton. -/
def skeletonSites (X : Skeleton) : X.Component ≃ X.Component ⊕ Empty :=
  (Equiv.sumEmpty X.Component Empty).symm

/-- The end points of the chords of a diagram given by words are the places of the words. -/
def chordEnds (w : ChordWord X (Fin n)) : {z // z ∈ Raw.points (ofWords w.word).chords} ≃
    Σ x, Fin (w.word x).length where
  toFun z := ⟨z.1.1, z.1.2, (mem_points_places w.count_eq_two).1
    (chords_ofWords w.count_eq_two ▸ z.2)⟩
  invFun q := ⟨(q.1, q.2), chords_ofWords w.count_eq_two ▸
    (mem_points_places w.count_eq_two).2 q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The other end of a chord is the other place with the same letter. -/
theorem chordEnds_partner (w : ChordWord X (Fin n))
    (z : {z // z ∈ Raw.points (ofWords w.word).chords}) :
    chordEnds w (FiniteTypeFoundations.partner z) = w.otherPoint (chordEnds w z) := by
  have h := FiniteTypeFoundations.mk_partner_mem z
  obtain ⟨hne, a, ha, hb⟩ := (mk_mem_chords_ofWords w.count_eq_two).1 h
  refine (w.existsUnique_pointName_eq _).unique ⟨fun e => ?_, ?_⟩ (w.otherPoint_spec _)
  · exact hne (congrArg Subtype.val ((chordEnds w).injective e)).symm
  · exact (List.getElem?_eq_some_iff.1 hb).2.trans (List.getElem?_eq_some_iff.1 ha).2.symm

/-- The ends on a component, from the bottom to the top, are the places of its word. -/
theorem sortByHeight_chordEnds (w : ChordWord X (Fin n)) (x : X.Component) :
    FiniteTypeFoundations.sortByHeight Subtype.val x =
      List.ofFn fun p => (chordEnds w).symm ⟨x, p⟩ := by
  refine FiniteTypeFoundations.eq_of_increasing (key := Subtype.val)
    (FiniteTypeFoundations.pairwise_sortByHeight Subtype.val_injective x)
    (List.pairwise_ofFn.2 fun _ _ h => h) fun z => ?_
  rw [FiniteTypeFoundations.mem_sortByHeight, List.mem_ofFn]
  constructor
  · rintro rfl
    exact ⟨(chordEnds w z).2, (chordEnds w).symm_apply_apply z⟩
  · rintro ⟨p, rfl⟩
    rfl

/-- **A chord diagram given by words, read as a Jacobi diagram** by the proofs, is the official
Jacobi diagram of the chord diagram of these words, for every skeleton of circles and intervals. -/
theorem diagram_ofWords (w : ChordWord X (Fin n)) :
    Nonempty (Matching ((ChordsAsJacobi.diagram (ofWords w.word)).embedSites
      (isPartialInv_equiv (skeletonSites X))) w.toJacobiDiagram) := by
  refine ⟨⟨Equiv.refl (Fin 0), (chordEnds w).trans (Equiv.sumEmpty _ (Fin 0)).symm, ?_, ?_, ?_⟩⟩
  · rintro (⟨v, -⟩ | z)
    · exact v.elim0
    · exact congrArg (Sum.inr ∘ Sum.inl) (chordEnds_partner w z).symm
  · exact fun x => (congrArg (List.map _) (sortByHeight_chordEnds w x)).trans (List.map_ofFn ..)
  · exact fun j => j.elim0

variable (R : Type*) [CommRing R]

/-- **The class of a chord diagram** given by words in the space of Jacobi diagrams of the proofs is
the official class of the chord diagram of these words, for every skeleton of circles and
intervals. -/
theorem spaceEquiv_toClosedJacobiSpace (w : ChordWord X (Fin n)) :
    spaceEquiv R (skeletonSites X) (fun _ => rfl)
        (Canon.FiniteType.ChordDiagram.toClosedJacobiSpace R (.mk w)) =
      ChordsAsJacobi.diagramClass R Sum.isLeft (ofWords w.word) := by
  obtain ⟨m⟩ := diagram_ofWords w
  exact spaceEquiv_mk R _ m w.hasNoClosedComponent_toJacobiDiagram

end Published2.Links.Jacobi
