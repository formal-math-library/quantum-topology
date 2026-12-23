import Canon.Bridge.Proofs.ChordDiagram.Circles
import Canon.Lemmas.Jacobi.OfChordSpace
import Canon.Lemmas.Links3.Proofs.Jacobi.ClosedDiagram
import Canon.Other.Proofs.FiniteType.Jacobi.ChordInclusion

/-!
# Chord diagrams as closed Jacobi diagrams, twice

The proofs about finite type invariants read the chord diagrams with `n` chords on a skeleton as
Jacobi diagrams. On a circle this is the official map `Jacobi.ofChordSpace` from the chord diagrams
to the closed Jacobi diagrams.

## Main results

* `Published3.Links.Jacobi.closedEquiv_toClosedJacobiSpace`
-/

noncomputable section

open Canon.FiniteType (Skeleton ChordWord FramedChordSpace)
open ChordDiagram (otherWords isCode_otherWords)
open Jacobi (TangleDiagram TangleSpace SiteKind chordTangle count_eq_two_of_isCode chordPartner
  chordPartner_spec)

namespace Published3.Links.Jacobi

variable {n : ℕ}

/-- The Jacobi diagram of a chord word on a circle is the official closed diagram of the word. -/
theorem iso_closedDiagram (w : ChordWord Skeleton.circle (Fin n)) :
    TangleDiagram.Iso (fun _ : Unit => SiteKind.circle)
      (chordTangle (otherWords w 0) (count_eq_two_of_isCode (isCode_otherWords w)))
      (closedDiagram w.toJacobiDiagram w.hasNoClosedComponent_toJacobiDiagram) := by
  have hlen : (otherWords w 0).length = w.toJacobiDiagram.numPoints (.inl 0) := List.length_map _
  let g : Fin (otherWords w 0).length ≃ Univalent w.toJacobiDiagram :=
    .ofBijective (fun p => .inl ⟨.inl 0, p.cast hlen⟩) ⟨fun p q h => by simpa using h, by
      rintro (⟨c | c, p⟩ | j)
      · obtain rfl := Subsingleton.elim c 0
        exact ⟨p.cast hlen.symm, rfl⟩
      · exact c.elim0
      · exact j.elim0⟩
  have hg : (List.finRange (w.toJacobiDiagram.numPoints (.inl 0))).map
      (fun p => (.inl ⟨.inl 0, p⟩ : Univalent w.toJacobiDiagram)) =
      (List.finRange (otherWords w 0).length).map g :=
    List.ext_getElem (by simp [hlen]) fun i h h' => by
      rw [List.getElem_map, List.getElem_map, List.getElem_finRange, List.getElem_finRange]
      rfl
  refine .of_pair (.refl (Fin 0)) g ?_ fun _ => .of_eq _ hg
  rintro (⟨v, _⟩ | i)
  · exact v.elim0
  · obtain ⟨h₁, h₂⟩ :=
      (chordPartner_spec (count_eq_two_of_isCode (isCode_otherWords w)) i _).1 rfl
    refine congrArg (Sum.inr ∘ Sum.inl) ((w.existsUnique_pointName_eq _).unique
      (w.otherPoint_spec _) ⟨fun h => h₁ (g.injective (congrArg Sum.inl h)), Fin.val_injective ?_⟩)
    have h (p : Fin (otherWords w 0).length) :
        (w.pointName ⟨.inl 0, p.cast hlen⟩ : ℕ) = (otherWords w 0).get p :=
      (List.getElem_map ..).symm
    exact (h _).trans (h₂.trans (h _).symm)

variable (R : Type*) [CommRing R]

/-- **Chord diagrams as closed Jacobi diagrams.** On a circle the map from chord diagrams to Jacobi
diagrams is the official one, the spaces being identified diagram by diagram. -/
theorem closedEquiv_toClosedJacobiSpace (x : FramedChordSpace R Skeleton.circle n) :
    closedEquiv R (FramedChordSpace.toClosedJacobiSpace R x) =
      _root_.Jacobi.ofChordSpace R (ChordDiagram.Space.ofFramed 1 n R x) := by
  suffices h : (closedEquiv R).toLinearMap ∘ₗ FramedChordSpace.toClosedJacobiSpace R =
      _root_.Jacobi.ofChordSpace R ∘ₗ ChordDiagram.Space.ofFramed 1 n R from
    LinearMap.congr_fun h x
  refine FramedChordSpace.linearMap_ext fun D => ?_
  obtain ⟨w, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ChordDiagram.Space.ofFramed_ofDiagram,
    ChordDiagram.OnCircles.ofOther_mk, _root_.Jacobi.ofChordSpace_of_mk,
    ← TangleSpace.of_iso (iso_closedDiagram w)]
  exact (congrArg (closedEquiv R) (FramedChordSpace.lift_ofDiagram _ _ _)).trans (closedEquiv_mk _)

end Published3.Links.Jacobi
