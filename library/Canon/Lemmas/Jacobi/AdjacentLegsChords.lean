import Canon.Lemmas.Jacobi.AdjacentLegs
import Canon.Lemmas.Jacobi.TwoChords

/-!
# Exchanging neighbouring ends of two chords on a circle

The diagram of two chords side by side on a circle, with its four ends at the places
`0, 1, 2, 3`: exchanging the ends at the places `1` and `2` gives two crossing chords, exchanging
the two ends of the first chord changes nothing, and the two orders in which both exchanges can
be made give two nested chords, which on the circle are two chords side by side, and two
crossing chords.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram SmallDiagram

variable {k : Type*} [CommRing k]

/-- On a circle, a diagram with two chords whose legs are renamed by `g` is the chord diagram
`chords τ` as soon as a bijection `h` of the legs carries the chords to the chords of `τ` and the
renamed list of legs to a rotation of the standard list. -/
theorem of_permLegs_chords (σ τ : Equiv.Perm (Fin 4)) (hσ : ∀ l, σ (σ l) = l)
    (hσ' : ∀ l, σ l ≠ l) (hτ : ∀ l, τ (τ l) = l) (hτ' : ∀ l, τ l ≠ l)
    (g h : Equiv.Perm (Fin 4)) (hh : ∀ x, τ (h x) = h (σ x))
    (hr : List.IsRotated [0, 1, 2, 3] (([0, 1, 2, 3].map g).map h)) :
    of k (fun _ : Unit => SiteKind.circle) ((chords σ hσ hσ').permLegs g) =
      of k _ (chords τ hτ hτ') := by
  refine (of_iso (show Iso (fun _ : Unit => SiteKind.circle)
    ((chords σ hσ hσ').permLegs g) (chords τ hτ hτ') from
      ⟨Equiv.refl Empty, h, ?_, fun s => hr⟩)).symm
  refine Diagram.ext fun x => ?_
  rcases x with ⟨v, _⟩ | x
  · exact v.elim
  · have h' : ∀ y : Fin 4, τ y = h (σ (h.symm y)) := fun y => by
      have h'' := hh (h.symm y)
      rwa [Equiv.apply_symm_apply] at h''
    exact congrArg Sum.inr (h' x)

/-- Two chords have four ends. -/
theorem numLegs_parallelChords : parallelChords.numLegs () = 3 + 1 :=
  rfl

/-- A chord has two ends. -/
theorem numLegs_strut : strut.numLegs () = 1 + 1 :=
  rfl

/-- Two chords side by side with the ends at the places `1` and `2` exchanged are two crossing
chords. -/
theorem of_swapAt_one_parallelChords :
    of k (fun _ : Unit => SiteKind.circle) (parallelChords.swapAt 1) =
      of k _ crossedChords := by
  rw [swapAt_of_lt parallelChords (by decide : 1 + 1 < ([0, 1, 2, 3] : List (Fin 4)).length)]
  exact of_permLegs_chords _ _ _ _ _ _ (Equiv.swap (1 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 2)
    (by decide) ⟨0, by decide⟩

/-- Two chords side by side with the two ends of the first chord exchanged are two chords side
by side. -/
theorem of_swapAt_zero_parallelChords :
    of k (fun _ : Unit => SiteKind.circle) (parallelChords.swapAt 0) =
      of k _ parallelChords := by
  rw [swapAt_of_lt parallelChords (by decide : 0 + 1 < ([0, 1, 2, 3] : List (Fin 4)).length)]
  exact of_permLegs_chords _ _ _ _ _ _ (Equiv.swap (0 : Fin 4) 1) (Equiv.swap (0 : Fin 4) 1)
    (by decide) ⟨0, by decide⟩

/-- Two chords side by side, with the ends at the places `1` and `2` exchanged and then the ends
at the places `0` and `1`, are two nested chords: on the circle, two chords side by side. -/
theorem of_actWord_zero_one_parallelChords :
    of k (fun _ : Unit => SiteKind.circle) (parallelChords.actWord [0, 1]) =
      of k _ parallelChords := by
  rw [actWord_eq_permLegs]
  exact of_permLegs_chords _ _ _ _ _ _ (parallelChords.legPerm [0, 1])
    (Equiv.swap (2 : Fin 4) 3) (by decide) ⟨3, by decide⟩

/-- Two chords side by side, with the two ends of the first chord exchanged and then the ends at
the places `1` and `2`, are two crossing chords. -/
theorem of_actWord_one_zero_parallelChords :
    of k (fun _ : Unit => SiteKind.circle) (parallelChords.actWord [1, 0]) =
      of k _ crossedChords := by
  rw [actWord_eq_permLegs]
  exact of_permLegs_chords _ _ _ _ _ _ (parallelChords.legPerm [1, 0])
    (perm4 2 0 1 3 1 2 0 3) (by decide) ⟨0, by decide⟩

end TangleSpace

end Jacobi

end
