import Canon.Jacobi.Stack
import Canon.Lemmas.Jacobi.TwoChords

/-!
# Closures of two struts on three strands

* `Published3.CloseStrands.of_join_twoStruts`: in the order of the numbers of the strands the struts
  become two crossing chords.
* `Published3.CloseStrands.of_join_twoStruts_reverse`: in the opposite order they become two chords
  side by side.
-/

namespace Published3.CloseStrands

open Jacobi Jacobi.TangleDiagram Jacobi.SmallDiagram Jacobi.TangleSpace

variable (k : Type*) [CommRing k]

/-- The closure of two struts on three strands, in the order of the numbers of the strands. -/
theorem of_join_twoStruts (h : IsCutting fun _ : Unit => [(0 : Fin 3), 1, 2]) :
    of k (fun _ : Unit => SiteKind.circle) (twoStruts.join (fun _ => [0, 1, 2]) h) =
      of k _ crossedChords :=
  (of_iso (Iso.of_same rfl (fun _ => rfl) _ _ _ _ _ _ _ _)).symm

/-- The closure of two struts on three strands, in the order opposite to the numbers of the
strands. -/
theorem of_join_twoStruts_reverse (h : IsCutting fun _ : Unit => [(2 : Fin 3), 1, 0]) :
    of k (fun _ : Unit => SiteKind.circle) (twoStruts.join (fun _ => [2, 1, 0]) h) =
      of k _ parallelChords := by
  have hg : ∀ x : Fin 4, (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) x =
      (perm4 1 2 0 3 2 0 1 3 : Equiv.Perm (Fin 4)) ((Equiv.swap 0 2 * Equiv.swap 1 3 :
        Equiv.Perm (Fin 4)) ((perm4 1 2 0 3 2 0 1 3).symm x)) := by decide
  refine (of_iso (show Iso (fun _ : Unit => SiteKind.circle) (twoStruts.join (fun _ => [2, 1, 0]) h)
    parallelChords from ⟨Equiv.refl Empty, perm4 1 2 0 3 2 0 1 3, Diagram.ext fun x => ?_,
      fun _ => ?_⟩)).symm
  · rcases x with ⟨v, _⟩ | x
    · exact v.elim
    · exact congrArg Sum.inr (hg x)
  · exact (by decide : List.IsRotated [0, 1, 2, 3] ([3, 2, 0, 1].map
      (perm4 1 2 0 3 2 0 1 3 : Equiv.Perm (Fin 4))))

end Published3.CloseStrands
