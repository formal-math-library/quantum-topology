import Canon.Lemmas.Jacobi.Symmetrization
import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.Lemmas.Jacobi.SetLegs
import Canon.Lemmas.Jacobi.TangleSpace
import Mathlib.Tactic.Abel

/-!
# The orderings of the legs of the tripod on a circle

The three legs of the tripod have six orderings. Placed on a circle, the three cyclic rotations
of the given order give the tripod, and the three others give the tripod with the cyclic order at
its vertex reversed, which is minus the tripod by the antisymmetry relation: the sum over all
orderings is three times the tripod plus three times its mirror image, and vanishes.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram SmallDiagram

variable {k : Type*} [CommRing k]

/-- The list of the orderings of three points. -/
theorem permutations_three : ([0, 1, 2] : List (Fin 3)).permutations =
    [[0, 1, 2], [1, 0, 2], [2, 1, 0], [1, 2, 0], [2, 0, 1], [0, 2, 1]] := by
  simp [List.permutations, List.permutationsAux_cons, List.permutationsAux_nil,
    List.permutationsAux2]

/-- On a circle, the tripod with its legs in a cyclic rotation of their order is the tripod. -/
theorem of_setLegs_tripod (l : List (Fin 3)) (hl : l.Perm [0, 1, 2] := by decide)
    (hr : l.IsRotated [0, 1, 2] := by decide) :
    of k (fun _ : Unit => SiteKind.circle) (tripod.setLegs () l) = of k _ tripod :=
  of_iso (Iso.setLegs_of_isRotated tripod rfl hl hr)

/-- On a circle, the tripod with its legs in an order that the exchange of the first two legs
carries to a cyclic rotation of their order is the tripod with the first two half-edges at its
vertex exchanged. -/
theorem of_setLegs_tripod_eq_swapSlots (l : List (Fin 3)) (hl : l.Perm [0, 1, 2] := by decide)
    (hr : List.IsRotated [0, 1, 2] (l.map (Equiv.swap (0 : Fin 3) 1)) := by decide) :
    of k (fun _ : Unit => SiteKind.circle) (tripod.setLegs () l) =
      of k _ (tripod.swapSlots () 0 1) := by
  refine (of_iso (show Iso (fun _ : Unit => SiteKind.circle) (tripod.setLegs () l)
    (tripod.swapSlots () 0 1) from
      ⟨Equiv.refl _, (Equiv.swap 0 1 : Equiv.Perm (Fin 3)), ?_, fun s => ?_⟩)).symm
  · refine Diagram.ext fun x => ?_
    rcases x with ⟨v, i⟩ | x
    · fin_cases i <;> rfl
    · fin_cases x <;> rfl
  · have h : (tripod.setLegs () l).legs () = l := setLegs_legs_self tripod hl
    exact (congrArg (fun m : List (Fin 3) =>
      List.IsRotated [0, 1, 2] (m.map (Equiv.swap (0 : Fin 3) 1))) h).mpr hr

/-- The six orderings of the legs of the tripod on a circle: three give the tripod and three
give the tripod with two half-edges at its vertex exchanged. -/
theorem sum_of_setLegs_tripod :
    ((([0, 1, 2] : List (Fin 3)).permutations.map fun l : List (Fin 3) =>
      of k (fun _ : Unit => SiteKind.circle) (tripod.setLegs () l)).sum) =
      3 • of k (fun _ : Unit => SiteKind.circle) tripod +
        3 • of k (fun _ : Unit => SiteKind.circle) (tripod.swapSlots () 0 1) := by
  rw [permutations_three]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [of_setLegs_tripod [0, 1, 2], of_setLegs_tripod_eq_swapSlots [1, 0, 2],
    of_setLegs_tripod_eq_swapSlots [2, 1, 0], of_setLegs_tripod [1, 2, 0],
    of_setLegs_tripod [2, 0, 1], of_setLegs_tripod_eq_swapSlots [0, 2, 1]]
  abel

/-- The sum over the orderings of the legs of the tripod, placed on a circle, vanishes: the
tripod with two half-edges at its vertex exchanged is minus the tripod. -/
theorem sum_of_setLegs_tripod_eq_zero :
    ((([0, 1, 2] : List (Fin 3)).permutations.map fun l : List (Fin 3) =>
      of k (fun _ : Unit => SiteKind.circle) (tripod.setLegs () l)).sum) = 0 := by
  rw [sum_of_setLegs_tripod, of_swapSlots tripod () (by decide : (0 : Fin 3) ≠ 1), smul_neg,
    add_neg_cancel]

end TangleSpace

end Jacobi

end
