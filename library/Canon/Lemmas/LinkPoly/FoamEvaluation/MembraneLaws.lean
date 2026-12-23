/-
The laws of membrane triangulations.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneEdges

/-!
# The laws of membrane triangulations

With the cyclic orders of the right-hand rule the triangulation of a membrane satisfies the laws of
a foam that concern its edges.
-/

namespace GlFoam

open Triangulation

variable {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ}

/-- At most three sides share an edge. -/
theorem membrane_sides_le (h : IsSquareStep Γ Γ' P) (s : Fin (membraneSize Γ Γ') × Fin 3) :
    (sidesAlong (membraneVertex Γ Γ' P) s).card ≤ 3 :=
  sides_le_of_edgeShape (edgeShape_membrane h) s

/-- Along a regular edge the two sides are opposite. -/
theorem membrane_regular_opposite (h : IsSquareStep Γ Γ' P)
    (s s' : Fin (membraneSize Γ Γ') × Fin 3) (hne : s ≠ s')
    (he : edge (membraneVertex Γ Γ' P) s' = edge (membraneVertex Γ Γ' P) s)
    (hr : Triangulation.IsRegular (membraneVertex Γ Γ' P) s) :
    tail (membraneVertex Γ Γ' P) s' = head (membraneVertex Γ Γ' P) s :=
  regular_opposite_of_edgeShape (edgeShape_membrane h) s s' hne he hr

/-- The cyclic order is trivial away from the bindings. -/
theorem membrane_next_of_not_binding (s : Fin (membraneSize Γ Γ') × Fin 3)
    (hs : ¬ IsBinding (membraneVertex Γ Γ' P) s) :
    rightHandNext (membraneVertex Γ Γ' P) s = s :=
  rightHandNext_of_not_binding hs

/-- The cyclic order runs through the three sides of a binding. -/
theorem membrane_next_of_binding (h : IsSquareStep Γ Γ' P)
    (s : Fin (membraneSize Γ Γ') × Fin 3) (hb : IsBinding (membraneVertex Γ Γ' P) s) :
    edge (membraneVertex Γ Γ' P) (rightHandNext (membraneVertex Γ Γ' P) s) =
        edge (membraneVertex Γ Γ' P) s ∧
      rightHandNext (membraneVertex Γ Γ' P) s ≠ s ∧
      rightHandNext (membraneVertex Γ Γ' P) (rightHandNext (membraneVertex Γ Γ' P)
        (rightHandNext (membraneVertex Γ Γ' P) s)) = s :=
  next_of_binding_of_edgeShape (membraneVertex_injective h) (edgeShape_membrane h) s hb

/-- Along a binding one side is thick. -/
theorem membrane_exists_thick (h : IsSquareStep Γ Γ' P) (s : Fin (membraneSize Γ Γ') × Fin 3)
    (hb : IsBinding (membraneVertex Γ Γ' P) s) :
    IsThick (membraneVertex Γ Γ' P) (rightHandNext (membraneVertex Γ Γ' P)) s ∨
      IsThick (membraneVertex Γ Γ' P) (rightHandNext (membraneVertex Γ Γ' P))
        (rightHandNext (membraneVertex Γ Γ' P) s) ∨
      IsThick (membraneVertex Γ Γ' P) (rightHandNext (membraneVertex Γ Γ' P))
        (rightHandNext (membraneVertex Γ Γ' P) (rightHandNext (membraneVertex Γ Γ' P) s)) :=
  exists_thick_of_edgeShape (membraneVertex_injective h) (edgeShape_membrane h) s hb

/-- Triangles of one facet have one label. -/
theorem membraneLabel_eq_of_regularAdj (h : IsSquareStep Γ Γ' P)
    (t t' : Fin (membraneSize Γ Γ')) (ht : RegularAdj (membraneVertex Γ Γ' P) t t') :
    membraneLabel Γ Γ' t = membraneLabel Γ Γ' t' :=
  label_eq_of_edgeShape (edgeShape_membrane h) t t' ht

/-- Labels are positive. -/
theorem membraneLabel_pos (t : Fin (membraneSize Γ Γ')) : 0 < membraneLabel Γ Γ' t := by
  obtain ⟨i, j, rfl⟩ := membraneFan_surjective t
  rw [membraneLabel_membraneFan]
  rcases i with e | e | u
  exacts [Γ.thickness_pos e, Γ'.thickness_pos e, Nat.one_pos]

/-- At a thick side the labels add up. -/
theorem membrane_flow (h : IsSquareStep Γ Γ' P) (s : Fin (membraneSize Γ Γ') × Fin 3)
    (hs : IsThick (membraneVertex Γ Γ' P) (rightHandNext (membraneVertex Γ Γ' P)) s) :
    membraneLabel Γ Γ' s.1 =
      membraneLabel Γ Γ' (rightHandNext (membraneVertex Γ Γ' P) s).1 +
        membraneLabel Γ Γ' (rightHandNext (membraneVertex Γ Γ' P)
          (rightHandNext (membraneVertex Γ Γ' P) s)).1 :=
  (thick_of_edgeShape (membraneVertex_injective h) (edgeShape_membrane h) s hs).1

/-- At a thick side the sides follow each other by the right-hand rule. -/
theorem membrane_rightHandOrder (h : IsSquareStep Γ Γ' P)
    (s : Fin (membraneSize Γ Γ') × Fin 3)
    (hs : IsThick (membraneVertex Γ Γ' P) (rightHandNext (membraneVertex Γ Γ' P)) s) :
    RightHandOrder (tail (membraneVertex Γ Γ' P) s - head (membraneVertex Γ Γ' P) s)
      (membraneVertex Γ Γ' P s.1 (s.2 + 2) - head (membraneVertex Γ Γ' P) s)
      (membraneVertex Γ Γ' P (rightHandNext (membraneVertex Γ Γ' P) s).1
          ((rightHandNext (membraneVertex Γ Γ' P) s).2 + 2) - head (membraneVertex Γ Γ' P) s)
      (membraneVertex Γ Γ' P (rightHandNext (membraneVertex Γ Γ' P)
          (rightHandNext (membraneVertex Γ Γ' P) s)).1
          ((rightHandNext (membraneVertex Γ Γ' P) (rightHandNext (membraneVertex Γ Γ' P) s)).2 + 2)
        - head (membraneVertex Γ Γ' P) s) :=
  (thick_of_edgeShape (membraneVertex_injective h) (edgeShape_membrane h) s hs).2

/-- The boundary lies in the two planes. -/
theorem membrane_boundary_mem_planes (h : IsSquareStep Γ Γ' P)
    (s : Fin (membraneSize Γ Γ') × Fin 3) (hs : IsBoundary (membraneVertex Γ Γ' P) s) :
    ((tail (membraneVertex Γ Γ' P) s).2 = 0 ∧ (head (membraneVertex Γ Γ' P) s).2 = 0) ∨
      ((tail (membraneVertex Γ Γ' P) s).2 = 1 ∧ (head (membraneVertex Γ Γ' P) s).2 = 1) :=
  boundary_of_edgeShape (edgeShape_membrane h) s hs

end GlFoam
