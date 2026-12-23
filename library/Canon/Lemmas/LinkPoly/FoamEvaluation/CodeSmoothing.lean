/-
Crossings smoothed in a drawn diagram, read on its arcs.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeErasure

/-!
# Smoothed crossings, read on arcs

Where a crossing is smoothed, the strand that comes in on one side goes out on that side, so it
goes on by the arc of the other segment of the crossing.  A diagram corresponds to another one
with some crossings smoothed when its arcs are the rows of arcs that turn in this way at these
crossings.

* `GlFoam.DrawnDiagram.turnPerm`: the next segment of a crossing along the smoothed diagram.
* `GlFoam.DrawnDiagram.SmoothMatch`: the correspondence.
* `GlFoam.cyclesWithin_eq_empty`: no cycle stays in a set that is left within some steps.
-/

namespace GlFoam

/-- A cycle does not stay in a set out of which some power of the permutation leads. -/
theorem cyclesWithin_eq_empty {β : Type*} {p : Equiv.Perm β} {S : Set β}
    (h : ∀ y ∈ S, ∃ n : ℕ, p^[n] y ∉ S) : cyclesWithin p S = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun O ⟨y, hO, hsub⟩ => ?_
  subst hO
  obtain ⟨n, hn⟩ := h y (hsub (Equiv.Perm.SameCycle.refl p y))
  exact hn (hsub (show p.SameCycle y (p^[n] y) from ⟨n, by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩))

namespace DrawnDiagram

variable (D : DrawnDiagram) (S : Set (Fin D.numCrossings))

open Classical in
/-- The other segment of a crossing of `S`, and the same one elsewhere. -/
noncomputable def turnSide : Equiv.Perm (Fin D.numCrossings × Bool) :=
  Function.Involutive.toPerm (fun x => if x.1 ∈ S then (x.1, !x.2) else x) fun x => by
    by_cases h : x.1 ∈ S <;> simp [h]

/-- After a segment of a crossing the arc leads to a segment, and at a smoothed crossing on to
the other one there. -/
noncomputable def turnPerm : Equiv.Perm (Fin D.numCrossings × Bool) :=
  D.arcPerm.trans (D.turnSide S)

variable {D S}

/-- An arc to a crossing that is kept ends there. -/
theorem turnPerm_of_notMem {x y : Fin D.numCrossings × Bool} (h : D.arcEnd x = y)
    (hy : y.1 ∉ S) : D.turnPerm S x = y := by
  subst h
  exact if_neg hy

/-- An arc to a smoothed crossing goes on from the other side. -/
theorem turnPerm_of_mem {x y : Fin D.numCrossings × Bool} (h : D.arcEnd x = y) (hy : y.1 ∈ S) :
    D.turnPerm S x = (y.1, !y.2) := by
  subst h
  exact if_pos hy

/-- A correspondence of `D` with `D'` smoothed at the crossings of `S`. -/
structure SmoothMatch (D D' : DrawnDiagram) (S : Set (Fin D'.numCrossings)) where
  /-- The corresponding crossing. -/
  crossing : Fin D.numCrossings ≃ {c // c ∉ S}
  /-- Corresponding crossings have the same sign. -/
  positive_iff : ∀ c, D'.IsPositive (crossing c).1 ↔ D.IsPositive c
  /-- An arc corresponds to a row of arcs that turns at the smoothed crossings. -/
  arcEnd_map : ∀ x : Fin D.numCrossings × Bool, ∃ n,
    (D'.turnPerm S)^[n + 1] ((crossing x.1).1, x.2) =
        ((crossing (D.arcEnd x).1).1, (D.arcEnd x).2) ∧
      ∀ j < n, ((D'.turnPerm S)^[j + 1] ((crossing x.1).1, x.2)).1 ∈ S
  /-- The components without crossings are those before and the cycles that stay in smoothed
  crossings. -/
  loop : D.PlainLoop ≃ D'.PlainLoop ⊕ cyclesWithin (D'.turnPerm S) {x | x.1 ∈ S}

end DrawnDiagram

end GlFoam
