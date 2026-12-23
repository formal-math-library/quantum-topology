/-
Small circles on the surface of the thickened theta graph.
-/
import Canon.LatticeConjectures.PlaquetteCurves
import Canon.Lemmas.CombinatorialMap.PlaquetteSystemExamples

/-!
# Circles that bound discs

* `LatticeConjectures.CircleExample.circle`: on the theta graph, a curve that crosses the middle
  of the edge `0` twice in one sheet and turns back at both ends. It bounds a disc in the surface,
  so a string along it is a free loop.
* `LatticeConjectures.CircleExample.side`: a curve along one side of the edge `0`, there in the
  top sheet and back in the bottom one, changing its sheet at the corners at both ends. It bounds
  a disc outside the thickened graph.
* `LatticeConjectures.PlaquetteCurves.loop_eq_iterate`: a loop from a period of its start.
-/

open CombinatorialMapB CombinatorialMapB.ThetaSphere

namespace LatticeConjectures

universe u

/-- The points that a curve enters are the iterates of its start up to the first return. -/
theorem PlaquetteCurves.loop_eq_iterate {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
    {Γ : CombinatorialMapB D V E F} {P : Type*} (L : PlaquetteCurves Γ P) (p : P) (n : ℕ)
    (hn : n ≠ 0) (h : L.next^[n] (L.start p) = L.start p)
    (h' : ∀ k < n, k ≠ 0 → L.next^[k] (L.start p) ≠ L.start p) :
    L.loop p = List.iterate L.next (L.start p) n := by
  rw [PlaquetteCurves.loop]
  congr 1
  refine le_antisymm (Function.IsPeriodicPt.minimalPeriod_le (Nat.pos_of_ne_zero hn) h) ?_
  by_contra hlt
  exact h' _ (not_le.1 hlt) (Function.minimalPeriod_pos_of_mem_periodicPts
    ⟨n, Nat.pos_of_ne_zero hn, h⟩).ne' (Function.iterate_minimalPeriod)

namespace CircleExample

/-- Two points on the middle of the edge `0` in the sheet `top`. -/
abbrev circleMid (top : Bool) (e : Fin 3) (t : Bool) : ℕ := if e = 0 ∧ t = top then 2 else 0

/-- The other point of the same middle, seen from the same hexagon. -/
def otherPoint (top : Bool) :
    thetaSphere.SidePoint (circleMid top) (fun _ => 0) →
      thetaSphere.SidePoint (circleMid top) (fun _ => 0)
  | ⟨d, false, t, i⟩ => ⟨d, false, t, i.rev⟩
  | ⟨_, true, _, i⟩ => i.elim0

set_option synthInstance.maxSize 2000 in
/-- The circle, started at the vertex `1` if `fromHead` and at the vertex `0` otherwise. -/
def circle (top fromHead : Bool) : PlaquetteCurves thetaSphere (Fin 1) where
  trivalent := by decide
  mid := circleMid top
  corner := fun _ => 0
  chord := ⟨otherPoint top, otherPoint top, by revert top; decide, by revert top; decide⟩
  start _ := ⟨bif fromHead then 3 else 0, false, top,
    ⟨0, by revert top fromHead; decide⟩⟩
  chord_chord := by revert top; decide
  chord_ne := by revert top; decide
  chord_vert := by revert top; decide
  chord_sheet := by revert top; decide
  noncrossing := by revert top; decide +kernel
  start_mid := by revert top fromHead; decide
  cover := cover_of_periodic _ _ 2 (by decide) (by revert top fromHead; decide +kernel)
    (by revert top fromHead; decide +kernel)

/-- The start of the circle and the one other point where it enters a hexagon. -/
theorem loop_circle (top fromHead : Bool) :
    (circle top fromHead).loop 0 = [(circle top fromHead).start 0,
      (circle top fromHead).next ((circle top fromHead).start 0)] := by
  have h : Function.minimalPeriod (circle top fromHead).next ((circle top fromHead).start 0) =
      2 := by
    have h2 : Function.IsPeriodicPt (circle top fromHead).next 2
        ((circle top fromHead).start 0) := by
      unfold Function.IsPeriodicPt Function.IsFixedPt
      revert top fromHead
      decide +kernel
    have h1 : ¬ Function.IsPeriodicPt (circle top fromHead).next 1
        ((circle top fromHead).start 0) := by
      unfold Function.IsPeriodicPt Function.IsFixedPt
      revert top fromHead
      decide +kernel
    exact Function.minimalPeriod_eq_prime_pow (hp := Nat.fact_prime_two) (k := 0) h1 h2
  rw [PlaquetteCurves.loop, h]
  rfl

/-- One point on the middle of the edge `0` in each sheet. -/
abbrev sideMid (e : Fin 3) (_ : Bool) : ℕ := if e = 0 then 1 else 0

/-- The corners on one side of the edge `0`. -/
abbrev sideCorner : Fin 6 → ℕ := ![1, 0, 0, 0, 1, 0]

/-- The point on a side of a hexagon for `side`. -/
abbrev sidePoint (d : Fin 6) (c top : Bool)
    (h : 0 < thetaSphere.sidePoints sideMid sideCorner d c top) :
    thetaSphere.SidePoint sideMid sideCorner :=
  ⟨d, c, top, ⟨0, h⟩⟩

set_option synthInstance.maxSize 2000 in
/-- The circle along the side, started in either sheet at either end. -/
def side (top fromHead : Bool) : PlaquetteCurves thetaSphere (Fin 1) where
  trivalent := by decide
  mid := sideMid
  corner := sideCorner
  chord :=
    ((Equiv.swap (sidePoint 0 false true (by decide)) (sidePoint 0 true true (by decide))).trans
      (Equiv.swap (sidePoint 0 false false (by decide)) (sidePoint 0 true false (by decide)))).trans
    ((Equiv.swap (sidePoint 3 false true (by decide)) (sidePoint 4 true true (by decide))).trans
      (Equiv.swap (sidePoint 3 false false (by decide)) (sidePoint 4 true false (by decide))))
  start _ := sidePoint (bif fromHead then 3 else 0) false top (by revert top fromHead; decide)
  chord_chord := by decide +kernel
  chord_ne := by decide +kernel
  chord_vert := by decide +kernel
  chord_sheet := by decide +kernel
  noncrossing := by decide +kernel
  start_mid := by revert top fromHead; decide
  cover := cover_of_periodic _ _ 4 (by decide) (by revert top fromHead; decide +kernel)
    (by revert top fromHead; decide +kernel)

/-- The four points where the circle along the side enters a hexagon. -/
theorem loop_side (top fromHead : Bool) :
    (side top fromHead).loop 0 =
      List.iterate (side top fromHead).next ((side top fromHead).start 0) 4 :=
  (side top fromHead).loop_eq_iterate 0 4 (by decide)
    (by revert top fromHead; decide +kernel) (by revert top fromHead; decide +kernel)

set_option synthInstance.maxSize 2000 in
/-- The circle on the middle of an edge with the opposite orientation: its first chord is read
round the whole hexagon, over all three legs of the vertex. -/
def reversedCircle (top fromHead : Bool) : PlaquetteCurves thetaSphere (Fin 1) :=
  { circle top fromHead with
    start := fun _ => ⟨bif fromHead then 3 else 0, false, top,
      ⟨1, by revert top fromHead; decide⟩⟩
    start_mid := by revert top fromHead; decide
    cover := cover_of_periodic _ _ 2 (by decide) (by revert top fromHead; decide +kernel)
      (by revert top fromHead; decide +kernel) }

/-- The two points where the reversed circle enters a hexagon. -/
theorem loop_reversedCircle (top fromHead : Bool) :
    (reversedCircle top fromHead).loop 0 =
      List.iterate (reversedCircle top fromHead).next ((reversedCircle top fromHead).start 0) 2 :=
  (reversedCircle top fromHead).loop_eq_iterate 0 2 (by decide)
    (by revert top fromHead; decide +kernel) (by revert top fromHead; decide +kernel)

end CircleExample

end LatticeConjectures
