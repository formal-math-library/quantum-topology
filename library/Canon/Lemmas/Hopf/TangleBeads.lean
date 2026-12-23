/-
The beads of a bottom tangle read along the direction of its components and against it.
-/
import Canon.Hopf.UniversalInvariant
import Canon.Lemmas.Hennings.Reversal

/-!
# The beads of a bottom tangle in the two directions

The universal invariant `Hopf.universalInvariant` follows each component of a diagram of a bottom
tangle along its direction, from its right end point to its left one, and lists the beads it
meets backwards (`Hopf.tangleBeads`).  The linking matrix and the universal invariant in the
`h`-adic setting follow each component against its direction, from its left end point to its
right one (`Diagram.Sliced.bottomBeads`).  On a diagram of a bottom tangle the two readings
agree.

## Main results

* `Diagram.Sliced.orbit_eq_reverse_map_exit`: an arc of a sliced diagram followed backwards from
  its other end point runs through the same pieces in the reversed order, entering each of them
  where the walk forwards leaves it.
* `Hopf.tangleBeadAt_exit`: the bead of a piece is the same in both directions.
* `Hopf.tangleBeads_eq_bottomBeads`: on a diagram of a bottom tangle the beads read along the
  components are the beads read against them.
-/

namespace Diagram

namespace Sliced

/-- In a sliced diagram the last row has as many lower ends as the diagram has end points at the
bottom. -/
theorem simpleEnds_layer_last_eq {w : List (List Elementary)} {b t : ℕ} (hw : IsSliced w b t)
    {j : ℕ} (hj : j + 1 = w.length) : simpleEnds (layer w j) false = b := by
  induction w generalizing t j with
  | nil => simp at hj
  | cons s w ih =>
    obtain ⟨-, hw'⟩ := hw
    cases j with
    | zero =>
      cases w with
      | nil => exact hw'.symm
      | cons s' w' => simp at hj
    | succ j => exact ih hw' (by simpa using hj)

/-- In a sliced diagram an end of a piece that is not on the boundary of the picture is an end of
a piece of the neighbouring row. -/
theorem IsEnd.cross_of_isOuter_eq_false {w : List (List Elementary)} {b t : ℕ}
    (hw : IsSliced w b t) {z : ℕ × Bool × ℕ} (hz : IsEnd w z) (ho : Sliced.isOuter w z = false) :
    IsEnd w (Sliced.cross z) := by
  have hlen := lt_length_of_lt_simpleEnds hz
  obtain ⟨j, side, a⟩ := z
  unfold IsEnd at hz ⊢
  cases side
  · simp only [Sliced.isOuter, Bool.false_eq_true, if_false, decide_eq_false_iff_not] at ho
    simp only [Sliced.cross, Bool.false_eq_true, if_false]
    rw [← simpleEnds_layer_succ hw (by omega : j + 1 < w.length)]
    exact hz
  · simp only [Sliced.isOuter, if_true, decide_eq_false_iff_not] at ho
    simp only [Sliced.cross, if_true]
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [Nat.add_sub_cancel, simpleEnds_layer_succ hw hlen]
    exact hz

/-- Seeing an end that is not on the boundary of the picture from the neighbouring row twice
gives it back. -/
theorem cross_cross_of_isOuter_eq_false {w : List (List Elementary)} {z : ℕ × Bool × ℕ}
    (ho : isOuter w z = false) : cross (cross z) = z := by
  obtain ⟨j, side, a⟩ := z
  cases side
  · simp [cross]
  · simp only [isOuter, if_true, decide_eq_false_iff_not] at ho
    simp only [cross, if_true, Bool.false_eq_true, if_false, Prod.mk.injEq, and_true]
    omega

/-- An end of a piece that is not on the boundary of the picture, seen from the neighbouring row,
is not on the boundary either. -/
theorem IsEnd.isOuter_cross {w : List (List Elementary)} {z : ℕ × Bool × ℕ} (hz : IsEnd w z)
    (ho : Sliced.isOuter w z = false) : Sliced.isOuter w (Sliced.cross z) = false := by
  have hlen := lt_length_of_lt_simpleEnds hz
  obtain ⟨j, side, a⟩ := z
  cases side
  · simp [Sliced.isOuter, Sliced.cross]
  · simp only [Sliced.isOuter, if_true, decide_eq_false_iff_not] at ho
    simp only [Sliced.isOuter, Sliced.cross, if_true, Bool.false_eq_true, if_false, decide_eq_false_iff_not]
    simp only at hlen
    omega

/-- The walk along a strand of a sliced diagram from an end of a piece enters every piece at an
end, and leaves every piece but the last one at an end that is not on the boundary of the
picture. -/
theorem IsEnd.orbit_strand {w : List (List Elementary)} {b t : ℕ} (hw : IsSliced w b t)
    {g : ℕ × Bool × ℕ} (hg : IsEnd w g) :
    (∀ z ∈ orbit w g, IsEnd w z) ∧
      ∀ (i : ℕ) (hi : i + 1 < (orbit w g).length),
        Sliced.isOuter w (Sliced.exit w (orbit w g)[i]) = false := by
  obtain ⟨m, -, -, heq, hmid, -⟩ := exists_orbitAux_eq_iterate w g (numEnds w) g
  have horb : orbit w g = List.iterate (Sliced.next w) g m := heq
  have hend : ∀ i, i < m → IsEnd w ((Sliced.next w)^[i] g) := by
    intro i
    induction i with
    | zero => exact fun _ => hg
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply']
      exact (ih (by omega)).exit.cross_of_isOuter_eq_false hw (hmid i hi).1
  refine ⟨fun z hz => ?_, fun i hi => ?_⟩
  · rw [horb] at hz
    obtain ⟨i, hi, rfl⟩ := List.mem_iterate.1 hz
    exact hend i hi
  · have hi' : i + 1 < m := by simpa [horb] using hi
    have h := (hmid i hi').1
    have hget : (orbit w g)[i] = (Sliced.next w)^[i] g := by
      simp [horb]
    rw [hget]
    exact h

/-- **An arc followed backwards.**  In a sliced diagram without end points at the top, let the
strand that starts upwards at the bottom end `a` come back to the bottom line at the end `g₁`.
Then the walk from `g₁` runs through the pieces of the walk from `a` in the reversed order,
entering each of them at the end where the other walk leaves it. -/
theorem orbit_eq_reverse_map_exit {w : List (List Elementary)} {b : ℕ} (hw : IsSliced w b 0)
    {a : ℕ} (ha : a < b) {g₁ : ℕ × Bool × ℕ}
    (hlast : (orbit w (w.length - 1, false, a)).getLast?.map (exit w) = some g₁)
    (hg₁ : isOuter w g₁ = true) :
    orbit w g₁ = ((orbit w (w.length - 1, false, a)).map (exit w)).reverse := by
  have hlen : w.length - 1 + 1 = w.length := by
    cases w with
    | nil =>
      have h0 : b = 0 := hw
      omega
    | cons s w => simp
  have hg : IsEnd w (w.length - 1, false, a) := by
    unfold IsEnd
    rw [simpleEnds_layer_last_eq hw hlen]
    exact ha
  have hgo : isOuter w (w.length - 1, false, a) = true := by
    simp [isOuter, hlen]
  obtain ⟨hend, hmid⟩ := hg.orbit_strand hw
  have hchain := isChain_orbit w (w.length - 1, false, a)
  have hne : orbit w (w.length - 1, false, a) ≠ [] := fun h => by simp [h] at hlast
  have hhead := head?_orbit w (w.length - 1, false, a) hne
  have hstep : ∀ (i : ℕ) (hi : i + 1 < (orbit w (w.length - 1, false, a)).length),
      next w (exit w (orbit w (w.length - 1, false, a))[i + 1]) =
        exit w (orbit w (w.length - 1, false, a))[i] := by
    intro i hi
    have h1 : next w (orbit w (w.length - 1, false, a))[i] =
        (orbit w (w.length - 1, false, a))[i + 1] := List.isChain_iff_getElem.1 hchain i hi
    have he : IsEnd w (orbit w (w.length - 1, false, a))[i + 1] := hend _ (List.getElem_mem hi)
    show cross (exit w (exit w (orbit w (w.length - 1, false, a))[i + 1])) = _
    rw [he.exit_exit, ← h1]
    exact cross_cross_of_isOuter_eq_false (hmid i hi)
  refine orbit_eq_of_isChain w g₁ _ ?_ ?_ ?_ ?_ ?_
  · rw [List.head?_reverse, List.getLast?_map]
    exact hlast
  · rw [List.isChain_reverse, List.isChain_map, List.isChain_iff_getElem]
    intro i hi
    exact hstep i hi
  · intro x hx
    rw [List.dropLast_reverse, List.mem_reverse, List.map_tail.symm] at hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hz
    rw [List.length_tail] at hi
    have hi' : i + 1 < (orbit w (w.length - 1, false, a)).length := by omega
    rw [List.getElem_tail]
    have he : IsEnd w (orbit w (w.length - 1, false, a))[i + 1] := hend _ (List.getElem_mem hi')
    have hei : IsEnd w (orbit w (w.length - 1, false, a))[i] :=
      hend _ (List.getElem_mem (by omega))
    have h1 : next w (orbit w (w.length - 1, false, a))[i] =
        (orbit w (w.length - 1, false, a))[i + 1] := List.isChain_iff_getElem.1 hchain i hi'
    refine ⟨?_, fun h => ?_⟩
    · rw [he.exit_exit, ← h1]
      exact hei.exit.isOuter_cross (hmid i hi')
    · rw [hstep i hi'] at h
      have h2 := hmid i hi'
      rw [h, hg₁] at h2
      exact absurd h2 (by simp)
  · intro x hx
    rw [List.getLast?_reverse, List.head?_map, hhead] at hx
    simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hx
    subst hx
    left
    rw [hg.exit_exit]
    exact hgo
  · rw [List.length_reverse, List.length_map]
    exact length_orbit_le w _

end Sliced

end Diagram

namespace Hopf

open Diagram Diagram.Sliced

/-- The bead of a piece does not depend on the direction in which its strand is followed: the
bead read where the strand leaves the piece, when it is followed along its direction, is the
bead read where it enters, when it is followed against its direction. -/
theorem tangleBeadAt_exit {w : List (List Elementary)} {z : ℕ × Bool × ℕ} (hz : IsEnd w z) :
    tangleBeadAt w (exit w z) = beadAt w z := by
  obtain ⟨s₁, s₂, e, loc, hrow, hzeq, hloc⟩ := hz.exists_row
  obtain ⟨j, side, a⟩ := z
  simp only at hrow hzeq hloc
  subst hzeq
  have hloc' : (e.through (side, loc)).2 < e.ends (e.through (side, loc)).1 := by
    cases e <;> cases side <;> simp [Elementary.through, Elementary.ends] at hloc ⊢
  rw [exit_eq w j s₁ s₂ e hrow side loc hloc]
  unfold tangleBeadAt beadAt
  rw [pieceAt_eq w j s₁ s₂ e hrow side loc hloc, pieceAt_eq w j s₁ s₂ e hrow _ _ hloc']
  cases e <;> cases side <;> simp [Elementary.ends] at hloc <;>
    first
    | rfl
    | (obtain rfl | rfl : loc = 0 ∨ loc = 1 := by omega) <;> rfl

/-- A bead list read at one end has at most one bead, so it is its own reverse. -/
theorem reverse_beadAt (w : List (List Elementary)) (z : ℕ × Bool × ℕ) :
    (beadAt w z).reverse = beadAt w z := by
  unfold beadAt
  split <;> rfl

/-- **The beads of a bottom tangle, read in either direction.**  On a diagram of a bottom tangle
the beads that the universal invariant reads, following each component along its direction and
listing the beads backwards, are the beads `Diagram.Sliced.bottomBeads`, read by following each
component against its direction. -/
theorem tangleBeads_eq_bottomBeads {w : List (List Elementary)} {n : ℕ}
    (h : IsBottomTangle w n) : tangleBeads w n = bottomBeads w n := by
  obtain ⟨hw, hlast, -⟩ := h
  unfold tangleBeads bottomBeads bottomPath
  refine List.map_congr_left fun i hi => ?_
  have hi' : i < n := List.mem_range.1 hi
  have hlen : w.length - 1 + 1 = w.length := by
    cases w with
    | nil =>
      have h0 : 2 * n = 0 := hw
      omega
    | cons s w => simp
  have hgo : isOuter w (w.length - 1, false, 2 * i + 1) = true := by
    simp [isOuter, hlen]
  have hg : IsEnd w (w.length - 1, false, 2 * i) := by
    unfold IsEnd
    rw [simpleEnds_layer_last_eq hw hlen]
    show 2 * i < 2 * n
    omega
  rw [orbit_eq_reverse_map_exit hw (a := 2 * i) (by omega) (hlast i hi') hgo,
    List.reverse_flatMap, List.reverse_reverse, List.flatMap_map]
  refine List.flatMap_congr fun z hz => ?_
  rw [Function.comp_apply, tangleBeadAt_exit ((hg.orbit_strand hw).1 z hz), reverse_beadAt]

end Hopf
