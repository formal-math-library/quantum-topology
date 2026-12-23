/-
Runs of triangle moves in a finer unit.
-/
import Canon.Lemmas.Kirby.DualHandles.StateChain

/-!
# Runs in a finer unit

The triangle moves between two states may use a grid that is finer than the unit of the normal
positions: the states are multiplied by a positive integer and the run is checked there.

## Main definitions

* `Kirby.DualHandles.scaleState`: a state in a finer unit.

## Main results

* `Kirby.DualHandles.spec_run_scale`: a run in a finer unit keeps the links around the states.
* `Kirby.DualHandles.RelatedStates.left_run_scale`,
  `Kirby.DualHandles.RelatedStates.right_run_scale`: such runs in a chain.
-/

open Knot Knot.PolygonChain
open scoped Manifold

noncomputable section

namespace Kirby.DualHandles

variable {n : ℕ} {c : ℕ} {S T U : List (List IntPoint)} {steps : List Step}

/-- A state in a unit that is `c` times finer. -/
def scaleState (c : ℕ) (S : List (List IntPoint)) : List (List IntPoint) :=
  S.map (List.map fun p => ((c : ℤ) * p.1, (c : ℤ) * p.2.1, (c : ℤ) * p.2.2))

/-- The scaled state has as many components. -/
theorem length_scaleState (c : ℕ) (S : List (List IntPoint)) :
    (scaleState c S).length = S.length := List.length_map _

/-- The polygons of a state are those of the scaled state in the finer unit. -/
theorem exists_realLink_eq_polyLink_scale (hc : 0 < c) :
    ∃ s : ℝ, 0 < s ∧ ∀ (n : ℕ) (S : List (List IntPoint)),
      realLink (stateLists n S) = polyLink n s (scaleState c S) := by
  obtain ⟨s, hs, he⟩ := exists_realLink_eq_polyLink
  have hc' : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  refine ⟨s / c, div_pos hs (Nat.cast_pos.2 hc), fun n S => ?_⟩
  rw [he]
  funext i
  simp only [polyLink, scaleState]
  rw [← List.map_nil, List.getD_map, List.map_map, List.map_nil]
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_apply, point, Int.cast_mul, Int.cast_natCast]
  field_simp

/-- A checked run in a finer unit between two states keeps the embeddedness and the links around
them. -/
theorem spec_run_scale (hc : 0 < c) (hlen : S.length = n)
    (hS : (realLink (stateLists n S)).Embedded)
    (h : run steps (scaleState c S) = some (scaleState c T)) :
    T.length = n ∧ (realLink (stateLists n T)).Embedded ∧
      ∀ L, IsRoundedBy (realLink (stateLists n S)) L →
        IsRoundedBy (realLink (stateLists n T)) L := by
  obtain ⟨s, hs, he⟩ := exists_realLink_eq_polyLink_scale hc
  simp only [he] at hS ⊢
  obtain ⟨h1, h2, h3⟩ := spec_of_run hs ((length_scaleState c S).trans hlen) hS h
  exact ⟨(length_scaleState c T).symm.trans h1, h2, h3⟩

/-- A checked run in a finer unit before the first state. -/
theorem RelatedStates.left_run_scale (hc : 0 < c) (hlen : S.length = n + 1)
    (hS : (realLink (stateLists (n + 1) S)).Embedded)
    (h : run steps (scaleState c S) = some (scaleState c T))
    (hR : RelatedStates n T U) : RelatedStates n S U :=
  ⟨hlen, hR.length_right, hS, hR.embedded_right,
    fun L L' hL hL' => hR.related L L' ((spec_run_scale hc hlen hS h).2.2 L hL) hL'⟩

/-- A checked run in a finer unit after the second state. -/
theorem RelatedStates.right_run_scale (hc : 0 < c) (hR : RelatedStates n S T)
    (h : run steps (scaleState c T) = some (scaleState c U)) : RelatedStates n S U := by
  obtain ⟨hlen, hU, hclass⟩ := spec_run_scale hc hR.length_right hR.embedded_right h
  refine ⟨hR.length_left, hlen, hR.embedded_left, hU, fun L L' hL hL' => ?_⟩
  obtain ⟨M, hM⟩ := exists_isRoundedBy hR.embedded_right
  exact hR.related L L' hL (hM.trans_isotopic ((hclass M hM).isotopic hL' hU))

end Kirby.DualHandles

end
