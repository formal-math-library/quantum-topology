/-
Integer points of the chain from the Conway knot to its companion.
-/
import Canon.Lemmas.Knot.PolygonChain.BoolCheck

/-!
# Integer points of the chain of the companion

The states of the chain from a drawing of the Conway knot to its companion with the same trace are
written with `Knot.CompanionChain.vertex`, which fixes the type of the numerals.  The validity of a
state with hundreds of edges is checked a block of edges at a time.

## Main definitions and results

* `Knot.CompanionChain.vertex`: the point with three given coordinates.
* `Knot.CompanionChain.chainShift`: the shift which makes all the coordinates natural numbers.
* `Knot.CompanionChain.chainScale`: the refinement of the unit within a stretch of moves.
* `Knot.CompanionChain.eq_some_of_shifted`: a run checked on shifted natural numbers.
* `Knot.CompanionChain.EdgesApartFrom`: a block of edges is apart from all the others.
* `Knot.CompanionChain.edgesApartFrom_of_blockApartB`: a block checked on shifted natural numbers.
* `Knot.CompanionChain.isValid_of_blocks`: a state is valid if all its blocks are.
-/

namespace Knot.CompanionChain

open PolygonChain

/-- The point with three given coordinates. -/
abbrev vertex (a b c : ℤ) : Point := (a, b, c)

/-- The refinement of the unit in which the moves between two slides are checked. -/
abbrev chainScale : ℕ := 100000

/-- The shift under which the moves are replayed on natural numbers; it exceeds the absolute
value of every coordinate of the chain. -/
abbrev chainShift : ℕ := 100000000000000000000

/-- A run replayed on shifted coordinates is a checked run. -/
theorem eq_some_of_shifted {steps : List Step} {S T : List (List Point)}
    (h : runsToB chainShift steps S T = true) : run steps S = some T :=
  eq_some_of_runsToB h

/-- The edges of the state with numbers in `[k, k + w)` are apart from the other edges. -/
abbrev EdgesApartFrom (S : List (List Point)) (k w : ℕ) : Prop :=
  ∀ e ∈ ((allEdges S).drop k).take w, EdgeApart S e

/-- The block of edges with numbers in `[k, k + w)` is apart from the other edges, as checked on
shifted natural numbers. -/
def blockApartB (S : List (List Point)) (k w : ℕ) : Bool :=
  decide (fromNatState chainShift (S.map (List.map (toNatPoint chainShift))) = S) &&
    (((natEdges (S.map (List.map (toNatPoint chainShift)))).drop k).take w).all fun e =>
      allApartB chainShift e.1.1 e.1.2.1 e.1.2.2 e.2.1 e.2.2.1 e.2.2.2 e.2.1 e.2.2.1 e.2.2.2
        (natEdges (S.map (List.map (toNatPoint chainShift))))

/-- A block checked on shifted natural numbers is apart from the other edges. -/
theorem edgesApartFrom_of_blockApartB {S : List (List Point)} {k w : ℕ}
    (h : blockApartB S k w = true) : EdgesApartFrom S k w := by
  simp only [blockApartB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hS, h⟩ := h
  have hE := allEdges_fromNatState chainShift (S.map (List.map (toNatPoint chainShift)))
  rw [hS] at hE
  intro e he
  rw [hE, ← List.map_drop, ← List.map_take, List.mem_map] at he
  obtain ⟨e₀, he₀, rfl⟩ := he
  intro e' he'
  rw [hE, List.mem_map] at he'
  obtain ⟨e₁, he₁, rfl⟩ := he'
  exact apart_of_allApartB (h e₀ he₀) e₁ he₁

/-- A state is valid if every block of `w` edges is apart from the others. -/
theorem isValid_of_blocks {S : List (List Point)} {w m : ℕ} (hw : 0 < w)
    (h : (∀ l ∈ S, 3 ≤ l.length) ∧ S.flatten.Nodup ∧ (allEdges S).length ≤ m * w)
    (hblock : ∀ j < m, EdgesApartFrom S (j * w) w) : IsValid S := by
  refine ⟨h.1, h.2.1, fun e he => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hj : i / w < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  refine hblock _ hj _ (List.mem_iff_getElem.2 ?_)
  have hmod := Nat.mod_lt i hw
  have hsum := Nat.div_add_mod i w
  rw [Nat.mul_comm] at hsum
  refine ⟨i % w, ?_, ?_⟩
  · simp only [List.length_take, List.length_drop]
    omega
  · simp only [List.getElem_take, List.getElem_drop]
    congr 1

end Knot.CompanionChain
