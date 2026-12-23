/-
The test for the tables of planar knot diagrams and the official knot diagrams.
-/
import Canon.Lemmas.Links3.Proofs.Diagram.CodeProperties
import Canon.Other.Proofs.Lemmas.Complexity.DiagramRecognition

/-!
# The tables of planar knot diagrams

`Canon.Complexity.isPlanarKnotTable k n L` tests whether the list `L` pairs the `4 n` ends of
strands at `n` crossings as in a knot diagram in the plane with `k` further circles. The lists that
pass the test are the tables of the official knot diagrams, the codes `P : Diagram.PD` with
`Diagram.PD.IsKnotDiagram`: the end `i` at the crossing `c` has the place `4 c + i`, and the table
gives the place of the other end of its arc.

## Main results

* `Published3.Links.KnotTable.isPlanarKnotTable_iff`
-/

namespace Published3.Links.KnotTable

open Canon Canon.Complexity Diagram

/-- The table of a code passes the test exactly if the code is that of a knot diagram in the
plane. -/
theorem isPlanarKnotTable_edgeTable_iff (D : UnorientedDiagram) :
    isPlanarKnotTable D.numFreeCircles D.numCrossings (edgeTable D) = true ↔
      D.IsPlanar ∧ D.IsKnotDiagram := by
  obtain ⟨c₁, c₂, c₃⟩ := classCount_table D (edgeTable D) rfl
  have hp : isPairing (4 * D.numCrossings) (edgeTable D) = true := by
    simp only [isPairing, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.not_eq_true', decide_eq_false_iff_not]
    refine ⟨by rw [edgeTable, List.length_map, length_slots, Nat.mul_comm], fun i hi => ?_⟩
    obtain ⟨x, rfl⟩ : ∃ x, (slotIndex x : ℕ) = i :=
      ⟨slotIndex.symm (⟨i, by omega⟩ : Fin (D.numCrossings * 4)), by simp⟩
    simp only [getElem?_edgeTable, Option.getD_some, D.edge_edge]
    refine ⟨by have := (slotIndex (D.edge x)).isLt; omega, trivial, fun e => ?_⟩
    exact D.edge_ne x (slotIndex.injective (Fin.ext e))
  rw [isPlanarKnotTable, hp, c₁, c₂, c₃, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
    decide_eq_true_eq, and_comm]
  rfl

/-- A list is the table of a code exactly if it has the right length and entries. -/
theorem eq_edgeTable_iff (D : UnorientedDiagram) (L : List ℕ) :
    L = edgeTable D ↔ L.length = 4 * D.numCrossings ∧ ∀ x : Fin D.numCrossings × Fin 4,
      L[4 * (x.1 : ℕ) + x.2]? = some (4 * ((D.edge x).1 : ℕ) + (D.edge x).2) := by
  have hlen : (edgeTable D).length = 4 * D.numCrossings := by
    rw [edgeTable, List.length_map, length_slots, Nat.mul_comm]
  have hget : ∀ x : Fin D.numCrossings × Fin 4,
      (edgeTable D)[4 * (x.1 : ℕ) + x.2]? = some (4 * ((D.edge x).1 : ℕ) + (D.edge x).2) := by
    intro x
    have h := getElem?_edgeTable D x
    rwa [slotIndex_val, slotIndex_val, Nat.add_comm, Nat.add_comm ((D.edge x).2 : ℕ)] at h
  refine ⟨fun h => h ▸ ⟨hlen, hget⟩, fun ⟨h, h'⟩ => List.ext_getElem? fun i => ?_⟩
  by_cases hi : i < 4 * D.numCrossings
  · have hx := slotIndex_val (slotIndex.symm (⟨i, by omega⟩ : Fin (D.numCrossings * 4)))
    rw [Equiv.apply_symm_apply, Nat.add_comm] at hx
    rw [show i = _ from hx, h', hget]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- **The lists that pass the test are the tables of the official knot diagrams.** -/
theorem isPlanarKnotTable_iff (k n : ℕ) (L : List ℕ) :
    isPlanarKnotTable k n L = true ↔
      ∃ P : PD, P.IsKnotDiagram ∧ P.loops = k ∧ P.numCrossings = n ∧ L.length = 4 * n ∧
        ∀ d : P.Dart, L[4 * (d.1 : ℕ) + d.2.val]? =
          some (4 * ((P.edge d).1 : ℕ) + (P.edge d).2.val) := by
  constructor
  · intro h
    have hp : isPairing (4 * n) L = true := by
      rw [isPlanarKnotTable, Bool.and_eq_true] at h
      exact h.1
    obtain ⟨edge, hee, hne, hL⟩ := exists_edge_of_isPairing hp
    let D : UnorientedDiagram := ⟨n, k, edge, hee, hne⟩
    have hD : L = edgeTable D := hL
    obtain ⟨h1, h2⟩ := (isPlanarKnotTable_edgeTable_iff D).1 (hD ▸ h)
    exact ⟨PD.ofUnoriented D h1, (CodeProperties.isKnotDiagram_iff D h1).1 h2, rfl, rfl,
      (eq_edgeTable_iff D L).1 hD⟩
  · rintro ⟨P, hP, rfl, rfl, hL⟩
    let D : UnorientedDiagram := ⟨P.numCrossings, P.loops, P.edgePerm, P.edge_edge, P.edge_ne⟩
    have h1 : D.IsPlanar := D.isPlanar_iff_isPlanarPairing.2 P.planar.out
    rw [(eq_edgeTable_iff D L).2 hL]
    exact (isPlanarKnotTable_edgeTable_iff D).2 ⟨h1, (CodeProperties.isKnotDiagram_iff D h1).2 hP⟩

end Published3.Links.KnotTable
