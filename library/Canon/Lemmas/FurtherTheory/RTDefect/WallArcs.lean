/-
Pieces of walls between different marks.
-/
import Canon.DefectTQFT.RTDefect.PointLabels.SphereDrawing

/-!
# Arcs of walls

A piece of wall that does not come back to the mark where it begins passes every vertex once.

## Main definitions

* `DefectTQFT.RTDefect.IsArc S marks l`: the pieces of walls between different marks.

## Main results

* `DefectTQFT.RTDefect.isArc_iff`: they are the pieces without repetitions.
* `DefectTQFT.RTDefect.isPiece_reverse`: pieces with the opposite direction.
-/

universe u

namespace DefectTQFT.RTDefect

variable {L : Fin 4 → Type u} {S : StratifiedComplex L 1} {marks : Set ℕ} {l : List ℕ}

variable (S marks l) in
/-- An arc of wall: a path of edges in walls without repetitions that has marks exactly at its two
ends. -/
def IsArc : Prop :=
  l.Nodup ∧ l.IsChain (IsWallEdge S) ∧ ∀ v ∈ l, v ∈ marks ↔ l.head? = some v ∨ l.getLast? = some v

theorem IsWallEdge.symm {u w : ℕ} (h : IsWallEdge S u w) : IsWallEdge S w u :=
  ⟨h.1.symm, Finset.pair_comm u w ▸ h.2⟩

/-- A piece of wall may be run through in both directions. -/
theorem isPiece_reverse (h : IsPiece S marks l) : IsPiece S marks l.reverse := by
  refine ⟨List.isChain_reverse.2 (h.1.imp fun u w h => h.symm),
    fun u w h' => h.2.1 u w (by simpa using List.reverse_infix.2 h'), fun i hi => ?_⟩
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse, h.2.2, List.length_reverse]
  omega

/-- The arcs are the pieces of walls that pass every vertex once. -/
theorem isArc_iff : IsArc S marks l ↔ l.Nodup ∧ IsPiece S marks l := by
  refine and_congr_right fun hn => and_congr_right fun _ => ?_
  have key (i : ℕ) (h : i < l.length) : (l.head? = some l[i] ∨ l.getLast? = some l[i]) ↔
      i = 0 ∨ i + 1 = l.length := by
    rw [List.head?_eq_getElem?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega), Option.some.injEq, Option.some.injEq,
      hn.getElem_inj_iff, hn.getElem_inj_iff]
    omega
  constructor
  · refine fun h => ⟨fun u w huw => ?_, fun i hi => (h _ (List.getElem_mem hi)).trans (key i hi)⟩
    simpa using hn.sublist huw.sublist
  · rintro ⟨-, h⟩ v hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    exact (h i hi).trans (key i hi).symm

end DefectTQFT.RTDefect
