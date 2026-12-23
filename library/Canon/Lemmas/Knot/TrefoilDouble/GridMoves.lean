/-
Grid moves between the grid diagrams of the double of the trefoil.
-/
import Canon.Lemmas.Grid.HatTauInvariant
import Canon.Lemmas.Knot.TrefoilDouble.GridTau

/-!
# Grid diagrams with the picture of the code of the double

The picture of `Knot.TrefoilDouble.codeGrid` has the code `Knot.TrefoilDouble.code` with its
direction, and that of `Knot.TrefoilDouble.codeGridSwap` the code with the opposite direction.
Sequences of grid moves join both to `Knot.TrefoilDouble.grid`, so they have classes of the hat
complex in the same levels.

* `Knot.TrefoilDouble.hasHatCycle_codeGrid`, `Knot.TrefoilDouble.hasHatCycle_codeGridSwap`:
  the least level with a class is `0`.
-/

namespace Knot.TrefoilDouble

open Grid Grid.Diagram

/-- The grid diagram with the picture of the code. -/
def codeGrid : Diagram 11 :=
  (⟨⟨![7, 1, 8, 5, 6, 3, 4, 0, 2, 10, 9],
      ![7, 1, 8, 5, 6, 3, 4, 0, 2, 10, 9],
      by decide, by decide⟩,
    ⟨![0, 6, 4, 10, 2, 7, 1, 5, 9, 8, 3],
      ![0, 6, 4, 10, 2, 7, 1, 5, 9, 8, 3],
      by decide, by decide⟩, by decide⟩ : Diagram 11)

/-- The grid diagram with the picture of the code, oppositely directed. -/
def codeGridSwap : Diagram 11 := ⟨codeGrid.X, codeGrid.O, fun i => (codeGrid.O_ne_X i).symm⟩

theorem lMoveEquiv_codeGrid :
    grid.LMoveEquiv (fun _ => (0 : Fin 1)) codeGrid fun _ => 0 :=
  (Move.commutation (G' := (⟨⟨![3, 10, 7, 1, 4, 9, 2, 8, 0, 6, 5],
        ![8, 3, 6, 0, 4, 10, 9, 2, 7, 5, 1],
        by decide, by decide⟩,
      ⟨![9, 2, 0, 8, 10, 6, 7, 3, 5, 4, 1],
        ![2, 10, 1, 7, 9, 8, 5, 6, 3, 0, 4],
        by decide, by decide⟩, by decide⟩ : Diagram 11))
      (by decide +kernel)).lMoveEquiv.trans <|
  (Move.commutation (G' := (⟨⟨![3, 10, 7, 1, 9, 4, 2, 8, 0, 6, 5],
        ![8, 3, 6, 0, 5, 10, 9, 2, 7, 4, 1],
        by decide, by decide⟩,
      ⟨![9, 2, 0, 8, 6, 10, 7, 3, 5, 4, 1],
        ![2, 10, 1, 7, 9, 8, 4, 6, 3, 0, 5],
        by decide, by decide⟩, by decide⟩ : Diagram 11))
      (by decide +kernel)).lMoveEquiv.trans <|
  (Move.stabilization (G' := (⟨⟨![3, 11, 8, 1, 10, 6, 4, 2, 9, 0, 7, 5],
        ![9, 3, 7, 0, 6, 11, 5, 10, 2, 8, 4, 1],
        by decide, by decide⟩,
      ⟨![10, 2, 0, 9, 7, 5, 11, 8, 3, 6, 4, 1],
        ![2, 11, 1, 8, 10, 5, 9, 4, 7, 3, 0, 6],
        by decide, by decide⟩, by decide⟩ : Diagram 12))
      (by decide +kernel)).lMoveEquiv.trans <|
  (Move.commutation (G' := (⟨⟨![3, 11, 8, 1, 10, 6, 5, 2, 9, 0, 7, 4],
        ![9, 3, 7, 0, 11, 6, 5, 10, 2, 8, 4, 1],
        by decide, by decide⟩,
      ⟨![10, 2, 0, 9, 7, 4, 11, 8, 3, 6, 5, 1],
        ![2, 11, 1, 8, 5, 10, 9, 4, 7, 3, 0, 6],
        by decide, by decide⟩, by decide⟩ : Diagram 12))
      (by decide +kernel)).lMoveEquiv.trans <|
  (Move.commutation (G' := (⟨⟨![3, 11, 8, 1, 10, 7, 5, 2, 9, 0, 6, 4],
        ![9, 3, 7, 0, 11, 6, 10, 5, 2, 8, 4, 1],
        by decide, by decide⟩,
      ⟨![10, 2, 0, 9, 6, 4, 11, 8, 3, 7, 5, 1],
        ![2, 11, 1, 8, 5, 10, 4, 9, 7, 3, 0, 6],
        by decide, by decide⟩, by decide⟩ : Diagram 12))
      (by decide +kernel)).lMoveEquiv.trans <|
  (Move.destabilization (G := (⟨⟨![3, 10, 7, 1, 9, 6, 5, 2, 8, 0, 4],
        ![9, 3, 7, 0, 10, 6, 5, 2, 8, 4, 1],
        by decide, by decide⟩,
      ⟨![9, 2, 0, 8, 5, 4, 10, 7, 3, 6, 1],
        ![2, 10, 1, 8, 5, 4, 9, 7, 3, 0, 6],
        by decide, by decide⟩, by decide⟩ : Diagram 11))
      (by decide +kernel)).lMoveEquiv.trans <|
  (Move.commutation (G' := (⟨⟨![3, 10, 7, 1, 9, 6, 5, 2, 8, 4, 0],
        ![10, 3, 7, 0, 9, 6, 5, 2, 8, 4, 1],
        by decide, by decide⟩,
      ⟨![9, 2, 0, 8, 5, 4, 10, 7, 3, 1, 6],
        ![2, 9, 1, 8, 5, 4, 10, 7, 3, 0, 6],
        by decide, by decide⟩, by decide⟩ : Diagram 11))
      (by decide +kernel)).lMoveEquiv.trans <|
  (Move.commutation (G' := (⟨⟨![3, 10, 7, 0, 9, 6, 5, 2, 8, 4, 1],
        ![3, 10, 7, 0, 9, 6, 5, 2, 8, 4, 1],
        by decide, by decide⟩,
      ⟨![9, 2, 1, 8, 5, 4, 10, 7, 3, 0, 6],
        ![9, 2, 1, 8, 5, 4, 10, 7, 3, 0, 6],
        by decide, by decide⟩, by decide⟩ : Diagram 11))
      (by decide +kernel)).lMoveEquiv.trans <|
  (Move.commutation (G' := (⟨⟨![2, 10, 7, 0, 9, 6, 5, 3, 8, 4, 1],
        ![3, 10, 0, 7, 9, 6, 5, 2, 8, 4, 1],
        by decide, by decide⟩,
      ⟨![9, 3, 1, 8, 5, 4, 10, 7, 2, 0, 6],
        ![9, 2, 8, 1, 5, 4, 10, 7, 3, 0, 6],
        by decide, by decide⟩, by decide⟩ : Diagram 11))
      (by decide +kernel)).lMoveEquiv.trans <|
  (Move.commutation (G' := (⟨⟨![2, 10, 0, 7, 9, 6, 5, 3, 8, 4, 1],
        ![2, 10, 0, 7, 9, 6, 5, 3, 8, 4, 1],
        by decide, by decide⟩,
      ⟨![9, 3, 8, 1, 5, 4, 10, 7, 2, 0, 6],
        ![9, 3, 8, 1, 5, 4, 10, 7, 2, 0, 6],
        by decide, by decide⟩, by decide⟩ : Diagram 11))
      (by decide +kernel)).lMoveEquiv.trans <|
  (Move.cyclicPermutation (G' := codeGrid)
      (by decide +kernel)).lMoveEquiv

theorem lMoveEquiv_codeGridSwap :
    codeGrid.LMoveEquiv (fun _ => (0 : Fin 1)) codeGridSwap fun _ => 0 :=
  (Move.commutation (G' := (⟨⟨![7, 1, 8, 5, 6, 3, 0, 4, 2, 10, 9],
        ![6, 1, 8, 5, 7, 3, 4, 0, 2, 10, 9],
        by decide, by decide⟩,
      ⟨![0, 6, 4, 10, 2, 7, 5, 1, 9, 8, 3],
        ![0, 7, 4, 10, 2, 6, 1, 5, 9, 8, 3],
        by decide, by decide⟩, by decide⟩ : Diagram 11))
      (by decide +kernel)).lMoveEquiv.trans <|
  (Move.commutation (G' := (⟨⟨![1, 7, 8, 5, 6, 3, 0, 4, 2, 10, 9],
        ![6, 0, 8, 5, 7, 3, 4, 1, 2, 10, 9],
        by decide, by decide⟩,
      ⟨![6, 0, 4, 10, 2, 7, 5, 1, 9, 8, 3],
        ![1, 7, 4, 10, 2, 6, 0, 5, 9, 8, 3],
        by decide, by decide⟩, by decide⟩ : Diagram 11))
      (by decide +kernel)).lMoveEquiv.trans <|
  (Move.commutation (G' := (⟨⟨![0, 7, 8, 5, 6, 3, 1, 4, 2, 10, 9],
        ![0, 6, 8, 5, 7, 3, 4, 1, 2, 10, 9],
        by decide, by decide⟩,
      ⟨![6, 1, 4, 10, 2, 7, 5, 0, 9, 8, 3],
        ![7, 1, 4, 10, 2, 6, 0, 5, 9, 8, 3],
        by decide, by decide⟩, by decide⟩ : Diagram 11))
      (by decide +kernel)).lMoveEquiv.trans <|
  (Move.commutation (G' := (⟨⟨![0, 7, 8, 4, 6, 3, 1, 5, 2, 10, 9],
        ![0, 6, 8, 5, 3, 7, 4, 1, 2, 10, 9],
        by decide, by decide⟩,
      ⟨![6, 1, 5, 10, 2, 7, 4, 0, 9, 8, 3],
        ![7, 1, 4, 10, 6, 2, 0, 5, 9, 8, 3],
        by decide, by decide⟩, by decide⟩ : Diagram 11))
      (by decide +kernel)).lMoveEquiv.trans <|
  (Move.commutation (G' := (⟨⟨![0, 7, 4, 8, 6, 3, 1, 5, 2, 10, 9],
        ![0, 6, 8, 5, 2, 7, 4, 1, 3, 10, 9],
        by decide, by decide⟩,
      ⟨![6, 1, 10, 5, 2, 7, 4, 0, 9, 8, 3],
        ![7, 1, 4, 10, 6, 3, 0, 5, 9, 8, 2],
        by decide, by decide⟩, by decide⟩ : Diagram 11))
      (by decide +kernel)).lMoveEquiv.trans <|
  (Move.stabilization (G' := (⟨⟨![0, 7, 4, 10, 8, 6, 3, 1, 5, 2, 11, 9],
        ![0, 7, 9, 6, 2, 8, 5, 1, 4, 11, 3, 10],
        by decide, by decide⟩,
      ⟨![6, 1, 11, 9, 5, 2, 7, 4, 0, 10, 8, 3],
        ![8, 1, 5, 11, 7, 4, 0, 6, 10, 3, 9, 2],
        by decide, by decide⟩, by decide⟩ : Diagram 12))
      (by decide +kernel)).lMoveEquiv.trans <|
  (Move.commutation (G' := (⟨⟨![0, 7, 4, 11, 8, 6, 3, 1, 5, 2, 10, 9],
        ![0, 7, 9, 6, 2, 8, 5, 1, 4, 11, 10, 3],
        by decide, by decide⟩,
      ⟨![6, 1, 10, 9, 5, 2, 7, 4, 0, 11, 8, 3],
        ![8, 1, 5, 11, 7, 4, 0, 6, 10, 3, 2, 9],
        by decide, by decide⟩, by decide⟩ : Diagram 12))
      (by decide +kernel)).lMoveEquiv.trans <|
  (Move.commutation (G' := (⟨⟨![0, 7, 4, 11, 9, 6, 3, 1, 5, 2, 10, 8],
        ![0, 7, 9, 6, 2, 8, 5, 1, 11, 4, 10, 3],
        by decide, by decide⟩,
      ⟨![6, 1, 10, 8, 5, 2, 7, 4, 0, 11, 9, 3],
        ![8, 1, 5, 11, 7, 4, 0, 6, 3, 10, 2, 9],
        by decide, by decide⟩, by decide⟩ : Diagram 12))
      (by decide +kernel)).lMoveEquiv.trans <|
  (Move.destabilization (G := (⟨⟨![0, 7, 4, 10, 9, 6, 3, 1, 5, 2, 8],
        ![0, 7, 9, 6, 2, 8, 5, 1, 10, 4, 3],
        by decide, by decide⟩,
      ⟨![6, 1, 9, 8, 5, 2, 7, 4, 0, 10, 3],
        ![8, 1, 5, 10, 7, 4, 0, 6, 3, 2, 9],
        by decide, by decide⟩, by decide⟩ : Diagram 11))
      (by decide +kernel)).lMoveEquiv.trans <|
  (Move.commutation (G' := (⟨⟨![0, 7, 4, 10, 9, 6, 3, 1, 5, 8, 2],
        ![0, 7, 10, 6, 2, 8, 5, 1, 9, 4, 3],
        by decide, by decide⟩,
      ⟨![6, 1, 9, 8, 5, 2, 7, 4, 0, 3, 10],
        ![8, 1, 5, 9, 7, 4, 0, 6, 3, 2, 10],
        by decide, by decide⟩, by decide⟩ : Diagram 11))
      (by decide +kernel)).lMoveEquiv.trans <|
  (Move.stabilization (G' := (⟨⟨![0, 7, 4, 11, 10, 6, 3, 1, 5, 8, 9, 2],
        ![0, 7, 11, 6, 2, 8, 5, 1, 9, 10, 4, 3],
        by decide, by decide⟩,
      ⟨![6, 1, 9, 8, 5, 2, 7, 4, 0, 3, 10, 11],
        ![8, 1, 5, 9, 7, 4, 0, 6, 3, 2, 10, 11],
        by decide, by decide⟩, by decide⟩ : Diagram 12))
      (by decide +kernel)).lMoveEquiv.trans <|
  (Move.commutation (G' := (⟨⟨![0, 7, 4, 11, 10, 6, 3, 1, 5, 9, 8, 2],
        ![0, 7, 11, 6, 2, 8, 5, 1, 10, 9, 4, 3],
        by decide, by decide⟩,
      ⟨![6, 1, 8, 9, 5, 2, 7, 4, 0, 3, 10, 11],
        ![8, 1, 5, 9, 7, 4, 0, 6, 2, 3, 10, 11],
        by decide, by decide⟩, by decide⟩ : Diagram 12))
      (by decide +kernel)).lMoveEquiv.trans <|
  (Move.commutation (G' := (⟨⟨![0, 7, 4, 10, 11, 6, 3, 1, 5, 9, 8, 2],
        ![0, 7, 11, 6, 2, 8, 5, 1, 10, 9, 3, 4],
        by decide, by decide⟩,
      ⟨![6, 1, 8, 9, 5, 2, 7, 4, 0, 3, 11, 10],
        ![8, 1, 5, 9, 7, 4, 0, 6, 2, 3, 11, 10],
        by decide, by decide⟩, by decide⟩ : Diagram 12))
      (by decide +kernel)).lMoveEquiv.trans <|
  (Move.destabilization (G := (⟨⟨![0, 7, 4, 10, 6, 3, 1, 5, 9, 8, 2],
        ![0, 6, 10, 5, 2, 7, 4, 1, 9, 8, 3],
        by decide, by decide⟩,
      ⟨![6, 1, 8, 5, 2, 7, 4, 0, 3, 10, 9],
        ![7, 1, 4, 8, 6, 3, 0, 5, 2, 10, 9],
        by decide, by decide⟩, by decide⟩ : Diagram 11))
      (by decide +kernel)).lMoveEquiv.trans <|
  (Move.commutation (G' := (⟨⟨![0, 7, 4, 10, 6, 2, 1, 5, 9, 8, 3],
        ![0, 6, 5, 10, 2, 7, 4, 1, 9, 8, 3],
        by decide, by decide⟩,
      ⟨![6, 1, 8, 5, 3, 7, 4, 0, 2, 10, 9],
        ![7, 1, 8, 4, 6, 3, 0, 5, 2, 10, 9],
        by decide, by decide⟩, by decide⟩ : Diagram 11))
      (by decide +kernel)).lMoveEquiv.trans <|
  (Move.commutation (G' := (⟨⟨![0, 7, 4, 10, 2, 6, 1, 5, 9, 8, 3],
        ![0, 6, 4, 10, 2, 7, 5, 1, 9, 8, 3],
        by decide, by decide⟩,
      ⟨![6, 1, 8, 5, 7, 3, 4, 0, 2, 10, 9],
        ![7, 1, 8, 5, 6, 3, 0, 4, 2, 10, 9],
        by decide, by decide⟩, by decide⟩ : Diagram 11))
      (by decide +kernel)).lMoveEquiv.trans <|
  (Move.commutation (G' := codeGridSwap)
      (by decide +kernel)).lMoveEquiv

/-- The columns of the diagram with the picture of the code lie on one component. -/
theorem codeGrid_comp_eq (i j : Fin 11) : codeGrid.comp i = codeGrid.comp j := by
  have h : ∀ j : Fin 11, ∃ k : Fin 11, (codeGrid.next ^ (k : ℕ)) 0 = j := by decide +kernel
  have h' : ∀ j, codeGrid.comp 0 = codeGrid.comp j := fun j => by
    obtain ⟨k, hk⟩ := h j
    exact Quotient.sound ⟨((k : ℕ) : ℤ), by rw [zpow_natCast]; exact hk⟩
  rw [← h' i, ← h' j]

/-- The columns of the oppositely directed diagram lie on one component. -/
theorem codeGridSwap_comp_eq (i j : Fin 11) : codeGridSwap.comp i = codeGridSwap.comp j := by
  have h : ∀ j : Fin 11, ∃ k : Fin 11, (codeGridSwap.next ^ (k : ℕ)) 0 = j := by
    decide +kernel
  have h' : ∀ j, codeGridSwap.comp 0 = codeGridSwap.comp j := fun j => by
    obtain ⟨k, hk⟩ := h j
    exact Quotient.sound ⟨((k : ℕ) : ℤ), by rw [zpow_natCast]; exact hk⟩
  rw [← h' i, ← h' j]

/-- The least level of the diagram of the code with a class is `0`. -/
theorem hasHatCycle_codeGrid (i : Fin 11) :
    codeGrid.HasHatCycle i 0 ∧ ¬ codeGrid.HasHatCycle i (-1) := by
  have h := (hat_iff_of_lMoveEquiv lMoveEquiv_codeGrid grid_comp_eq codeGrid_comp_eq 5 i).1
  exact ⟨(h 0).1 (hasHatCycle_grid_zero 5), fun h' =>
    not_hasHatCycle_grid_neg_one 5 ((h _).2 h')⟩

/-- The least level of the oppositely directed diagram with a class is `0`. -/
theorem hasHatCycle_codeGridSwap (i : Fin 11) :
    codeGridSwap.HasHatCycle i 0 ∧ ¬ codeGridSwap.HasHatCycle i (-1) := by
  have h := (hat_iff_of_lMoveEquiv lMoveEquiv_codeGridSwap codeGrid_comp_eq codeGridSwap_comp_eq
    5 i).1
  exact ⟨(h 0).1 (hasHatCycle_codeGrid 5).1, fun h' => (hasHatCycle_codeGrid 5).2 ((h _).2 h')⟩

end Knot.TrefoilDouble
