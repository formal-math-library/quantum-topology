/-
The grid τ-invariant through `Ĉ(G)` of a grid diagram of grid number three of the unknot: the
value 0, from a bit-mask certificate.
-/
import Canon.Lemmas.Grid.MaskCertificate
import Canon.Lemmas.Grid.NonTorsion

/-!
# The grid `τ`-invariant through `Ĉ(G)`: the unknot of grid number three

For the grid diagram `Grid.Diagram.unknotThree` and every column `i`, the levels of the
Alexander filtration of the grid complex over the field with two elements that have a chain
which is a cycle and not a boundary modulo `U_i` (`Grid.Diagram.HasHatCycle`) are the integers
`k ≥ 0` (`Grid.Diagram.hasHatCycle_unknotThree_iff`).  So the grid `τ`-invariant of this diagram
through `Ĉ(G)` is `0`, whichever variable is set to zero.

The proof evaluates a certificate in the sense of `Canon/Lemmas/Grid/MaskCertificate.lean`.
The grid states are numbered by `Grid.permRank`, a combination of states over the field with two
elements is a natural number read as a bit mask, and a linear map is the list of the masks of
the images of the states.  The tables `D` and `Φ j` of the maps counting the empty rectangles
without `O`, and with the `O` of the column `j` only, are checked against the diagram; the
tables `h`, `π`, `L i j`, `K i` satisfy `1 = D h + h D + π`, `π D = 0` and, on the states of
Alexander grading at most `-1`, `π = ∑ j ≠ i, L i j π Φ j + K i D`.  For every column `i`, a
sum of grid states of Alexander grading at most `0` is killed by the maps counting the empty
rectangles without the `O` of the column `i`, and is not killed by `π`.
-/

namespace Grid

namespace Diagram

/-- The table of the map counting the empty rectangles without `O` of `Grid.Diagram.unknotThree`:
the masks of the images of the grid states, in the order of `Grid.permRank`. -/
def unknotThreeHatTD : List ℕ :=
  [0, 0, 0, 38, 38, 0]

/-- The table of the map counting the empty rectangles of `Grid.Diagram.unknotThree` that contain
the `O` of the column `0` and no other `O`. -/
def unknotThreeHatTPhi0 : List ℕ :=
  [4, 24, 0, 0, 0, 24]

/-- The table of the map counting the empty rectangles of `Grid.Diagram.unknotThree` that contain
the `O` of the column `1` and no other `O`. -/
def unknotThreeHatTPhi1 : List ℕ :=
  [2, 0, 24, 0, 0, 24]

/-- The table of the map counting the empty rectangles of `Grid.Diagram.unknotThree` that contain
the `O` of the column `2` and no other `O`. -/
def unknotThreeHatTPhi2 : List ℕ :=
  [32, 24, 24, 0, 0, 0]

/-- The tables of the maps counting the empty rectangles of `Grid.Diagram.unknotThree` with one `O`,
by the column of that `O`. -/
def unknotThreeHatTPhi : Fin 3 → List ℕ :=
  ![unknotThreeHatTPhi0, unknotThreeHatTPhi1, unknotThreeHatTPhi2]

/-- The table of a map `h` with `1 = D h + h D + π` for `Grid.Diagram.unknotThree`. -/
def unknotThreeHatTh : List ℕ :=
  [0, 0, 0, 0, 0, 8]

/-- The table of a map `π` with `1 = D h + h D + π` and `π D = 0` for `Grid.Diagram.unknotThree`. -/
def unknotThreeHatTpi : List ℕ :=
  [1, 2, 4, 0, 24, 6]

/-- The table of the map `L 0 1` of the certificate of `Grid.Diagram.unknotThree`. -/
def unknotThreeHatTL01 : List ℕ :=
  [0, 0, 0, 0, 6, 0]

/-- The table of the map `L 0 2` of the certificate of `Grid.Diagram.unknotThree`. -/
def unknotThreeHatTL02 : List ℕ :=
  [0, 0, 1, 0, 2, 0]

/-- The table of the map `K 0` of the certificate of `Grid.Diagram.unknotThree`. -/
def unknotThreeHatTK0 : List ℕ :=
  [0, 0, 0, 0, 0, 0]

/-- The table of the map `L 1 0` of the certificate of `Grid.Diagram.unknotThree`. -/
def unknotThreeHatTL10 : List ℕ :=
  [0, 0, 0, 0, 6, 0]

/-- The table of the map `L 1 2` of the certificate of `Grid.Diagram.unknotThree`. -/
def unknotThreeHatTL12 : List ℕ :=
  [0, 0, 1, 0, 4, 0]

/-- The table of the map `K 1` of the certificate of `Grid.Diagram.unknotThree`. -/
def unknotThreeHatTK1 : List ℕ :=
  [0, 0, 0, 0, 0, 0]

/-- The table of the map `L 2 0` of the certificate of `Grid.Diagram.unknotThree`. -/
def unknotThreeHatTL20 : List ℕ :=
  [0, 0, 0, 0, 2, 0]

/-- The table of the map `L 2 1` of the certificate of `Grid.Diagram.unknotThree`. -/
def unknotThreeHatTL21 : List ℕ :=
  [0, 1, 0, 0, 4, 0]

/-- The table of the map `K 2` of the certificate of `Grid.Diagram.unknotThree`. -/
def unknotThreeHatTK2 : List ℕ :=
  [0, 0, 0, 0, 0, 0]

/-- The tables of the maps `L i j` of the certificate of `Grid.Diagram.unknotThree`; the entry at
`(i, i)` is not used. -/
def unknotThreeHatTL : Fin 3 → Fin 3 → List ℕ :=
  ![![[], unknotThreeHatTL01, unknotThreeHatTL02],
    ![unknotThreeHatTL10, [], unknotThreeHatTL12],
    ![unknotThreeHatTL20, unknotThreeHatTL21, []]]

/-- The tables of the maps `K i` of the certificate of `Grid.Diagram.unknotThree`. -/
def unknotThreeHatTK : Fin 3 → List ℕ :=
  ![unknotThreeHatTK0, unknotThreeHatTK1, unknotThreeHatTK2]

/-- The mask of the grid states of `Grid.Diagram.unknotThree` of Alexander grading at most `-1`. -/
def unknotThreeHatLow : ℕ :=
  47

/-- For every column `i`, grid states of `Grid.Diagram.unknotThree` of Alexander grading at most `0`
whose sum is killed by the maps counting the empty rectangles without the `O` of the column `i`. -/
def unknotThreeHatCycle : Fin 3 → List (Equiv.Perm (Fin 3)) :=
  fun _ => [⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩,
    ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩]

/-- For every column `i`, a grid state of `Grid.Diagram.unknotThree` at which the image under `π` of
the sum of the states of `Grid.Diagram.unknotThreeHatCycle i` has a non-zero coefficient. -/
def unknotThreeHatWitness : Fin 3 → Equiv.Perm (Fin 3) :=
  fun _ => ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩

set_option maxRecDepth 100000 in
/-- The table `D` of `Grid.Diagram.unknotThree` is the map counting the empty rectangles without
`O`. -/
theorem unknotThreeHat_rectMask_empty (x : Equiv.Perm (Fin 3)) :
    unknotThree.rectMask ∅ x = unknotThreeHatTD.getD (permRank x) 0 := by
  revert x
  decide +kernel

set_option maxRecDepth 100000 in
/-- The tables `Φ j` of `Grid.Diagram.unknotThree` are the maps counting the empty rectangles with
the `O` of the column `j` only. -/
theorem unknotThreeHat_rectMask_singleton (j : Fin 3) (x : Equiv.Perm (Fin 3)) :
    unknotThree.rectMask {j} x = (unknotThreeHatTPhi j).getD (permRank x) 0 := by
  revert j x
  decide +kernel

set_option maxRecDepth 100000 in
/-- The tables of `Grid.Diagram.unknotThree` satisfy `1 = D h + h D + π`. -/
theorem unknotThreeHat_splitting :
    ∀ r < 6, 2 ^ r =
      applyTable 6 unknotThreeHatTD (unknotThreeHatTh.getD r 0) ^^^
        applyTable 6 unknotThreeHatTh (unknotThreeHatTD.getD r 0) ^^^ unknotThreeHatTpi.getD r 0 :=
          by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The tables of `Grid.Diagram.unknotThree` satisfy `π D = 0`. -/
theorem unknotThreeHat_pi_boundary :
    ∀ r < 6, applyTable 6 unknotThreeHatTpi (unknotThreeHatTD.getD r 0) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The tables of `Grid.Diagram.unknotThree` satisfy `π = ∑ j ≠ i, L i j π Φ j + K i D` on the
states of Alexander grading at most `-1`. -/
theorem unknotThreeHat_low_identity (i : Fin 3) :
    ∀ r < 6, unknotThreeHatLow.testBit r = true →
      unknotThreeHatTpi.getD r 0 =
        xorSum ((List.finRange 3).filter fun j => j ≠ i)
            (fun j => applyTable 6 (unknotThreeHatTL i j)
              (applyTable 6 unknotThreeHatTpi ((unknotThreeHatTPhi j).getD r 0))) ^^^
          applyTable 6 (unknotThreeHatTK i) (unknotThreeHatTD.getD r 0) := by
  revert i
  decide +kernel

set_option maxRecDepth 100000 in
/-- The sum of the states of `Grid.Diagram.unknotThreeHatCycle i` is killed by the maps counting the
empty rectangles without the `O` of the column `i`. -/
theorem unknotThreeHat_cycle (i : Fin 3) :
    ∀ s : Finset (Fin 3), i ∉ s →
      xorSum (unknotThreeHatCycle i) (fun x => unknotThree.rectMask s x) = 0 := by
  revert i
  decide +kernel

set_option maxRecDepth 100000 in
/-- The image under `π` of the sum of the states of `Grid.Diagram.unknotThreeHatCycle i` has a non-
zero coefficient at `Grid.Diagram.unknotThreeHatWitness i`. -/
theorem unknotThreeHat_cycle_pi (i : Fin 3) :
    (xorSum (unknotThreeHatCycle i) fun x =>
      unknotThreeHatTpi.getD (permRank x) 0).testBit
        (permRank (unknotThreeHatWitness i)) = true := by
  revert i
  decide +kernel

set_option maxRecDepth 100000 in
/-- All the columns of `Grid.Diagram.unknotThree` lie on one component. -/
theorem unknotThreeHat_comp_eq (i j : Fin 3) :
    unknotThree.comp j = unknotThree.comp i := by
  revert i j
  decide +kernel

set_option maxRecDepth 100000 in
/-- The states of `Grid.Diagram.unknotThree` of Alexander grading at most `-1` have their bit set in
the mask `Grid.Diagram.unknotThreeHatLow`. -/
theorem unknotThreeHat_low_testBit (x : Equiv.Perm (Fin 3))
    (h : ∀ comp, unknotThree.alexander x comp ≤ ((-1 : ℤ) : ℚ)) :
    unknotThreeHatLow.testBit (permRank x) = true := by
  revert x
  decide +kernel

set_option maxRecDepth 100000 in
/-- The states of `Grid.Diagram.unknotThreeHatCycle i` have Alexander grading at most `0`. -/
theorem unknotThreeHat_cycle_alexander (i : Fin 3) :
    ∀ x ∈ unknotThreeHatCycle i, ∀ comp,
      unknotThree.alexander x comp ≤ ((0 : ℤ) : ℚ) := by
  revert i
  decide +kernel

/-- Every chain of the level `-1` of the Alexander filtration of `Grid.Diagram.unknotThree` that is
a cycle modulo `U_i` is a boundary modulo `U_i`, for every column `i`. -/
theorem unknotThreeHat_not_hasHatCycle (i : Fin 3) : ¬ unknotThree.HasHatCycle i (-1) :=
  unknotThree.not_hasHatCycle_of_tables i (-1) 6 unknotThreeHatTD unknotThreeHatTh unknotThreeHatTpi
    (unknotThreeHatTK i) unknotThreeHatTPhi (unknotThreeHatTL i) unknotThreeHatLow
    permRank_injective_three permRank_lt_three card_perm_fin_three
    (fun j => unknotThreeHat_comp_eq i j) unknotThreeHat_rectMask_empty
    (fun j _ => unknotThreeHat_rectMask_singleton j) unknotThreeHat_low_testBit
    unknotThreeHat_splitting unknotThreeHat_pi_boundary (unknotThreeHat_low_identity i)

/-- Some chain of the level `0` of the Alexander filtration of `Grid.Diagram.unknotThree` is a cycle
and not a boundary modulo `U_i`, for every column `i`. -/
theorem unknotThreeHat_hasHatCycle (i : Fin 3) : unknotThree.HasHatCycle i 0 :=
  unknotThree.hasHatCycle_of_tables i 0 6 unknotThreeHatTD unknotThreeHatTpi (unknotThreeHatCycle i)
    (unknotThreeHatWitness i) permRank_injective_three permRank_lt_three card_perm_fin_three
    unknotThreeHat_rectMask_empty unknotThreeHat_pi_boundary (unknotThreeHat_cycle_alexander i)
    (unknotThreeHat_cycle i) (unknotThreeHat_cycle_pi i)

/-- **The levels of a grid diagram of grid number three of the unknot.** For the grid diagram
`Grid.Diagram.unknotThree` and every column `i`, the levels of the Alexander filtration with a
chain that is a cycle and not a boundary modulo `U_i` are the integers `k ≥ 0`: the grid
`τ`-invariant of this diagram through `Ĉ(G)` is `0`, whichever variable is set to zero. -/
theorem hasHatCycle_unknotThree_iff (i : Fin 3) (k : ℤ) : unknotThree.HasHatCycle i k ↔ 0 ≤ k :=
  hasHatCycle_iff_le (unknotThreeHat_hasHatCycle i) (unknotThreeHat_not_hasHatCycle i) (by decide) k

end Diagram

end Grid
