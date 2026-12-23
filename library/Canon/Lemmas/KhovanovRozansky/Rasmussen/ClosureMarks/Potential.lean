/-
The potentials of the factors of the level wiring of a closed braid add up to zero.
-/
import Canon.Lemmas.KhovanovRozansky.Rasmussen.CubeHomology
import Canon.Lemmas.KhovanovRozansky.Moves.MultiContract

/-!
# The potential of the level wiring

The level wiring of the closed braid of a word `w` on `m` strands has the crossing of every
letter, an arc through the level of the letter at every position at which it does not cross,
and the closing arcs.  The factors of a letter have together the potential of the level below
the letter minus the potential of the level above it, so the sum over the letters telescopes,
and the closing arcs cancel what is left.

## Main results

* `KhovanovRozansky.Rasmussen.levelPower`: the sum of the powers `xⁿ⁺¹` of the variables of the
  marks at a level.
* `KhovanovRozansky.Rasmussen.crossingPotential_add_sum`: the potential of the factors of a
  letter.
* `KhovanovRozansky.Rasmussen.wiringPiece_levelCodes_fst`: the potential of the level wiring is
  zero.
-/

open MatrixFactorization

namespace KhovanovRozansky

namespace Rasmussen

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The sum of the powers `xⁿ⁺¹` of the variables of the marks at the level `l`. -/
noncomputable def levelPower (l : Fin (w.length + 1)) : MvPolynomial (Mark w) ℚ :=
  ∑ s : Fin m, MvPolynomial.X (toLex (l, s)) ^ (n + 1)

/-- The sum of a function over the list of the indices that satisfy a predicate is the sum over
the finite set of these indices. -/
theorem sum_map_filter_finRange {M : Type*} [AddCommMonoid M] (P : Fin m → Prop)
    [DecidablePred P] (f : Fin m → M) :
    (((List.finRange m).filter fun s => P s).map f).sum = ∑ s ∈ Finset.univ.filter P, f s := by
  rw [← List.sum_toFinset f ((List.nodup_finRange m).filter _)]
  congr 1
  ext s
  simp

/-- The crossing of a letter and the arcs at the positions at which it does not cross have
together the potential of the level below the letter minus that of the level above it. -/
theorem crossingPotential_add_sum (j : Fin w.length) :
    crossingPotential n (below w j (rightPos (w.get j).1)) (below w j (leftPos (w.get j).1))
        (above w j (leftPos (w.get j).1)) (above w j (rightPos (w.get j).1)) +
      ((((List.finRange m).filter fun s =>
        s ≠ leftPos (w.get j).1 ∧ s ≠ rightPos (w.get j).1).map fun s =>
          PieceCode.arc (above w j s) (below w j s)).map (PieceCode.potential n)).sum =
      levelPower n w j.succ - levelPower n w j.castSucc := by
  have hLR : leftPos (w.get j).1 ≠ rightPos (w.get j).1 := fun h => by
    have h' := congrArg Fin.val h
    simp [leftPos, rightPos] at h'
  have hsplit : levelPower n w j.succ - levelPower n w j.castSucc =
      ∑ s : Fin m, (MvPolynomial.X (below w j s) ^ (n + 1) -
        MvPolynomial.X (above w j s) ^ (n + 1)) := by
    rw [levelPower, levelPower, ← Finset.sum_sub_distrib]
    rfl
  have hnot : (Finset.univ.filter fun s : Fin m =>
      ¬ (s ≠ leftPos (w.get j).1 ∧ s ≠ rightPos (w.get j).1)) =
      {leftPos (w.get j).1, rightPos (w.get j).1} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  rw [List.map_map, sum_map_filter_finRange
      (fun s => s ≠ leftPos (w.get j).1 ∧ s ≠ rightPos (w.get j).1), hsplit,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun s => s ≠ leftPos (w.get j).1 ∧ s ≠ rightPos (w.get j).1), hnot, Finset.sum_pair hLR]
  simp only [crossingPotential, Function.comp_apply, PieceCode.potential]
  ring

/-- The potentials of the factors of the level wiring add up to zero: the sum telescopes along
the levels, and the closing arcs cancel the difference between the last level and level `0`. -/
theorem wiringPiece_levelCodes_fst : (wiringPiece n (levelCodes w)).1 = 0 := by
  have hA : ((List.ofFn fun j : Fin w.length =>
      PieceCode.crossing (!(w.get j).2)
        (below w j (rightPos (w.get j).1)) (below w j (leftPos (w.get j).1))
        (above w j (leftPos (w.get j).1)) (above w j (rightPos (w.get j).1))).map
      (PieceCode.potential n)).sum = ∑ j : Fin w.length,
      crossingPotential n (below w j (rightPos (w.get j).1)) (below w j (leftPos (w.get j).1))
        (above w j (leftPos (w.get j).1)) (above w j (rightPos (w.get j).1)) := by
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  have hB : ((((List.finRange w.length).flatMap fun j =>
      ((List.finRange m).filter fun s =>
        s ≠ leftPos (w.get j).1 ∧ s ≠ rightPos (w.get j).1).map fun s =>
          PieceCode.arc (above w j s) (below w j s))).map (PieceCode.potential n)).sum =
      ∑ j : Fin w.length, ((((List.finRange m).filter fun s =>
        s ≠ leftPos (w.get j).1 ∧ s ≠ rightPos (w.get j).1).map fun s =>
          PieceCode.arc (above w j s) (below w j s)).map (PieceCode.potential n)).sum := by
    rw [List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map, List.map_map,
      Fin.sum_univ_def]
    rfl
  have hC : (((List.finRange m).map fun s =>
      PieceCode.arc (toLex (Fin.last w.length, s)) (toLex ((0 : Fin (w.length + 1)), s))).map
      (PieceCode.potential n)).sum = levelPower n w 0 - levelPower n w (Fin.last w.length) := by
    rw [List.map_map, ← Fin.sum_univ_def, levelPower, levelPower, ← Finset.sum_sub_distrib]
    rfl
  rw [wiringPiece_fst, levelCodes, List.map_append, List.map_append, List.sum_append,
    List.sum_append, hA, hB, hC, ← Finset.sum_add_distrib]
  simp only [crossingPotential_add_sum]
  have htel : ∑ j : Fin w.length, (levelPower n w j.succ - levelPower n w j.castSucc) =
      levelPower n w (Fin.last w.length) - levelPower n w 0 := by
    rw [Finset.sum_sub_distrib]
    have h := (Fin.sum_univ_succ fun l => levelPower n w l).symm.trans
      (Fin.sum_univ_castSucc fun l => levelPower n w l)
    linear_combination h
  rw [htel]
  ring

end Rasmussen

end KhovanovRozansky
