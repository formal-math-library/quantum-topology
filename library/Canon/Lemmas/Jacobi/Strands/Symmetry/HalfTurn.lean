/-
The series of a half turn of two strands.
-/
import Canon.Lemmas.Jacobi.Strands.BraidWord.Letters
import Canon.Lemmas.Jacobi.Strands.ChordImage
import Canon.Lemmas.Jacobi.Strands.Collision.Moves
import Canon.Lemmas.Jacobi.Strands.GroupLike
import Canon.Lemmas.Jacobi.Strands.Symmetry.TwoLines
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# A half turn of two strands

A half turn of two lines is two quarter turns.  Twice the logarithm of its image among chord
diagrams begins with the chord and does not change when the strands are exchanged.  The clockwise
half turn has the inverse holonomy.

## Main definitions

* `Jacobi.Strands.halfTurnLog`: twice the logarithm of the image of the half turn.

## Main results

* `Jacobi.Strands.component_one_halfTurnLog`
* `Jacobi.Strands.pull_swap_halfTurnLog`
* `Jacobi.Strands.exp_half_halfTurnLog`
* `Jacobi.Strands.halfTurn_two_mul_clockwise`

This file contains lemmas and auxiliary definitions only.
-/

open StrandChord GradedCompletion Jacobi.StrandResolution Braid

noncomputable section

namespace StrandChord

/-- The chord between two strands does not change when every strand is turned. -/
theorem Diagram.glue_turnAll_chord {ι : Type*} [DecidableEq ι] {i j : ι} (h : i ≠ j) :
    (Diagram.chord i j).glue (fun x : ι => (x, 0)) (fun _ => true) = Diagram.chord i j := by
  have hv : Raw.IsValid ({s((i, 0), (j, 0))} : Finset (Sym2 (ι × ℕ))) :=
    Raw.isValid_singleton (fun e => h (Prod.mk.inj e).1)
  conv_lhs => rw [Diagram.chord_eq_ofRaw h]
  rw [Diagram.glue_ofRaw hv (fun _ _ e => (Prod.mk.inj e).1) _ (φ := id) (fun _ _ => rfl)
      (fun _ _ _ _ _ e => absurd e (lt_irrefl 0)) ?_, Sym2.map_id, Finset.image_id,
    ← Diagram.chord_eq_ofRaw h]
  intro x hx y hy _ hlt
  rw [Raw.points_singleton, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> exact absurd hlt (lt_irrefl 0)

end StrandChord

namespace Jacobi.Strands

/-- Both quarters of the half turn have the holonomy of the quarter turn. -/
theorem halfTurn_two_eq : halfTurn 2 ((0 : Fin 1), true) =
    holonomy quarterFeet quarterMotion 0 1 * holonomy quarterFeet quarterMotion 0 1 := by
  have e1 : segment quarterFeet ![0, ![0, 1]] = holonomy quarterFeet quarterMotion 0 1 := by
    rw [segment]
    congr 1
    funext i j
    fin_cases i <;> fin_cases j <;> simp [quarterFeet, quarterMotion]
  have e2 : segment ![0, ![0, 1]] ![0, ![-1, 0]] = holonomy quarterFeet quarterMotion 0 1 := by
    rw [← holonomy_quarterTurn_next, segment]
    congr 1
    funext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [halfTurn]
  congr 1
  · rw [← e1]
    refine segment_congr_move one_pos 0 ![2⁻¹, -2⁻¹] ?_ ?_ <;>
      intro i j <;> fin_cases i <;> fin_cases j <;>
      simp [lineFeet, turnFeet, quarterFeet] <;> norm_num
  · rw [← e2]
    refine segment_congr_move one_pos ![2⁻¹, -2⁻¹] ![1, 0] ?_ ?_ <;>
      intro i j <;> fin_cases i <;> fin_cases j <;>
      simp [lineFeet, turnFeet, BraidGroup.adjSwap] <;> norm_num

/-- **The clockwise half turn is the inverse.** -/
theorem halfTurn_two_mul_clockwise :
    halfTurn 2 ((0 : Fin 1), true) * halfTurn 2 ((0 : Fin 1), false) = 1 := by
  have e1 : segment (lineFeet 2) (turnFeet 2 ((0 : Fin 1), false)) =
      segment (lineFeet 2 ∘ BraidGroup.adjSwap 2 (0 : Fin 1))
        (turnFeet 2 ((0 : Fin 1), true)) := by
    rw [← segment_rotate Real.pi (lineFeet 2)]
    refine (segment_congr_move one_pos ![-1, 0] ![-1, 0] ?_ ?_) <;>
      intro i j <;> fin_cases i <;> fin_cases j <;>
      simp [lineFeet, turnFeet, planeMap, BraidGroup.adjSwap] <;> norm_num
  have e2 : segment (turnFeet 2 ((0 : Fin 1), false))
      (lineFeet 2 ∘ BraidGroup.adjSwap 2 (0 : Fin 1)) =
        segment (turnFeet 2 ((0 : Fin 1), true)) (lineFeet 2) := by
    rw [← segment_rotate Real.pi (turnFeet 2 ((0 : Fin 1), false))]
    refine (segment_congr_move one_pos ![-1, 0] ![-1, 0] ?_ ?_) <;>
      intro i j <;> fin_cases i <;> fin_cases j <;>
      simp [lineFeet, turnFeet, planeMap, BraidGroup.adjSwap] <;> norm_num
  rw [halfTurn, halfTurn, e1, e2, mul_assoc,
    ← mul_assoc (segment (turnFeet 2 ((0 : Fin 1), true))
      (lineFeet 2 ∘ BraidGroup.adjSwap 2 (0 : Fin 1))),
    segment_mul_symm, one_mul, segment_mul_symm]

/-- The terms of the half turn are symmetric in the two lines. -/
theorem map_strandPull_swap_halfTurn :
    GradedCompletion.map (strandPull ℝ ![some 1, some 0])
      (strandPull_mem_degreePart ![some 1, some 0]) (halfTurn 2 ((0 : Fin 1), true)) =
        halfTurn 2 ((0 : Fin 1), true) := by
  rw [halfTurn_two_eq, map_mul]
  have e : GradedCompletion.map (strandPull ℝ ![some 1, some 0])
      (strandPull_mem_degreePart ![some 1, some 0]) (holonomy quarterFeet quarterMotion 0 1) =
        holonomy quarterFeet quarterMotion 0 1 :=
    GradedCompletion.ext fun d => by
      rw [component_map, component_holonomy,
        show (![some 1, some 0] : Fin 2 → Option (Fin 2)) =
          fun x => some (Equiv.swap (0 : Fin 2) 1 x) from funext (by decide)]
      exact strandPull_swap_holonomyTerm _ _ d 0 1
  rw [e]

/-- The term of degree `0` of the half turn is one. -/
theorem component_zero_halfTurn : component _ 0 (halfTurn 2 ((0 : Fin 1), true)) = 1 := by
  rw [halfTurn_two_eq, component_zero_mul, component_holonomy, holonomyTerm_zero, one_mul]

/-- The half turn is half the chord in degree one. -/
theorem component_one_halfTurn :
    component _ 1 (halfTurn 2 ((0 : Fin 1), true)) = (1 / 2 : ℝ) • twoLineChord.value := by
  rw [halfTurn_two_eq, component_mul, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]
  simp only [component_holonomy, holonomyTerm_zero, zero_add, one_mul, mul_one]
  rw [holonomyTerm_one_quarterTurn, ← add_smul]
  norm_num

/-- Reading the chord between two lines downwards gives the chord of the two strands. -/
theorem downEquiv_symm_value_twoLineChord :
    (downEquiv ℝ (Fin 2)).symm twoLineChord.value =
      ChordAlgebra.of ℝ (Fin 2) (StrandChord.Diagram.chord 0 1) := by
  rw [LinearEquiv.symm_apply_eq, downEquiv_apply, turnAll_of,
    StrandChord.Diagram.glue_turnAll_chord (by decide)]
  exact value_twoLineChord

/-- Twice the logarithm of the image of the half turn. -/
def halfTurnLog : CompletedChordAlgebra ℂ (Fin 2) :=
  (2 : ℂ) • log (chordImage ℂ (Fin 2) (halfTurn 2 ((0 : Fin 1), true)))

/-- The image of the half turn begins with one. -/
theorem component_zero_chordImage_halfTurn :
    component (ChordAlgebra.degreePart ℂ (Fin 2)) 0
        (chordImage ℂ (Fin 2) (halfTurn 2 ((0 : Fin 1), true))) = 1 := by
  rw [component_chordImage, component_zero_halfTurn, ← downEquiv_one,
    LinearEquiv.symm_apply_apply, map_one]

/-- There is no term of degree `0`. -/
theorem component_zero_halfTurnLog :
    component (ChordAlgebra.degreePart ℂ (Fin 2)) 0 halfTurnLog = 0 := by
  rw [halfTurnLog, map_smul, component_zero_log, smul_zero]

/-- **The series begins with the chord.** -/
theorem component_one_halfTurnLog :
    component (ChordAlgebra.degreePart ℂ (Fin 2)) 1 halfTurnLog =
      ChordAlgebra.of ℂ (Fin 2) (StrandChord.Diagram.chord 0 1) := by
  rw [halfTurnLog, map_smul, component_one_log, component_chordImage, component_one_halfTurn,
    map_smul, downEquiv_symm_value_twoLineChord, ChordAlgebra.baseChange_smul_of, smul_smul]
  norm_num

/-- **The series does not change when the strands are exchanged.** -/
theorem pull_swap_halfTurnLog :
    CompletedChordAlgebra.pull ℂ ![some 1, some 0] halfTurnLog = halfTurnLog := by
  rw [halfTurnLog, map_smul]
  congr 1
  conv_rhs => rw [← map_strandPull_swap_halfTurn, ← pull_chordImage]
  exact map_log _ _ _

/-- Half the series is the logarithm of the image of the half turn. -/
theorem half_smul_halfTurnLog :
    algebraMap ℚ ℂ 2⁻¹ • halfTurnLog = log
        (chordImage ℂ (Fin 2) (halfTurn 2 ((0 : Fin 1), true))) := by
  rw [halfTurnLog, smul_smul]
  norm_num

/-- **The exponential of half the series is the half turn.** -/
theorem exp_half_halfTurnLog :
    exp (algebraMap ℚ ℂ 2⁻¹ • halfTurnLog) =
        chordImage ℂ (Fin 2) (halfTurn 2 ((0 : Fin 1), true)) := by
  rw [half_smul_halfTurnLog, exp_log component_zero_chordImage_halfTurn]

end Jacobi.Strands

end
