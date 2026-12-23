/-
The slots of a curve of fractional slope beside the longitude.
-/
import Canon.Lemmas.Analysis.SmoothReparametrisation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The slots of a fractional slope

A curve of slope `N / q` enters the band of the meridian in `q` strands for each turn, one in
each slot beside the radius of the longitude.  The slots are numbered by the integers in their
order, `q` in each turn, so that `⌊j / q⌋` is the turn of the slot `j`.

## Main definitions

* `KnotFloer.SurgeryFormula.slotLevel`: the slots.

## Main results

* `KnotFloer.SurgeryFormula.slotLevel_mem`, `strictMono_slotLevel`.
-/

open Set Real
open scoped Real

noncomputable section

namespace KnotFloer.SurgeryFormula

/-- The slot of index `j`, relative to the radius of the longitude: `q` slots at distance `ε` in
each turn. -/
def slotLevel (q : ℕ) (ε : ℝ) (j : ℤ) : ℝ :=
  2 * π * (j / q : ℤ) + ε * (j % q : ℤ)

/-- Slots of consecutive turns differ by a period. -/
theorem slotLevel_add_mul {q : ℕ} (hq : 0 < q) (ε : ℝ) (j k : ℤ) :
    slotLevel q ε (j + k * q) = slotLevel q ε j + k * (2 * π) := by
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [slotLevel, Int.add_mul_ediv_right _ _ hq0, Int.add_mul_emod_self_right, Int.cast_add]
  ring

/-- A slot lies less than `ε q` after its turn. -/
theorem slotLevel_mem {q : ℕ} (hq : 0 < q) {ε : ℝ} (hε : 0 < ε) (j : ℤ) :
    slotLevel q ε j ∈ Ico (2 * π * (j / q : ℤ)) (2 * π * (j / q : ℤ) + ε * q) := by
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have h0 : (0 : ℝ) ≤ (j % q : ℤ) := by exact_mod_cast Int.emod_nonneg j hq0
  have h1 : ((j % q : ℤ) : ℝ) < q := by
    exact_mod_cast Int.emod_lt_of_pos j (by exact_mod_cast hq)
  simp only [slotLevel, mem_Ico]
  exact ⟨le_add_of_nonneg_right (mul_nonneg hε.le h0), by gcongr⟩

/-- The slots are in the order of their indices. -/
theorem strictMono_slotLevel {q : ℕ} (hq : 0 < q) {ε : ℝ} (hε : 0 < ε)
    (hεq : ε * q ≤ 2 * π) : StrictMono (slotLevel q ε) := by
  intro i j hij
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  rcases (Int.ediv_le_ediv hqz hij.le).eq_or_lt with h | h
  · simp only [slotLevel, ← h]
    have hmod : i % q < j % q := by
      rw [Int.emod_def, Int.emod_def, ← h]
      omega
    have : ((i % q : ℤ) : ℝ) < (j % q : ℤ) := by exact_mod_cast hmod
    gcongr
  · have hi := (slotLevel_mem hq hε i).2
    have hj := (slotLevel_mem hq hε j).1
    have h' : ((i / q : ℤ) : ℝ) + 1 ≤ (j / q : ℤ) := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left h' Real.two_pi_pos.le
    linarith

end KnotFloer.SurgeryFormula

end
