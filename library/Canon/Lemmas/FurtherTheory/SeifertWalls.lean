/-
The walls of the surgery sum of a Seifert manifold as congruences of coordinates.
-/
import Canon.ChernSimons.SeifertEigenvalue
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith

/-!
# The walls of the surgery sum

The images of the wall of the alcove are the tuples with two coordinates congruent mod `l`.

## Main results

* `FurtherTheory.mem_seifertWalls_iff`
* `FurtherTheory.translate_mem_seifertWalls_iff`
-/

noncomputable section

namespace FurtherTheory

open ChernSimons

variable {N l : ℕ}

/-- A real tuple lies on a wall if and only if two of its coordinates differ by a multiple of
`l`. -/
theorem mem_seifertWalls_iff (hl : 0 < l) (β : Fin N → ℝ) :
    β ∈ seifertWalls N l ↔ ∃ i j, i ≠ j ∧ ∃ t : ℤ, β i - β j = (l : ℝ) * t := by
  constructor
  · rintro ⟨w, t, a, -, ⟨i, j, hij, h⟩, hβ⟩
    refine ⟨w i, w j, w.injective.ne hij.ne, ?_⟩
    rcases h with h | h
    · exact ⟨t i - t j, by rw [hβ, hβ]; push_cast; linear_combination h⟩
    · exact ⟨t i - t j - 1, by rw [hβ, hβ]; push_cast; linear_combination -h⟩
  · rintro ⟨i, j, hij, t, ht⟩
    have hl' : (0 : ℝ) < l := Nat.cast_pos.2 hl
    set f : Fin N → ℝ := fun v => β v - (l : ℝ) * ⌊β v / l⌋ with hf
    have hf0 : ∀ v, 0 ≤ f v ∧ f v < l := fun v => by
      have h1 := Int.floor_le (β v / l)
      have h2 := Int.lt_floor_add_one (β v / l)
      rw [le_div_iff₀ hl'] at h1
      rw [div_lt_iff₀ hl'] at h2
      simp only [hf]
      constructor <;> nlinarith
    have hfij : f i = f j := by
      have : β i / l = β j / l + (t : ℝ) := by
        field_simp
        linear_combination ht
      simp only [hf, this, Int.floor_add_intCast]
      push_cast
      linear_combination ht
    refine ⟨Tuple.sort f, fun v => ⌊β (Tuple.sort f v) / l⌋, f ∘ Tuple.sort f,
      ⟨Tuple.monotone_sort f, fun a b => ?_⟩, ?_, fun v => by simp [hf]⟩
    · have h1 := hf0 (Tuple.sort f a)
      have h2 := hf0 (Tuple.sort f b)
      simp only [Function.comp_apply]
      linarith
    · rcases lt_or_gt_of_ne ((Tuple.sort f).symm.injective.ne hij) with h | h
      · exact ⟨_, _, h, Or.inl (by simp [hfij])⟩
      · exact ⟨_, _, h, Or.inl (by simp [hfij])⟩

/-- A tuple of integers, translated along the diagonal, lies on a wall if and only if two of the
integers are congruent mod `l`. -/
theorem translate_mem_seifertWalls_iff (hl : 0 < l) (z : Fin N → ℤ) (δ : ℝ) :
    (fun i => (z i : ℝ) + δ) ∈ seifertWalls N l ↔ ∃ i j, i ≠ j ∧ (l : ℤ) ∣ z i - z j := by
  rw [mem_seifertWalls_iff hl]
  refine exists_congr fun i => exists_congr fun j => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨t, h⟩
    refine ⟨t, ?_⟩
    have : ((z i - z j : ℤ) : ℝ) = (((l : ℤ) * t : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · rintro ⟨t, h⟩
    refine ⟨t, ?_⟩
    have : ((z i : ℤ) : ℝ) - (z j : ℝ) = ((l : ℤ) : ℝ) * (t : ℝ) := by exact_mod_cast h
    push_cast at this
    linarith

end FurtherTheory

end
