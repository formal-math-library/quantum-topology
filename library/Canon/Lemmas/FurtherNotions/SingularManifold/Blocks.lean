import Canon.CobordismSingularities.Bord

/-!
# Blocks of coordinates

The coordinates from `k` on are divided into blocks, one for every codimension `c`, so that those of
the stratum `j` are the blocks `c ≥ j`.
-/

namespace CobordismSingularities

/-- The coordinate `q` is in the block `c`: counted from `k` on, beginning with `1`, its number is
divisible by `2 ^ c` and not by `2 ^ (c + 1)`. -/
def IsBlock (k c q : ℕ) : Prop := ∃ t, q + 1 = k + 2 ^ c * (2 * t + 1)

variable {k c c' q j : ℕ}

/-- A power of `2` divides another times an odd number when its exponent is not greater. -/
theorem pow_dvd_pow_mul_odd {t : ℕ} : 2 ^ j ∣ 2 ^ c * (2 * t + 1) ↔ j ≤ c := by
  constructor
  · intro h
    by_contra hlt
    have h1 : 2 ^ (c + 1) ∣ 2 ^ c * (2 * t + 1) := (pow_dvd_pow 2 (by omega)).trans h
    rw [pow_succ] at h1
    have := (Nat.mul_dvd_mul_iff_left (pow_pos two_pos c)).1 h1
    omega
  · intro h
    exact (pow_dvd_pow 2 h).mul_right _

/-- The blocks begin at the coordinate `k`. -/
theorem IsBlock.le (h : IsBlock k c q) : k ≤ q := by
  obtain ⟨t, ht⟩ := h
  have : 0 < 2 ^ c * (2 * t + 1) := by positivity
  omega

/-- The codimension of the block is the exponent of `2` in the number `q - k + 1`. -/
theorem IsBlock.dvd_iff (h : IsBlock k c q) : 2 ^ j ∣ q - k + 1 ↔ j ≤ c := by
  have hk := h.le
  obtain ⟨t, ht⟩ := h
  rw [show q - k + 1 = 2 ^ c * (2 * t + 1) by omega, pow_dvd_pow_mul_odd]

/-- A coordinate is in one block at most. -/
theorem IsBlock.unique (h : IsBlock k c q) (h' : IsBlock k c' q) : c = c' :=
  le_antisymm (h'.dvd_iff.1 (h.dvd_iff.2 le_rfl)) (h.dvd_iff.1 (h'.dvd_iff.2 le_rfl))

/-- The stratum `j` has the coordinates in the blocks of the codimensions from `j` on. -/
theorem IsBlock.mem_stratumCoords_iff (h : IsBlock k c q) : q ∈ stratumCoords k j ↔ j ≤ c := by
  have hk := h.le
  rw [← h.dvd_iff]
  constructor
  · rintro (h1 | h1)
    · omega
    · exact h1.2
  · exact fun h1 => Or.inr ⟨hk, h1⟩

/-- The radial coordinates come before the blocks. -/
theorem radialCoord_lt {i : Fin k} : radialCoord k i < k := by
  have := i.isLt
  unfold radialCoord
  omega

/-- A coordinate in a block is not radial. -/
theorem IsBlock.ne_radialCoord (h : IsBlock k c q) (i : Fin k) : q ≠ radialCoord k i := fun e =>
  absurd h.le (not_le.2 (e ▸ radialCoord_lt))

/-- Deeper strata of different codimensions have different radial coordinates. -/
theorem eq_of_radialCoord_eq {i i' : Fin k} (h : radialCoord k i = radialCoord k i') : i = i' := by
  have := i.isLt
  have := i'.isLt
  unfold radialCoord at h
  exact Fin.ext (by omega)

end CobordismSingularities
