import Canon.Lemmas.JonesApproximation.Circuit.Layout

/-!
# The number of samples of the circuit for the Jones polynomial

The circuit of `Canon.Lemmas.JonesApproximation.Circuit.Layout` for inputs of `L` bits runs
`sampleCount L = 2 ^ sampleExp L - 1` Hadamard tests for the real part of the value and as many
for the imaginary part. This file bounds the exponent and the number of samples from below, and
writes the number of outcomes `false` (`falseCount`) as a count over a list.

* `JonesApproximation.sampleExp_le`: `sampleExp L ≤ 2 * L + 8`.
* `JonesApproximation.sampleCount_add_one`: `sampleCount L + 1 = 2 ^ sampleExp L`.
* `JonesApproximation.mul_sq_le_sampleCount`: `256 * L ^ 2 ≤ sampleCount L`.
* `JonesApproximation.falseCount_eq_countP`, `JonesApproximation.falseCount_le`.
-/

namespace JonesApproximation

/-- The exponent of the number of samples for inputs of `L` bits is at most `2 * L + 8`. -/
theorem sampleExp_le (L : ℕ) : sampleExp L ≤ 2 * L + 8 := by
  have h : Nat.size L ≤ L := Nat.size_le.2 Nat.lt_two_pow_self
  unfold sampleExp
  omega

/-- The number of samples of each part, plus one, is a power of two. -/
theorem sampleCount_add_one (L : ℕ) : sampleCount L + 1 = 2 ^ sampleExp L := by
  have h : 1 ≤ 2 ^ sampleExp L := Nat.one_le_two_pow
  unfold sampleCount
  omega

/-- There are at least `256 * L ^ 2` samples of each part for inputs of `L` bits. -/
theorem mul_sq_le_sampleCount (L : ℕ) : 256 * L ^ 2 ≤ sampleCount L := by
  have h1 : L + 1 ≤ 2 ^ Nat.size L := Nat.lt_size_self L
  have h2 : 2 ^ sampleExp L = 256 * (2 ^ Nat.size L) ^ 2 := by
    unfold sampleExp
    rw [pow_add, pow_mul, ← pow_mul, mul_comm 2 (Nat.size L), pow_mul]
    ring
  have h3 := sampleCount_add_one L
  nlinarith

/-- The number of the wires `base + t * stride`, `t < T`, that hold `false`, as a count over
the list of the `t < T`. -/
theorem falseCount_eq_countP (s : ℕ → Bool) (base stride T : ℕ) :
    falseCount s base stride T = (List.range T).countP fun t => !s (base + t * stride) := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [falseCount, ih, List.range_succ, List.countP_append, List.countP_singleton]
    cases s (base + T * stride) <;> simp

/-- At most `T` of the wires `base + t * stride`, `t < T`, hold `false`. -/
theorem falseCount_le (s : ℕ → Bool) (base stride T : ℕ) : falseCount s base stride T ≤ T := by
  rw [falseCount_eq_countP]
  exact (List.countP_le_length).trans_eq List.length_range

end JonesApproximation
