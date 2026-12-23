import Canon.Lemmas.Hecke.Generators

/-!
# Ascending words in the generators of the Hecke algebra

The word `cw m p = g_p g_{p+1} ⋯ g_{m-1}` in the algebra with `m` generators, and how a generator
moves across it.  These are the coset representatives of the algebra with `m` generators over the
one with `m - 1` generators.
-/

namespace HeckeAlgebraB

namespace Induced

variable {R : Type*} [CommRing R] {a b : R}

/-- The word `g_p g_{p+1} ⋯ g_{m-1}` in the Hecke algebra with `m` generators; it is `1` when
`m ≤ p`. -/
def cw (m p : ℕ) : HeckeAlgebraB R a b (m + 1) := ((List.range' p (m - p)).map (gen m)).prod

/-- The word starting at or beyond the top index is empty. -/
theorem cw_of_le {m p : ℕ} (h : m ≤ p) : (cw m p : HeckeAlgebraB R a b (m + 1)) = 1 := by
  simp [cw, Nat.sub_eq_zero_of_le h]

/-- The word starting at `p < m` is `g_p` times the word starting at `p + 1`. -/
theorem cw_of_lt {m p : ℕ} (h : p < m) :
    (cw m p : HeckeAlgebraB R a b (m + 1)) = gen m p * cw m (p + 1) := by
  have : m - p = (m - (p + 1)) + 1 := by omega
  simp [cw, this, List.range'_succ]

/-- A generator commutes with a word all of whose letters are at least two above it. -/
theorem gen_mul_cw_of_lt {m j q : ℕ} (h : j + 1 < q) :
    (gen m j : HeckeAlgebraB R a b (m + 1)) * cw m q = cw m q * gen m j := by
  obtain ⟨d, hd⟩ : ∃ d, d = m - q := ⟨_, rfl⟩
  induction d generalizing q with
  | zero => rw [cw_of_le (by omega)]; simp
  | succ d ih =>
    have hq : q < m := by omega
    rw [cw_of_lt hq, ← mul_assoc, gen_comm (by omega) hq, mul_assoc, ih (by omega) (by omega),
      mul_assoc]

/-- The generator `g_j` times the word starting at `j`, by the quadratic relation. -/
theorem gen_mul_cw_self {m j : ℕ} (h : j < m) :
    (gen m j : HeckeAlgebraB R a b (m + 1)) * cw m j = a • cw m j + b • cw m (j + 1) := by
  rw [cw_of_lt h, ← mul_assoc, gen_sq h, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]

/-- The generator `g_j` times the word starting at `j + 1` is the word starting at `j`. -/
theorem gen_mul_cw_succ {m j : ℕ} (h : j < m) :
    (gen m j : HeckeAlgebraB R a b (m + 1)) * cw m (j + 1) = cw m j := (cw_of_lt h).symm

/-- A generator moves across a word that starts below it, and its index drops by one. -/
theorem gen_succ_mul_cw {m j q : ℕ} (hq : q ≤ j) (hj : j + 1 < m) :
    (gen m (j + 1) : HeckeAlgebraB R a b (m + 1)) * cw m q = cw m q * gen m j := by
  obtain ⟨d, hd⟩ : ∃ d, d = j - q := ⟨_, rfl⟩
  induction d generalizing q with
  | zero =>
    obtain rfl : q = j := by omega
    rw [cw_of_lt (by omega), cw_of_lt hj, ← mul_assoc, ← mul_assoc, ← gen_braid hj, mul_assoc,
      mul_assoc, mul_assoc, mul_assoc, gen_mul_cw_of_lt (by omega)]
  | succ d ih =>
    rw [cw_of_lt (by omega), ← mul_assoc, ← gen_comm (by omega) hj, mul_assoc,
      ih (by omega) (by omega), mul_assoc]

/-- The word with `m + 1` generators starting at `p ≤ m` is the image of the word with `m`
generators, followed by the top generator. -/
theorem cw_succ_eq {m p : ℕ} (hp : p ≤ m) :
    (cw (m + 1) p : HeckeAlgebraB R a b (m + 1 + 1)) = up m (cw m p) * gen (m + 1) m := by
  obtain ⟨d, hd⟩ : ∃ d, d = m - p := ⟨_, rfl⟩
  induction d generalizing p with
  | zero =>
    obtain rfl : p = m := by omega
    rw [cw_of_lt (by omega), cw_of_le (le_refl _), cw_of_le (le_refl _), map_one, mul_one, one_mul]
  | succ d ih =>
    rw [cw_of_lt (by omega), cw_of_lt (by omega : p < m), ih (by omega) (by omega), map_mul,
      up_gen (by omega), mul_assoc]

end Induced

end HeckeAlgebraB
