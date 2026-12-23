import Canon.Lemmas.Coxeter.Deligne.RootSign
import Canon.Lemmas.GarsideBaxter.DualArtin.AlternatingProduct

/-!
# The roots along an alternating word

For two indices `s ≠ t` the root met in position `i` of the alternating word that starts with `s`
is `b (i + 1) e_s + b i e_t`, where `b` is the sequence `sin (i π / m) / sin (π / m)`, read as `i`
for an infinite entry `m`.

* `GarsideBaxter.dihedralCoeff`: the sequence `b`, with its recursion, positivity and symmetry.
* `GarsideBaxter.dihedralRoot`: the roots, with the relation `b j γ_i = b i γ_j + b (j - i) e_s`.
* `GarsideBaxter.titsRepresentation_altWord_single`: they are the roots along the word.
-/

namespace GarsideBaxter

open CoxeterMatrix

variable {B : Type*} {M : CoxeterMatrix B} {s t : B}

/-- The sequence `sin (n π / m) / sin (π / m)` for `m` the entry at `s`, `t`, read as `n` when
this entry is infinite. -/
noncomputable def dihedralCoeff (M : CoxeterMatrix B) (s t : B) (n : ℕ) : ℝ :=
  if M s t = 0 then n else Real.sin (n * (Real.pi / M s t)) / Real.sin (Real.pi / M s t)

/-- The coefficients are symmetric in the two indices. -/
theorem dihedralCoeff_comm (M : CoxeterMatrix B) (s t : B) :
    dihedralCoeff M t s = dihedralCoeff M s t := by
  funext n; simp [dihedralCoeff, M.symmetric s t]

/-- The coefficient at `0`. -/
@[simp] theorem dihedralCoeff_zero : dihedralCoeff M s t 0 = 0 := by simp [dihedralCoeff]

/-- The sine of the basic angle is positive. -/
theorem sin_pi_div_pos (hst : s ≠ t) (h : M s t ≠ 0) : 0 < Real.sin (Real.pi / M s t) := by
  have h2 : (2 : ℝ) ≤ M s t := by
    have := M.off_diagonal s t hst
    exact_mod_cast (by omega : 2 ≤ M s t)
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ (by linarith)]
  nlinarith [Real.pi_pos]

/-- The coefficient at `1`. -/
theorem dihedralCoeff_one (hst : s ≠ t) : dihedralCoeff M s t 1 = 1 := by
  by_cases h : M s t = 0 <;> simp [dihedralCoeff, h]
  exact (sin_pi_div_pos hst h).ne'

/-- The recursion of the coefficients. -/
theorem dihedralCoeff_add_two (M : CoxeterMatrix B) (s t : B) (n : ℕ) :
    dihedralCoeff M s t (n + 2) =
      -M.geometricCartanMatrix s t * dihedralCoeff M s t (n + 1) - dihedralCoeff M s t n := by
  by_cases h : M s t = 0
  · simp [dihedralCoeff, geometricCartanMatrix, h]; ring
  have hc : M.geometricCartanMatrix s t = -2 * Real.cos (Real.pi / M s t) := by
    simp [geometricCartanMatrix, h]
  simp only [dihedralCoeff, h, if_false, hc]
  set θ := Real.pi / (M s t : ℝ)
  push_cast
  rw [show ((n : ℝ) + 2) * θ = ((n : ℝ) + 1) * θ + θ by ring,
    show (n : ℝ) * θ = ((n : ℝ) + 1) * θ - θ by ring, Real.sin_add, Real.sin_sub]
  ring

/-- The coefficients are positive strictly inside the period. -/
theorem dihedralCoeff_pos (hst : s ≠ t) {n : ℕ} (hn : 0 < n) (hm : M s t = 0 ∨ n < M s t) :
    0 < dihedralCoeff M s t n := by
  by_cases h : M s t = 0
  · simpa [dihedralCoeff, h] using hn
  replace hm := hm.resolve_left h
  simp only [dihedralCoeff, h, if_false]
  refine div_pos (Real.sin_pos_of_pos_of_lt_pi ?_ ?_) (sin_pi_div_pos hst h)
  · have : (0 : ℝ) < n := by exact_mod_cast hn
    have : (0 : ℝ) < M s t := by exact_mod_cast Nat.pos_of_ne_zero h
    positivity
  · calc (n : ℝ) * (Real.pi / M s t) < (M s t : ℝ) * (Real.pi / M s t) := by
          refine mul_lt_mul_of_pos_right (by exact_mod_cast hm) ?_
          have : (0 : ℝ) < M s t := by exact_mod_cast Nat.pos_of_ne_zero h
          positivity
      _ = Real.pi := by field_simp

/-- The coefficients are symmetric in the period. -/
theorem dihedralCoeff_sub (h : M s t ≠ 0) {n : ℕ} (hn : n ≤ M s t) :
    dihedralCoeff M s t (M s t - n) = dihedralCoeff M s t n := by
  simp only [dihedralCoeff, h, if_false]
  rw [Nat.cast_sub hn, sub_mul,
    show (M s t : ℝ) * (Real.pi / M s t) = Real.pi by field_simp, Real.sin_pi_sub]

/-- The determinant of two consecutive pairs of coefficients. -/
theorem dihedralCoeff_det (hst : s ≠ t) {i j : ℕ} (h : i ≤ j) :
    dihedralCoeff M s t (i + 1) * dihedralCoeff M s t j -
      dihedralCoeff M s t i * dihedralCoeff M s t (j + 1) = dihedralCoeff M s t (j - i) := by
  induction i generalizing j with
  | zero => simp [dihedralCoeff_one hst]
  | succ i ih =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [show i + 1 + 1 = i + 2 from rfl, show j + 1 + 1 = j + 2 from rfl, dihedralCoeff_add_two,
      dihedralCoeff_add_two, show j + 1 - (i + 1) = j - i by omega, ← ih (j := j) (by omega)]
    ring

variable [DecidableEq B]

/-- The root in position `i` along the alternating word that starts with `s`. -/
noncomputable def dihedralRoot (M : CoxeterMatrix B) (s t : B) (i : ℕ) : B → ℝ :=
  dihedralCoeff M s t (i + 1) • Pi.single s 1 + dihedralCoeff M s t i • Pi.single t 1

/-- The first root is the first letter's. -/
theorem dihedralRoot_zero (hst : s ≠ t) : dihedralRoot M s t 0 = Pi.single s 1 := by
  simp [dihedralRoot, dihedralCoeff_one hst]

/-- The roots along the word that starts with `t` are those along the one that starts with `s`,
in the reverse order. -/
theorem dihedralRoot_swap (h : M s t ≠ 0) {i : ℕ} (hi : i < M s t) :
    dihedralRoot M t s i = dihedralRoot M s t (M s t - 1 - i) := by
  rw [dihedralRoot, dihedralRoot, dihedralCoeff_comm M s t,
    show M s t - 1 - i + 1 = M s t - i by omega, dihedralCoeff_sub h hi.le,
    show M s t - 1 - i = M s t - (i + 1) by omega, dihedralCoeff_sub h hi, add_comm]

/-- Between two roots of the sequence and the first one. -/
theorem dihedralCoeff_smul_dihedralRoot (hst : s ≠ t) {i j : ℕ} (h : i ≤ j) :
    dihedralCoeff M s t j • dihedralRoot M s t i =
      dihedralCoeff M s t i • dihedralRoot M s t j +
        dihedralCoeff M s t (j - i) • Pi.single s 1 := by
  rw [← dihedralCoeff_det hst h, dihedralRoot, dihedralRoot]
  module

variable [Fintype B]

/-- The prefix of length `i` of the alternating word moves the basis vector of the next letter to
the root in position `i`. -/
theorem titsRepresentation_altWord_single (hst : s ≠ t) (i : ℕ) :
    M.titsRepresentation (M.toCoxeterSystem.wordProd (altWord s t i))
      (Pi.single (altLetter s t i) 1) = dihedralRoot M s t i := by
  induction i generalizing s t with
  | zero => simp [altWord, dihedralRoot_zero hst]
  | succ i ih =>
    rw [altWord, CoxeterSystem.wordProd_cons, map_mul, Module.End.mul_apply, altLetter_succ,
      ih hst.symm, M.toCoxeterSystem_simple]
    funext r
    rw [M.titsRepresentation_simple_apply', dihedralRoot, dihedralRoot, dihedralCoeff_comm M s t,
      show i + 1 + 1 = i + 2 from rfl, dihedralCoeff_add_two]
    by_cases hr : r = s
    · subst hr
      simp [Finset.sum_add_distrib, add_mul, Pi.single_apply, M.geometricCartanMatrix_self,
        M.geometricCartanMatrix_comm r t, hst]
      ring
    · simp [hr, Pi.single_apply]

end GarsideBaxter
