/-
Bases of the plane lattice and exponent sums of words in two letters.
-/
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Data.Int.GCD
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic

/-!
# The positive bases of `ℤ²`

Every pair of vectors of determinant one is reached from the standard one by shears and quarter
turns; on a fibre of genus one these are the Dehn twists.

## Main definitions

* `FloerLinks.Greene.Fibre.exponentSums`: the exponent sums of a word in two letters.

## Main results

* `FloerLinks.Greene.Fibre.basis_induction`: induction over the bases of determinant one.
-/

namespace FloerLinks.Greene.Fibre

/-- The shear `(x, y) ↦ (x + n y, y)`. -/
def shear (n : ℤ) (v : ℤ × ℤ) : ℤ × ℤ := (v.1 + n * v.2, v.2)

/-- The quarter turn `(x, y) ↦ (-y, x)`. -/
def turn (v : ℤ × ℤ) : ℤ × ℤ := (-v.2, v.1)

/-- A property of pairs of vectors that holds of the standard basis and is kept when both vectors
are sheared, or both are turned, holds of every pair of determinant one. -/
theorem basis_induction {P : ℤ × ℤ → ℤ × ℤ → Prop} (one : P (1, 0) (0, 1))
    (hshear : ∀ n v w, P v w → P (shear n v) (shear n w))
    (hturn : ∀ v w, P v w → P (turn v) (turn w)) {v w : ℤ × ℤ}
    (h : v.1 * w.2 - v.2 * w.1 = 1) : P v w := by
  induction hn : v.2.natAbs using Nat.strong_induction_on generalizing v w with
  | _ n ih =>
    obtain ⟨a, b⟩ := v
    obtain ⟨c, d⟩ := w
    simp only at h hn
    rcases eq_or_ne b 0 with rfl | hb
    · rcases Int.eq_one_or_neg_one_of_mul_eq_one (show a * d = 1 by linarith) with rfl | rfl
      · obtain rfl : d = 1 := by linarith
        simpa [shear] using hshear c _ _ one
      · obtain rfl : d = -1 := by linarith
        simpa [shear, turn] using hshear (-c) _ _ (hturn _ _ (hturn _ _ one))
    · have hr := Int.emod_add_mul_ediv a b
      have hlt : (-(a % b)).natAbs < n := by
        have := Int.emod_nonneg a hb
        have hl := Int.emod_lt_abs a hb
        rw [Int.abs_eq_natAbs] at hl
        omega
      have key := hshear (a / b) _ _ (hturn _ _ (ih _ hlt (v := (b, -(a % b)))
        (w := (d, -(c - a / b * d))) (by linear_combination h + (d : ℤ) * hr) rfl))
      simp only [shear, turn] at key
      rw [show - -(a % b) + a / b * b = a by linear_combination hr,
        show - -(c - a / b * d) + a / b * d = c by ring] at key
      exact key

/-- The exponent sums of the two letters in a word of the free group. -/
noncomputable def exponentSums : FreeGroup (Fin 2) →* Multiplicative (ℤ × ℤ) :=
  FreeGroup.lift ![Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1)]

/-- The first letter has exponent sums `(1, 0)`. -/
@[simp] theorem exponentSums_zero :
    exponentSums (FreeGroup.of 0) = Multiplicative.ofAdd (1, 0) := by
  simp [exponentSums]

/-- The second letter has exponent sums `(0, 1)`. -/
@[simp] theorem exponentSums_one :
    exponentSums (FreeGroup.of 1) = Multiplicative.ofAdd (0, 1) := by
  simp [exponentSums]

end FloerLinks.Greene.Fibre
