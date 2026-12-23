/-
The levels of the links of a cube which show the last two pictures in each ball.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Graphs

/-!
# The levels of the last links of a cube

In the surface of all changes of a cube a link lies at the level `outerLevel v` off the balls.  The
last change in each ball does not count there, so the links with the pictures `0` and `1` lie after
all changes.

## Main result

* `FurtherProofs.SingularCube.outerLevel_eq`
-/

open Finset

noncomputable section

namespace FurtherProofs.SingularCube

variable {N m : ℕ} {v : Fin N → Fin (m + 1)}

/-- **Off the balls** the links with the pictures `0` and `1` lie after all changes. -/
theorem outerLevel_eq (hv : ∀ k, (v k : ℕ) ≤ 1) : outerLevel v =
    (2 * m * N + 10 * N + 20) * 2 ^ (N + 2) - (3 * m * N + 20 * N + 40) - 2 * ∑ k, (v k : ℝ) := by
  have h (F : Finset (Fin N × Fin m)) (hF : F = ∅) (f : Fin N × Fin m → ℤ) :
      (insert (2 ^ (N + 2)) (F.image f)).min' (insert_nonempty _ _) = 2 ^ (N + 2) := by
    subst hF
    exact min'_singleton _
  have h1 := h (univ.filter fun x : Fin N × Fin m => 1 ≤ (x.2 : ℕ) ∧ (x.2 : ℕ) < v x.1)
    (filter_eq_empty_iff.2 fun x _ => by have := hv x.1; omega)
    fun x => (3 - (x.2 : ℤ)) * 2 ^ (x.1 : ℕ)
  have h2 : ((2 : ℝ) ^ (N + 2)) = ((2 ^ (N + 2) : ℤ) : ℝ) := by
    push_cast
    rfl
  rw [h2, ← h1]
  rfl

/-- In the balls they lie earlier. -/
theorem innerLevel_le_outerLevel (hv : ∀ k, (v k : ℕ) ≤ 1) (i : Fin N) :
    innerLevel v i ≤ outerLevel v := by
  rw [outerLevel_eq hv, innerLevel, period, pow_add]
  have h1 : (2 : ℝ) ^ (i : ℕ) * 2 ≤ 2 ^ N := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ one_le_two i.2
  have h2 : (i : ℝ) + 1 ≤ N := by exact_mod_cast i.2
  have h3 : (1 : ℝ) ≤ 2 ^ (i : ℕ) := one_le_pow₀ one_le_two
  have h4 : (0 : ℝ) ≤ m * N := by positivity
  have h5 : (0 : ℝ) ≤ 2 * m * N + 10 * N + 20 := by positivity
  have h6 : 0 ≤ (v i : ℕ) * ((2 * m * N + 10 * N + 20) * (2 : ℝ) ^ (i : ℕ)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h5, mul_le_mul_of_nonneg_left h3 h5]

end FurtherProofs.SingularCube
