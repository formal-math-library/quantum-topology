/-
The volume of the standard simplex.
-/
import Canon.Lemmas.Geometry.Manifold.ChainStokesTop

/-!
# The volume of the standard simplex

The simplex `{x | 0 ≤ xⱼ, ∑ xⱼ ≤ 1}` of dimension `k` has volume `1 / k!`.

## Main results

* `FurtherTheory.setIntegral_simplex_pow`: the integral of a power of the first barycentric
  coordinate.
* `FurtherTheory.volume_affineSimplex`: the volume.
-/

open AffineSimplex Manifold MeasureTheory Set
open scoped Nat

noncomputable section

namespace FurtherTheory

/-- The integral over the simplex of a power of the first barycentric coordinate. -/
theorem setIntegral_simplex_pow (k m : ℕ) :
    ∫ y in {x : Fin k → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}, (1 - ∑ j, y j) ^ m =
      (m ! : ℝ) / (m + k)! := by
  induction k generalizing m with
  | zero =>
    have h : {x : Fin 0 → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1} = univ := by
      ext x; simp
    rw [h, Measure.volume_pi_eq_dirac 0]
    simp [Nat.factorial_ne_zero]
  | succ k ih =>
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    have h := setIntegral_succ_eq_sub (k := k) (G := fun y => -(1 - ∑ j, y j) ^ (m + 1) / (m + 1))
      (g := fun y => (1 - ∑ j, y j) ^ m) (by fun_prop) (by fun_prop) fun a s => by
        refine (((((hasDerivAt_id s).add_const (∑ j, a j)).const_sub 1).pow (m + 1)).neg.div_const
          ((m : ℝ) + 1) |>.congr_deriv ?_).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun s => ?_)
        · simp [Fin.sum_univ_succ]
          field_simp
        · simp [Fin.sum_univ_succ]
    have h0 (a : Fin k → ℝ) : 1 - ∑ j, (Fin.cons (1 - ∑ l, a l) a : Fin (k + 1) → ℝ) j = 0 := by
      rw [Fin.sum_univ_succ]; simp
    have h1 (a : Fin k → ℝ) : ∑ j, (Fin.cons 0 a : Fin (k + 1) → ℝ) j = ∑ j, a j := by
      rw [Fin.sum_univ_succ]; simp
    rw [h]
    simp only [h0, h1, neg_div, integral_neg, integral_div, ih]
    rw [show m + (k + 1) = m + 1 + k by omega, Nat.factorial_succ m]
    simp
    field_simp

/-- The volume of the simplex of dimension `k` is `1 / k!`. -/
theorem volume_affineSimplex (k : ℕ) : volume.real (affineSimplex k) = 1 / (k ! : ℝ) := by
  simpa [affineSimplex] using setIntegral_simplex_pow k 0

end FurtherTheory

end
