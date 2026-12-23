/-
The Kauffman state sum and the multi-bracket when a circle has the value `1`.
-/
import Canon.LinkPoly.MultiBracket
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.LinearCombination

/-!
# The Kauffman state sum when a circle has the value `1`

If `-A² - A⁻² = 1`, the circles of a state do not contribute to the Kauffman state sum, which is
then `(A + A⁻¹)^n` for a diagram with `n` crossings.  If moreover `A + A⁻¹ = 1`, as for a primitive
sixth root of unity, every diagram has the state sum `1`, and the multi-bracket of a family of
polynomials is the product of their values at `1`.

## Main results

* `LinkPoly.bracketAt_of_loop_eq_one`: `⟨D⟩ = (A + A⁻¹)^n` when `-A² - A⁻² = 1`.
* `LinkPoly.bracketAt_eq_one`: `⟨D⟩ = 1` when `A + A⁻¹ = 1`.
* `LinkPoly.multiBracketAt_eq_prod_eval_one`: `⟨p_1, …, p_k⟩_D = ∏ p_i(1)` when `A + A⁻¹ = 1`.
-/

namespace LinkPoly

open Diagram Polynomial

variable {R : Type*} [CommRing R]

/-- If a circle has the value `-A² - A⁻² = 1`, the Kauffman state sum of a diagram with `n`
crossings is `(A + A⁻¹)^n`. -/
theorem bracketAt_of_loop_eq_one (A : Rˣ) (h : -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 = 1)
    (D : PD) : bracketAt A D = ((A : R) + ((A⁻¹ : Rˣ) : R)) ^ D.numCrossings := by
  have key : ∀ s : D.State, (A : R) ^ (Finset.univ.filter fun c => s c = false).card *
      ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => s c = true).card
        = ∏ c, (if s c = true then ((A⁻¹ : Rˣ) : R) else (A : R)) := by
    intro s
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, mul_comm]
    simp
  have hsum : ∑ b : Bool, (if b = true then ((A⁻¹ : Rˣ) : R) else (A : R))
      = (A : R) + ((A⁻¹ : Rˣ) : R) := by
    rw [Fintype.sum_bool]
    simp [add_comm]
  unfold bracketAt
  simp only [h, one_pow, mul_one, key]
  have := Finset.prod_univ_sum (fun _ : D.Crossing => (Finset.univ : Finset Bool))
    (fun (_ : D.Crossing) (b : Bool) => if b = true then ((A⁻¹ : Rˣ) : R) else (A : R))
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  simp only [hsum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- If `A + A⁻¹ = 1`, every diagram has the Kauffman state sum `1`. -/
theorem bracketAt_eq_one (A : Rˣ) (h : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (D : PD) :
    bracketAt A D = 1 := by
  have h1 : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  have hloop : -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 = 1 := by
    linear_combination (-(A : R) - ((A⁻¹ : Rˣ) : R) - 1) * h + 2 * h1
  rw [bracketAt_of_loop_eq_one A hloop, h, one_pow]

/-- If `A + A⁻¹ = 1`, the multi-bracket of a family of polynomials is the product of their values
at `1`. -/
theorem multiBracketAt_eq_prod_eval_one (A : Rˣ) (h : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (D : PD)
    (p : D.Component → R[X]) : multiBracketAt A D p = ∏ c, (p c).eval 1 := by
  unfold multiBracketAt
  simp only [bracketAt_eq_one A h, mul_one]
  rw [← Finset.prod_univ_sum]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [eval_eq_sum, sum_def]
  simp

end LinkPoly
