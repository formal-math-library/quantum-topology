/-
Relations between independent parameters.
-/
import Canon.Lemmas.FurtherTheory.EllipticHall.FixedPointSymmetry
import Canon.Lemmas.FurtherTheory.EllipticHall.Plethysm

/-!
# Independent characters

Independent characters `q`, `t` of the torus satisfy no polynomial relation, so a formula that holds
for them holds at all rational numbers.
-/

namespace FurtherNotions.HilbertAction

open FurtherTheory

variable {K : Type*} [Field K] [CharZero K] {q t : K}

/-- The factors of the class of the plane. -/
theorem one_sub_inv_ne_zero (hqt : AlgebraicIndependent ℚ ![q, t]) :
    1 - q⁻¹ ≠ 0 ∧ 1 - t⁻¹ ≠ 0 :=
  ⟨by simpa using one_sub_inv_pow_ne_zero (algebraicIndependent_swap hqt) 1 one_pos,
    by simpa using one_sub_inv_pow_ne_zero hqt 1 one_pos⟩

/-- A polynomial relation between independent characters holds at all rational numbers. -/
theorem eval_eq_zero_of_aeval_eq_zero (hqt : AlgebraicIndependent ℚ ![q, t])
    {p : MvPolynomial (Fin 2) ℚ} (h : MvPolynomial.aeval ![q, t] p = 0) (x : Fin 2 → ℚ) :
    MvPolynomial.eval x p = 0 := by
  rw [algebraicIndependent_iff.1 hqt p h, map_zero]

end FurtherNotions.HilbertAction
