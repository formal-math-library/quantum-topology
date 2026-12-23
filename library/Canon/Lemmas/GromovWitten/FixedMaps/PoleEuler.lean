/-
The Euler class of the dual of the differentials with poles at marks.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.EulerLaws
import Canon.Lemmas.GromovWitten.FixedMaps.PoleBundle
import Canon.Lemmas.GromovWitten.FixedMaps.VertexEuler

/-!
# The Euler class of the dual of the differentials with poles

## Main results

* `GromovWitten.FixedMaps.eulerAt_dual_poleBundle`: it is that of the dual of the Hodge bundle times
  the weight to the number of the marks less one.
-/

open Polynomial

noncomputable section

namespace GromovWitten.FixedMaps

variable {g n : ℕ}

/-- **The Euler class of the dual** of the differentials with poles, for a torus weight. -/
theorem eulerAt_dual_poleBundle (hg : 2 < 2 * g + n) (S : Finset (Fin n)) (a : ℂ) :
    (poleBundle g S).dual.eulerAt hg a =
      algebraMap ℂ _ (a ^ (S.card - 1)) * FurtherNotions.dualHodgeClass g n a := by
  have h : (poleBundle g S).dual.eulerPolynomial (fun _ => one_pos) hg =
      (hodgeBundle g n).dual.eulerPolynomial (fun _ => one_pos) hg * X ^ (S.card - 1) := by
    ext j
    rw [CurveBundle.coeff_eulerPolynomial_dual, eulerPolynomial_poleBundle, coeff_mul_X_pow',
      coeff_mul_X_pow']
    split_ifs with hj
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
      rw [CurveBundle.coeff_eulerPolynomial_dual, Fintype.card_sum, Fintype.card_coe,
        card_laterMarks, Nat.add_sub_cancel_left, show ∀ p q : ℕ, p + q + (q + i) = p + i + 2 * q by
          intros; ring, pow_add _ _ (2 * _), pow_mul, neg_one_sq, one_pow, mul_one]
    · exact smul_zero _
  rw [← eulerAt_dual_hodgeBundle hg]
  refine Subtype.ext ?_
  rw [CurveBundle.coe_eulerAt, h, eval_mul_X_pow, ← CurveBundle.coe_eulerAt, ← map_pow,
    ← Algebra.commutes]
  rfl

end GromovWitten.FixedMaps
