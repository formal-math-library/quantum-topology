/-
The Macdonald polynomial of one box and its evaluation.
-/
import Canon.Lemmas.DAHA.TypeA.BoxMacdonald

/-!
# The colour of one box

## Main results

* `FurtherTheory.OneBoxMacdonald.isMacdonaldPolynomial_iff`: the Macdonald polynomial of one box is
  the sum of the variables, for all parameters.
* `FurtherTheory.OneBoxMacdonald.evalRho_variableSum`: its value at `t^(-ρ)`.
* `FurtherTheory.OneBoxMacdonald.evaluation_variableSum`: that value as an evaluation.
-/

noncomputable section

open DAHA.TypeA

namespace FurtherTheory.OneBoxMacdonald

variable {K : Type*} [Field K] {n : ℕ}

/-- The Macdonald polynomial of one box is the sum of the variables, for all parameters. -/
theorem isMacdonaldPolynomial_iff (q v : Kˣ) {μ : YoungDiagram} (hμ : μ.card = 1)
    (P : Laurent K n) : IsMacdonaldPolynomial q v μ P ↔ P = variableSum K n := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hμ
  have hcell : ∀ a b, (a, b) ∈ μ ↔ (a, b) = c := fun a b => by
    rw [← YoungDiagram.mem_cells, hc, Finset.mem_singleton]
  have h0 : (0, 0) ∈ μ := μ.up_left_mem (Nat.zero_le c.1) (Nat.zero_le c.2) ((hcell _ _).2 rfl)
  have hne : ∀ a b, (a, b) ≠ (0, 0) → (a, b) ∉ μ := fun a b hab h =>
    hab (((hcell a b).1 h).trans ((hcell 0 0).1 h0).symm)
  refine isMacdonaldPolynomial_box_iff q v μ ?_ ?_ (fun k hk => ?_) P
  · exact le_antisymm (not_lt.1 fun h => hne 1 0 (by simp) (YoungDiagram.mem_iff_lt_colLen.2 h))
      (YoungDiagram.mem_iff_lt_colLen.1 h0)
  · exact le_antisymm (not_lt.1 fun h => hne 0 1 (by simp) (YoungDiagram.mem_iff_lt_rowLen.2 h))
      (YoungDiagram.mem_iff_lt_rowLen.1 h0)
  · exact Nat.eq_zero_of_not_pos fun h =>
      hne k 0 (by simp [hk.ne']) (YoungDiagram.mem_iff_lt_rowLen.2 h)

/-- The value of the sum of the variables at `t^(-ρ)`. -/
theorem evalRho_variableSum (v : Kˣ) :
    evalRho v (variableSum K n) =
      ((v ^ (-(n : ℤ)) : Kˣ) : K) * ∑ j ∈ Finset.range (n + 1), ((v : K) ^ 2) ^ j := by
  rw [variableSum, map_sum, Finset.mul_sum, Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pow_mul, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
  simp [evalRho, mon, rhoScalar, eps, Pi.single_apply, neg_add_eq_sub]

/-- The evaluation `{X_1 + ⋯ + X_N}` for `t ≠ 1`. -/
theorem evaluation_variableSum {q e v : Kˣ} (hv : (v : K) ^ 2 ≠ 1) :
    scaledEvaluation n q e v (scaledOfLaurent (variableSum K n)) = evalRho v (variableSum K n) := by
  simp only [variableSum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ofLaurent_mon_eps, ← mul_one ((x (j : ℕ) : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v),
    evaluation_x_mul hv (Nat.le_of_lt_succ j.2), evaluation_one, mul_one]
  simp [evalRho, mon, rhoScalar, eps, Pi.single_apply]

end FurtherTheory.OneBoxMacdonald
