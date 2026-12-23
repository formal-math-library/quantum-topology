/-
Schur functions and power sums in finitely many variables.
-/
import Canon.Lemmas.FurtherTheory.SymmetricFunctionRing.ElementaryComplete
import Canon.Lemmas.FurtherTheory.SymmetricFunctionRing.Projection
import Canon.Lemmas.SymmetricFunction.CompleteFunctions
import Canon.Lemmas.SymmetricFunction.PowerSumPlethysm
import Canon.Lemmas.SymmetricFunction.SmallDiagrams
import Canon.Lemmas.SymmetricFunction.Transpose

/-!
# Values of symmetric functions in finitely many variables

## Main results

* `FurtherTheory.SymmetricLimit.proj_ofComplete_schur_mul`: in finitely many variables a Schur
  function is the quotient of two alternants.
* `FurtherTheory.SymmetricLimit.proj_ofComplete_schur_row`,
  `FurtherTheory.SymmetricLimit.proj_ofComplete_schur_column`: the Schur functions of a row and of a
  column are the complete and the elementary functions.
* `FurtherTheory.SymmetricLimit.proj_ofComplete_powerSum`: the power sums are `∑ x_i ^ k`.
-/

noncomputable section

namespace FurtherTheory.SymmetricLimit

open MvPolynomial SymmetricFunctionRing

variable {R : Type*} [CommRing R]

/-- The series `∏ (1 - x_i T)` has the signed elementary polynomials as coefficients. -/
theorem elemSeries_X (N : ℕ) :
    JacobiTrudi.elemSeries (fun a : Fin N => (X a : MvPolynomial (Fin N) R)) Finset.univ =
      PowerSeries.mk fun k => (-1) ^ k * esymm (Fin N) R k := by
  ext1 k
  have h : ∀ a : Fin N, (1 : PowerSeries (MvPolynomial (Fin N) R)) -
      PowerSeries.C (X a) * PowerSeries.X = 1 + PowerSeries.C (-X a) * PowerSeries.X := fun a => by
    rw [map_neg, neg_mul, sub_eq_add_neg]
  rw [PowerSeries.coeff_mk, JacobiTrudi.elemSeries, Finset.prod_congr rfl fun a _ => h a,
    Finset.prod_one_add, map_sum, esymm, Finset.mul_sum, Finset.powersetCard_eq_filter,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow]
  by_cases hk : t.card = k
  · subst hk
    simp [Finset.prod_neg]
  · simp [hk, Ne.symm hk]

/-- The complete function of the variables is the complete polynomial. -/
theorem completeHom_X (N k : ℕ) :
    JacobiTrudi.completeHom (fun a : Fin N => (X a : MvPolynomial (Fin N) R)) k =
      hsymm (Fin N) R k := by
  have h := JacobiTrudi.prod_geomSeries_mul_elemSeries
    fun a : Fin N => (X a : MvPolynomial (Fin N) R)
  rw [elemSeries_X] at h
  have h' := congrArg (PowerSeries.coeff k) (left_inv_eq_right_inv h mk_esymm_mul_mk_hsymm)
  rwa [PowerSeries.coeff_mk] at h'

variable (R) in
/-- The value of the generator `h_(m+1)` in `N` variables. -/
theorem proj_ofComplete_X (N m : ℕ) :
    proj N (ofComplete R (X m)) =
      JacobiTrudi.completeHom (fun a : Fin N => (X a : MvPolynomial (Fin N) R)) (m + 1) := by
  rw [ofComplete, aeval_X, proj_complete, completeHom_X]

/-- **A Schur function in at least as many variables as its diagram has rows is the quotient of two
alternants.** -/
theorem proj_ofComplete_schur_mul (N : ℕ) (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ N) :
    proj N (ofComplete R (SymmetricFunction.schur R μ)) *
        Matrix.det (Matrix.of fun i j : Fin N =>
          (X j : MvPolynomial (Fin N) R) ^ (N - 1 - (i : ℕ))) =
      Matrix.det (Matrix.of fun i j : Fin N =>
        (X j : MvPolynomial (Fin N) R) ^ (μ.rowLen i + (N - 1 - (i : ℕ)))) := by
  rw [← JacobiTrudi.jtDet_completeHom_mul_alternant]
  exact congrArg (· * _) (JacobiTrudi.map_schur ((proj N).comp (ofComplete R)).toRingHom
    (JacobiTrudi.completeHom_zero _) (proj_ofComplete_X R N) μ hμ)

/-- A Schur function vanishes in fewer variables than its diagram has rows. -/
theorem proj_ofComplete_schur_eq_zero (N : ℕ) (μ : YoungDiagram) (hμ : N < μ.colLen 0) :
    proj N (ofComplete R (SymmetricFunction.schur R μ)) = 0 :=
  JacobiTrudi.map_schur_completeHom_eq_zero ((proj N).comp (ofComplete R)).toRingHom _
    (proj_ofComplete_X R N) μ hμ

/-- The Schur function of a row of `n + 1` cells is the complete function. -/
theorem proj_ofComplete_schur_row (N : ℕ) (μ : YoungDiagram) (hμ : μ.colLen 0 = 1) {n : ℕ}
    (hn : μ.rowLen 0 = n + 1) :
    proj N (ofComplete R (SymmetricFunction.schur R μ)) = hsymm (Fin N) R (n + 1) := by
  rw [SymmetricFunction.SmallDiagrams.schur_row_eq_X R hμ hn, proj_ofComplete_X, completeHom_X]

/-- The Schur function of a column is the elementary function. -/
theorem proj_ofComplete_schur_column (N : ℕ) (μ : YoungDiagram) (hμ : μ.rowLen 0 = 1) :
    proj N (ofComplete R (SymmetricFunction.schur R μ)) = esymm (Fin N) R (μ.colLen 0) := by
  have h := JacobiTrudi.map_schur ((proj N).comp (ofComplete R)).toRingHom (h := hsymm (Fin N) R)
    (hsymm_zero (Fin N) R) (fun m => (proj_ofComplete_X R N m).trans (completeHom_X N (m + 1)))
    μ le_rfl
  have h' := SymmetricFunction.skewDet_transpose (μ := μ) (η := ⊥) (h := hsymm (Fin N) R)
    (e := esymm (Fin N) R) le_rfl (TopologicalVertex.colLen_zero_mono bot_le) hμ.le
    (by rw [TopologicalVertex.rowLen_bot]; exact Nat.zero_le _) (hsymm_zero (Fin N) R) fun k => by
      have := congrArg (PowerSeries.coeff k) ((mul_comm _ _).trans
        (mk_esymm_mul_mk_hsymm (σ := Fin N) (R := R)))
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_one] at this
      simpa only [PowerSeries.coeff_mk] using this
  refine h.trans (Eq.trans ?_ (h'.trans ?_))
  · simp [JacobiTrudi.jtDet, TopologicalVertex.skewDet, TopologicalVertex.rowLen_bot]
  · rw [TopologicalVertex.skewDet, Matrix.det_fin_one, Matrix.of_apply,
      YoungDiagram.rowLen_transpose, YoungDiagram.rowLen_transpose,
      SymmetricFunction.SmallDiagrams.colLen_eq (μ := ⊥) (k := 0) fun i => by simp]
    simp [JacobiTrudi.extend]

/-- The value of a power sum. -/
theorem proj_ofComplete_powerSum (N k : ℕ) :
    proj N (ofComplete R (SymmetricFunction.powerSum R (k + 1))) = psum (Fin N) R (k + 1) := by
  have hc : ∀ j : ℕ, proj N (ofComplete R (SymmetricFunction.complete R (j : ℤ))) =
      JacobiTrudi.completeHom (fun a : Fin N => (X a : MvPolynomial (Fin N) R)) j := fun j => by
    cases j with
    | zero => rw [SymmetricFunction.complete_zero, map_one, map_one, JacobiTrudi.completeHom_zero]
    | succ j => rw [SymmetricFunction.complete_succ, proj_ofComplete_X]
  refine JacobiTrudi.eq_sum_pow_of_newton (fun a : Fin N => (X a : MvPolynomial (Fin N) R))
    (p := fun k => proj N (ofComplete R (SymmetricFunction.powerSum R k))) (fun j => ?_) k
  have h := congrArg (fun p => proj N (ofComplete R p)) (SymmetricFunction.succ_mul_complete R j)
  simpa only [map_mul, map_natCast, map_sum, hc] using h

end FurtherTheory.SymmetricLimit
