/-
The abelian qKZ equation of two evaluation modules of the Yangian of sl(2) for the parameter 1.
-/
import Canon.Lemmas.QuantumGroup.Yangian.EvalPairSlTwo

/-!
# Solutions by quotients of Gamma values

For `ħ = 1` the R-matrix `R^{0,+}` of two evaluation modules of `sl(2)` is on each of four lines a
product of four Gamma values and their inverses.  The equation `f(z + 1) = R^{0,+}(z) f(z)` is
solved by a quotient of two Gamma values.

## Main definitions

* `AbelianQKZ.gammaSolution`: the solution.

## Main results

* `AbelianQKZ.gammaSolution_add_one`: the equation.
* `AbelianQKZ.continuousAt_gammaRatio`: zeros of the R-matrix.
-/

noncomputable section

open YangianEvalPair

namespace FurtherNotions.AbelianQKZ

/-- The solution on the line of `j`. -/
def gammaSolution (j : Fin 2 × Fin 2) (z : ℂ) : ℂ :=
  Complex.Gamma ((z + if j.1 = 0 then weightSign j.2 else 1) / 2) /
    Complex.Gamma ((z + if j.1 = 0 then 0 else 1 + weightSign j.2) / 2)

/-- Away from the integers the Gamma values are not zero. -/
theorem gamma_ne_zero {z : ℂ} (hz : ∀ m : ℤ, z ≠ m) (m : ℤ) : Complex.Gamma ((m + z) / 2) ≠ 0 :=
  Complex.Gamma_ne_zero fun n e => hz (-m - 2 * n) (by push_cast; linear_combination 2 * e)

/-- **The equation** `f(z + 1) = R(z) f(z)`. -/
theorem gammaSolution_add_one (j : Fin 2 × Fin 2) {z : ℂ} (hz : ∀ m : ℤ, z ≠ m) :
    gammaSolution j (z + 1) = gammaRatio true j z * gammaSolution j z := by
  obtain ⟨a, b⟩ := j
  have h := gamma_ne_zero hz
  fin_cases a <;> fin_cases b <;> simp [gammaSolution, gammaRatio, weightSign] <;> ring_nf <;>
    field_simp
  · exact (mul_div_mul_right _ _ (by simpa using h 0)).symm
  · exact (mul_div_mul_right _ _ (by simpa using h (-1))).symm
  · exact (mul_div_mul_right _ _ (by simpa using h 1)).symm
  · exact (mul_div_mul_right _ _ (by simpa using h 0)).symm

/-- The solution is meromorphic. -/
theorem meromorphicAt_gammaSolution (j : Fin 2 × Fin 2) (z : ℂ) :
    MeromorphicAt (gammaSolution j) z := by
  have h (f : ℂ → ℂ) (hf : AnalyticAt ℂ f z) : MeromorphicAt (fun z => Complex.Gamma (f z)) z :=
    (Meromorphic.Gamma (f z)).comp_analyticAt hf
  exact (h _ (by fun_prop)).div (h _ (by fun_prop))

/-- Away from the integers the solution is not zero. -/
theorem gammaSolution_ne_zero (j : Fin 2 × Fin 2) {z : ℂ} (hz : ∀ m : ℤ, z ≠ m) :
    gammaSolution j z ≠ 0 := by
  have h (m : ℤ) (x : ℂ) (hx : x = m) : Complex.Gamma ((z + x) / 2) ≠ 0 := by
    rw [hx, add_comm]
    exact gamma_ne_zero hz m
  obtain ⟨m, hm⟩ := weightSign_eq j.2
  refine div_ne_zero ?_ ?_ <;> split_ifs
  exacts [h m _ hm, h 1 _ (by simp), h 0 _ (by simp), h (1 + m) _ (by simp [hm])]

/-- Away from the integers the R-matrix is not zero. -/
theorem gammaRatio_ne_zero (j : Fin 2 × Fin 2) {z : ℂ} (hz : ∀ m : ℤ, z ≠ m) :
    gammaRatio true j z ≠ 0 := by
  refine left_ne_zero_of_mul (b := gammaSolution j z) ?_
  rw [← gammaSolution_add_one j hz]
  exact gammaSolution_ne_zero j fun m e => hz (m - 1) (by push_cast; linear_combination e)

/-- On two highest weights the R-matrix is continuous at the negative odd numbers, and vanishes. -/
theorem continuousAt_gammaRatio (N : ℕ) :
    ContinuousAt (gammaRatio true (0, 0)) (-(2 * N + 1)) ∧
      gammaRatio true (0, 0) (-(2 * N + 1)) = 0 := by
  have e : gammaRatio true (0, 0) = fun s => Complex.Gamma ((s + 2) / 2) * Complex.Gamma (s / 2) *
      ((Complex.Gamma ((s + 1) / 2))⁻¹ * (Complex.Gamma ((s + 1) / 2))⁻¹) := funext fun s => by
    rw [gammaRatio, if_pos rfl]
    simp only [weightSign, Matrix.cons_val_zero, div_eq_mul_inv, mul_inv]
    ring_nf
  have hg : Continuous fun z : ℂ => (Complex.Gamma z)⁻¹ := by
    simpa [one_div] using Complex.differentiable_one_div_Gamma.continuous
  have h (k : ℤ) : ContinuousAt Complex.Gamma ((2 * k + 1) / 2) :=
    (Complex.differentiableAt_Gamma _ fun m hm => by
      have : (2 * k + 1 : ℂ) = -(2 * m) := by linear_combination 2 * hm
      have : 2 * k + 1 = -(2 * m) := by exact_mod_cast this
      omega).continuousAt
  constructor
  · rw [e]
    refine ((ContinuousAt.comp (g := Complex.Gamma) ?_ (by fun_prop)).mul
      (ContinuousAt.comp (g := Complex.Gamma) ?_ (by fun_prop))).mul
      ((hg.comp (by fun_prop)).mul (hg.comp (by fun_prop))).continuousAt
    · convert h (-N) using 1
      push_cast
      ring
    · convert h (-N - 1) using 1
      push_cast
      ring
  · have h0 : (-(2 * N + 1 : ℂ) + 1) / 2 = -N := by ring
    simp only [e, h0, Complex.Gamma_neg_nat_eq_zero, inv_zero, mul_zero]

end FurtherNotions.AbelianQKZ

end
