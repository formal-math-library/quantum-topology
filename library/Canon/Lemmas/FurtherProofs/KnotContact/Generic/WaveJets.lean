/-
The jets of trigonometric polynomials at three points.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Jet
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Jets of trigonometric polynomials

A polynomial of degree at most eight is determined by its values and first two derivatives at three
points, as it has at most eight zeros.  So trigonometric polynomials have any given jets at three
points of the circle.

## Main results

* `KnotContact.exists_jet_wave_eq`
-/

open Polynomial

noncomputable section

namespace KnotContact

/-- The derivative of a trigonometric polynomial is one. -/
theorem deriv_wave (c : Fin 9 → Fin 3 → ℂ) :
    deriv (wave c) = wave fun k j => c k j * ((k : ℕ) * Complex.I) := by
  refine funext fun s => HasDerivAt.deriv ?_
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_pi.2 fun j => ?_)
  have h : ∀ k : Fin 9, HasDerivAt (fun z : ℂ => c k j * Complex.exp ((k : ℕ) * z * Complex.I))
      (c k j * ((k : ℕ) * Complex.I) * Complex.exp ((k : ℕ) * s * Complex.I)) (s : ℂ) := fun k => by
    have h1 := (((hasDerivAt_id (s : ℂ)).const_mul ((k : ℕ) : ℂ)).mul_const
      Complex.I).cexp.const_mul (c k j)
    refine h1.congr_deriv ?_
    simp
    ring
  exact (HasDerivAt.fun_sum fun k _ => h k).real_of_complex

/-- A polynomial of degree at most eight with given values of `p`, `z p'` and `z (z p')'` at three
points. -/
theorem exists_sum_mul_pow_eq {z : Fin 3 → ℂ} (hz : Function.Injective z) (h0 : ∀ i, z i ≠ 0)
    (w : Fin 3 → Fin 3 → ℂ) : ∃ c : Fin 9 → ℂ, ∀ i (l : Fin 3),
      ∑ k : Fin 9, c k * (k : ℕ) ^ (l : ℕ) * z i ^ (k : ℕ) = w i l := by
  let L : (Fin 9 → ℂ) →ₗ[ℂ] Fin 3 → Fin 3 → ℂ :=
    { toFun c i l := ∑ k : Fin 9, c k * (k : ℕ) ^ (l : ℕ) * z i ^ (k : ℕ)
      map_add' c d := by
        ext i l
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' r c := by
        ext i l
        simp [mul_assoc, Finset.mul_sum] }
  suffices h : Function.Injective L by
    obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Module.finrank_pi_fintype])).1 h w
    exact ⟨c, fun i l => congrFun (congrFun hc i) l⟩
  refine (injective_iff_map_eq_zero L).2 fun c hc => ?_
  let p (l : ℕ) : ℂ[X] := ∑ k : Fin 9, C (c k * (k : ℕ) ^ l) * X ^ (k : ℕ)
  have hp : ∀ i (l : Fin 3), (p l).eval (z i) = 0 := fun i l => by
    have h : ∑ k : Fin 9, c k * (k : ℕ) ^ (l : ℕ) * z i ^ (k : ℕ) = 0 :=
      congrFun (congrFun hc i) l
    simpa [p, eval_finsetSum] using h
  have hd : ∀ l, p (l + 1) = X * derivative (p l) := fun l => by
    simp only [p, derivative_sum, Finset.mul_sum, derivative_C_mul_X_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases Nat.eq_zero_or_pos (k : ℕ) with h | h
    · simp [h]
    · rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel h, pow_succ, mul_assoc]
  have hdvd : ∀ i, (X - C (z i)) ^ 3 ∣ p 0 := fun i => by
    by_cases hp0 : p 0 = 0
    · simp [hp0]
    have h1 : (derivative (p 0)).eval (z i) = 0 := by
      have h := hp i 1
      rw [Fin.val_one, hd, eval_mul, eval_X] at h
      exact (mul_eq_zero.1 h).resolve_left (h0 i)
    have h2 : (derivative (derivative (p 0))).eval (z i) = 0 := by
      have h := hp i 2
      rw [Fin.val_two, hd, hd, eval_mul, eval_X, derivative_mul, derivative_X, one_mul, eval_add,
        h1, zero_add, eval_mul, eval_X] at h
      exact (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (h0 i))).resolve_left (h0 i)
    refine (le_rootMultiplicity_iff hp0).1
      ((lt_rootMultiplicity_iff_isRoot_iterate_derivative hp0 (n := 2)).2 fun m hm => ?_)
    interval_cases m
    exacts [hp i 0, h1, h2]
  have hdeg : (p 0).natDegree ≤ 8 := natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 k.isLt)
  have hp0 : p 0 = 0 := by
    refine eq_zero_of_dvd_of_natDegree_lt (Finset.prod_dvd_of_coprime (t := Finset.univ)
      (fun i _ j _ hij => (pairwise_coprime_X_sub_C hz hij).pow) fun i _ => hdvd i) ?_
    rw [natDegree_prod_of_monic _ _ fun i _ => (monic_X_sub_C _).pow 3]
    simpa using Nat.lt_succ_of_le hdeg
  funext k
  have h := congrArg (fun q : ℂ[X] => q.coeff k) hp0
  simpa [p, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using h

/-- **Jets at three points** of the circle are prescribed by trigonometric polynomials. -/
theorem exists_jet_wave_eq {x : Fin 3 → ℝ}
    (hx : ∀ i j, i ≠ j → ∀ k : ℤ, x i - x j ≠ k * (2 * Real.pi)) (v : Fin 3 → Fin 3 → Space) :
    ∃ c, ∀ i, jet (wave c) (x i) = v i := by
  have hz : Function.Injective fun i => Complex.exp (x i * Complex.I) := fun i j h => by
    by_contra hij
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    refine hx i j hij n (Complex.ofReal_injective ?_)
    have h1 : ((x i : ℂ) - x j) * Complex.I = (n * (2 * Real.pi)) * Complex.I := by
      linear_combination hn
    simpa using mul_right_cancel₀ Complex.I_ne_zero h1
  choose c hc using fun j : Fin 3 => exists_sum_mul_pow_eq hz (fun i => Complex.exp_ne_zero _)
    fun i l => ((v i l j : ℝ) : ℂ) * (Complex.I ^ (l : ℕ))⁻¹
  refine ⟨fun k j => c j k, fun i => ?_⟩
  have key : ∀ l : Fin 3, wave (fun k j => c j k * ((k : ℕ) * Complex.I) ^ (l : ℕ)) (x i) =
      v i l := fun l => by
    ext j
    have h : ∑ k : Fin 9, c j k * ((k : ℕ) * Complex.I) ^ (l : ℕ) *
        Complex.exp ((k : ℕ) * x i * Complex.I) = (v i l j : ℝ) := by
      rw [← inv_mul_cancel_right₀ (pow_ne_zero l Complex.I_ne_zero) ((v i l j : ℝ) : ℂ), ← hc j i l,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_assoc ((k : ℕ) : ℂ), Complex.exp_nat_mul]
      ring
    exact (congrArg Complex.re h).trans (Complex.ofReal_re _)
  funext l
  fin_cases l
  · simpa [jet] using key 0
  · simpa [jet, deriv_wave] using key 1
  · simpa [jet, deriv_wave, mul_assoc, pow_two] using key 2

end KnotContact
