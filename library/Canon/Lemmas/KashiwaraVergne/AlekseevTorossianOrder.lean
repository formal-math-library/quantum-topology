import Canon.Lemmas.KashiwaraVergne.AlekseevTorossian

/-!
# The order of the factors in the Alekseev–Torossian map

The Alekseev–Torossian map conjugates the letter `y` by `e^{-(x + y)/2} Φ(y, -(x + y))`.  With the
factors in the other order the automorphism does not send `log (e^x e^y)` to `x + y`.

## Main results

* `KV.apply_ch_ne_of_conj_swap`
-/

namespace KV

open Ass

variable {K : Type*} [Field K]

/-- Let `e` and `p` be series with constant term `1`, the second without terms of degree one, such
that `e p` and `p e` conjugate `y` to the same series.  Then `e_x p_{xy} = p_{xx} e_y`. -/
theorem coeff_mul_coeff_eq_of_conj_eq {e p : Ass K (Fin 2)} (he : coeff [] e = 1)
    (hp : coeff [] p = 1) (hp' : ∀ i, coeff [i] p = 0)
    (h : e * p * gen 1 * Ring.inverse (e * p) = p * e * gen 1 * Ring.inverse (p * e)) :
    coeff [0] e * coeff [0, 1] p = coeff [0, 0] p * coeff [1] e := by
  have h₁ : coeff [] (e * p) = 1 := by simp [coeff_mul, he, hp]
  have h₂ : coeff [] (p * e) = 1 := by simp [coeff_mul, he, hp]
  let w := Ring.inverse (e * p) * (p * e)
  have hw : e * p * w = p * e := by
    rw [← mul_assoc, mul_inverse_of_coeff_nil h₁, one_mul]
  have h' : p * e * gen 1 = e * p * (gen 1 * w) := by
    have := congrArg (· * (p * e)) h.symm
    simpa only [mul_assoc, Ring.inverse_mul_cancel _ (isUnit_of_coeff_nil h₂), mul_one, w] using
      this
  have hc : w * gen 1 = gen 1 * w := by
    rw [mul_assoc (Ring.inverse (e * p)), h', ← mul_assoc,
      Ring.inverse_mul_cancel _ (isUnit_of_coeff_nil h₁), one_mul]
  have w₃ : coeff [0, 0, 1] w = 0 := by
    simpa [coeff_gen_mul, coeff_mul_gen] using congrArg (coeff [0, 0, 1, 1]) hc
  have w₀ := congrArg (coeff []) hw
  have w₁ := congrArg (coeff [1]) hw
  have w₂ := congrArg (coeff [0, 1]) hw
  have w₄ := congrArg (coeff [0, 0, 1]) hw
  simp [coeff_mul, Finset.sum_range_succ, he, hp, hp'] at w₀ w₁ w₂ w₄
  simp [w₀] at w₁
  simp [w₀, w₁] at w₂
  rw [w₀, w₁, w₃] at w₄
  linear_combination w₄ - coeff [0] e * w₂

variable [CharZero K]

/-- Let `Ψ` be a Drinfeld associator with parameter `1`, `z = -(x + y)`, and let `F = exp u` send
`x` to `g₁ x g₁⁻¹` for `g₁ = Ψ(x, z)` and `y` to `g y g⁻¹` for `g = Ψ(y, z) e^{z / 2}`.  Then `F`
does not send the Campbell–Hausdorff series of `x`, `y` to `x + y`. -/
theorem apply_ch_ne_of_conj_swap {Ψ : Ass K (Fin 2)}
    (h : Associator.IsDrinfeldAssociator (1 : K) Ψ) {u : Fin 2 → Ass K (Fin 2)}
    (hx : tanExp u (gen 0) = subst ![gen 0, -(gen 0 + gen 1)] Ψ * gen 0 *
      Ring.inverse (subst ![gen 0, -(gen 0 + gen 1)] Ψ))
    (hy : tanExp u (gen 1) = subst ![gen 1, -(gen 0 + gen 1)] Ψ *
        GradedCompletion.exp (-(1 / 2 : K) • (gen 0 + gen 1)) * gen 1 *
      Ring.inverse (subst ![gen 1, -(gen 0 + gen 1)] Ψ *
        GradedCompletion.exp (-(1 / 2 : K) • (gen 0 + gen 1)))) :
    tanExp u (ch (gen 0) (gen 1)) ≠ gen 0 + gen 1 := by
  intro hch
  obtain ⟨w, -, -, hwx, hwy, hwch, -, -⟩ := exists_tder_conj_of_isDrinfeldAssociator_one h
  have c₀ : coeff [] (gen 0 : Ass K (Fin 2)) = 0 := by simp [coeff_gen]
  have c₁ : coeff [] (gen 1 : Ass K (Fin 2)) = 0 := by simp [coeff_gen]
  have hu := isFilteredAlgHom_tanExp u
  have hw := isFilteredAlgHom_tanExp w
  have key : tanExp u (gen 1) = tanExp w (gen 1) := by
    have e₁ : tanExp u (ch (gen 0) (gen 1)) = tanExp w (ch (gen 0) (gen 1)) := hch.trans hwch.symm
    rw [hu.map_ch c₀ c₁, hw.map_ch c₀ c₁, hx.trans hwx.symm] at e₁
    have e₂ := congrArg GradedCompletion.exp e₁
    rw [exp_ch, exp_ch] at e₂
    have e₃ := congrArg (GradedCompletion.exp (-tanExp w (gen 0)) * ·) e₂
    simp only [← mul_assoc, exp_neg_mul_exp (hw.coeff_nil c₀), one_mul] at e₃
    have e₄ := congrArg GradedCompletion.log e₃
    rwa [GradedCompletion.log_exp (component_zero_eq_zero_iff.mpr (hu.coeff_nil c₁)),
      GradedCompletion.log_exp (component_zero_eq_zero_iff.mpr (hw.coeff_nil c₁))] at e₄
  obtain ⟨h0, hlin, h01, h10, h00, h11⟩ := coeff_of_isDrinfeldAssociator_one h
  have hb : ∀ p, coeff [] ((![gen 1, -(gen 0 + gen 1)] : Fin 2 → Ass K (Fin 2)) p) = 0 := by
    intro p
    fin_cases p <;> simp [coeff_gen]
  have hp : coeff [] (subst ![gen 1, -(gen 0 + gen 1)] Ψ : Ass K (Fin 2)) = 1 := by
    rw [coeff_nil_subst, h0]
  have e := coeff_mul_coeff_eq_of_conj_eq
    (e := GradedCompletion.exp (-(1 / 2 : K) • (gen 0 + gen 1))) (by simp [coeff_exp, coeff_one])
    hp (fun i => by rw [coeff_single_subst hb]; simp [hlin]) (hwy.symm.trans (key.symm.trans hy))
  rw [coeff_pair_subst hb, coeff_pair_subst hb] at e
  simp [Fin.sum_univ_two, coeff_gen, hlin, h01, h10, h00, h11, coeff_exp, Finset.sum_range_succ,
    coeff_one] at e

end KV
