/-
The value of the quadratic Gauss sum of an even modulus.
-/
import Canon.Lemmas.GaussSum.Chirp
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

/-!
# The value of the quadratic Gauss sum of an even modulus

For even `L > 0` the sum `∑_{t < L} exp (-π i t² / L)` is `√L exp (-π i / 4)`.  The proof is
Landsberg's: near the real point `-1 / L` the theta series behaves like the Gauss sum over
`L √t`, and two applications of its modular transformation turn it into a series tending to `1`.

## Main results

* `GaussSum.chirpSum_eq_sqrt_mul`
-/

noncomputable section

open Complex Filter Topology

namespace GaussSum

variable {L : ℕ}

/-- The point `-1 / L + i t`. -/
private def nearPoint (L : ℕ) (t : ℝ) : ℂ := -1 / L + I * t

/-- The theta series at `-1 / L + i t` is a sum over the residues of even theta kernels. -/
private theorem hasSum_theta_nearPoint (hL : Even L) (hpos : 0 < L) {t : ℝ} (ht : 0 < t) :
    jacobiTheta (nearPoint L t) = ∑ j : Fin L, chirp L (j : ℕ) *
      (HurwitzZeta.evenKernel (((j : ℕ) / L : ℝ) : UnitAddCircle) (L ^ 2 * t) : ℂ) := by
  have : NeZero L := ⟨hpos.ne'⟩
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hpos.ne'
  set F : ℤ → ℂ := fun n => cexp (Real.pi * I * (n : ℂ) ^ 2 * nearPoint L t) with hF
  let e : Fin L × ℤ ≃ ℤ := (Equiv.prodComm _ _).trans (Int.divModEquiv L).symm
  have he : ∀ p : Fin L × ℤ, e p = (p.1 : ℕ) + p.2 * L := fun p => by
    simp [e, Int.divModEquiv, add_comm]
  have hval : ∀ (j : Fin L) (n : ℤ), F (e (j, n)) = chirp L (j : ℕ) *
      (Real.exp (-Real.pi * (n + (j : ℕ) / (L : ℝ)) ^ 2 * ((L : ℝ) ^ 2 * t)) : ℂ) := by
    intro j n
    have hsplit : F (e (j, n)) = chirp L ((j : ℕ) + n * L) *
        cexp (-Real.pi * (((j : ℕ) + n * L : ℤ) : ℂ) ^ 2 * t) := by
      rw [hF, he, chirp, ← Complex.exp_add]
      simp only [nearPoint]
      congr 1
      push_cast
      ring_nf
      rw [I_sq]
      ring
    rw [hsplit, chirp_add_int_mul hL]
    congr 1
    rw [ofReal_exp]
    congr 1
    have hLC : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hpos.ne'
    push_cast
    field_simp
    ring
  have hj : ∀ j : Fin L, HasSum (fun n => F (e (j, n))) (chirp L (j : ℕ) *
      (HurwitzZeta.evenKernel (((j : ℕ) / L : ℝ) : UnitAddCircle) (L ^ 2 * t) : ℂ)) := by
    intro j
    simp only [hval]
    exact (hasSum_ofReal.2 (HurwitzZeta.hasSum_int_evenKernel _ (by positivity))).mul_left _
  have hsum : Summable F := by
    have him : 0 < (nearPoint L t).im := by simp [nearPoint, ht]
    refine (hasSum_jacobiTheta₂_term 0 him).summable.congr fun n => ?_
    simp [hF, jacobiTheta₂_term]
  have htot : HasSum (fun p => F (e p)) (jacobiTheta (nearPoint L t)) :=
    e.hasSum_iff.2 hsum.hasSum
  exact (htot.prod_fiberwise hj).unique (hasSum_fintype _)

/-- Near `-1 / L` the theta series is the Gauss sum over `L √t`. -/
private theorem tendsto_sqrt_mul_theta_nearPoint (hL : Even L) (hpos : 0 < L) :
    Tendsto (fun t : ℝ => (√t : ℂ) * jacobiTheta (nearPoint L t)) (𝓝[>] 0)
      (𝓝 (chirpSum L / L)) := by
  have hLr : (0 : ℝ) < L := Nat.cast_pos.2 hpos
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, (∑ j : Fin L, chirp L (j : ℕ) *
      ((HurwitzZeta.cosKernel (((j : ℕ) / L : ℝ) : UnitAddCircle) (1 / (L ^ 2 * t)) / L : ℝ) : ℂ)) =
      (√t : ℂ) * jacobiTheta (nearPoint L t) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [hasSum_theta_nearPoint hL hpos ht, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, ← ofReal_mul]
    congr 2
    rw [HurwitzZeta.evenKernel_functional_equation, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hLr.le]
    have := Real.sqrt_ne_zero'.2 ht
    field_simp
  refine Tendsto.congr' hev ?_
  rw [chirpSum, ← Fin.sum_univ_eq_sum_range (fun i => chirp L i), Finset.sum_div]
  refine tendsto_finsetSum _ fun j _ => ?_
  obtain ⟨p, hp, hO⟩ := HurwitzZeta.isBigO_atTop_cosKernel_sub
    ((((j : ℕ) / L : ℝ)) : UnitAddCircle)
  have hexp : Tendsto (fun x : ℝ => Real.exp (-p * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hp))
  have hcos : Tendsto (fun x => HurwitzZeta.cosKernel (((j : ℕ) / L : ℝ) : UnitAddCircle) x)
      atTop (𝓝 1) := by
    simpa using (hO.trans_tendsto hexp).add_const 1
  have hinv : Tendsto (fun t : ℝ => 1 / ((L : ℝ) ^ 2 * t)) (𝓝[>] 0) atTop := by
    refine (tendsto_inv_nhdsGT_zero.const_mul_atTop (inv_pos.2 (pow_pos hLr 2))).congr fun t => ?_
    rw [one_div, mul_inv]
  have h := (((hcos.comp hinv).div_const (L : ℝ)).ofReal).const_mul (chirp L (j : ℕ))
  rw [ofReal_div, ofReal_one, ofReal_natCast, ← mul_div_assoc, mul_one] at h
  exact h

/-- The theta series has period `2`. -/
private theorem jacobiTheta_two_mul_add (k : ℕ) (τ : ℂ) :
    jacobiTheta (2 * k + τ) = jacobiTheta τ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih, show 2 * ((k + 1 : ℕ) : ℂ) + τ = 2 + (2 * k + τ) by push_cast; ring,
      jacobiTheta_two_add]

/-- The modular transformation of the theta series, on the upper half plane. -/
private theorem jacobiTheta_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) * jacobiTheta τ := by
  have h := jacobiTheta_S_smul ⟨τ, hτ⟩
  rw [UpperHalfPlane.modular_S_smul] at h
  rw [neg_div, one_div, ← inv_neg]
  exact h

/-- For even `L > 0` the quadratic Gauss sum `∑_{t < L} exp (-π i t² / L)` is
`√L exp (-π i / 4)`. -/
theorem chirpSum_eq_sqrt_mul (hL : Even L) (hpos : 0 < L) :
    chirpSum L = (√(L : ℝ) : ℂ) * cexp (-(Real.pi * I / 4)) := by
  have hLr : (0 : ℝ) < L := Nat.cast_pos.2 hpos
  have hLC : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hpos.ne'
  -- the second transform
  set u : ℝ → ℂ := fun t => 1 / L + I * (1 / ((L : ℝ) ^ 2 * t) : ℝ) with hu
  have key : ∀ᶠ t : ℝ in 𝓝[>] 0, jacobiTheta (u t) =
      ((L : ℂ) ^ 2 / (1 - I * L * t)) ^ (1 / 2 : ℂ) * (t + I / L) ^ (1 / 2 : ℂ) *
        ((√t : ℂ) * jacobiTheta (nearPoint L t)) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hτ : 0 < (nearPoint L t).im := by simp [nearPoint, ht]
    have hτ0 : nearPoint L t ≠ 0 := fun h => by simp [h] at hτ
    have hd : (1 - I * L * t : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
    have htC : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    set w : ℂ := -1 / nearPoint L t - L with hw
    have hwv : w = I * ((L : ℂ) ^ 2 * t / (1 - I * L * t)) := by
      have hN : nearPoint L t = -(1 - I * L * t) / L := by
        simp only [nearPoint]
        field_simp
        ring
      rw [hw, hN]
      field_simp
      exact sub_sub_cancel _ _
    have hwu : -1 / w = u t := by
      rw [hwv, hu]
      push_cast
      field_simp
      ring_nf
      rw [I_sq]
      exact add_comm _ _
    have hwim : 0 < w.im := by
      rw [hw, sub_im, natCast_im, sub_zero, neg_div, neg_im, one_div, inv_im, neg_div, neg_neg]
      exact div_pos hτ (normSq_pos.2 hτ0)
    obtain ⟨k, hk⟩ := hL
    have hper : jacobiTheta w = jacobiTheta (-1 / nearPoint L t) := by
      rw [← jacobiTheta_two_mul_add k w, hw, hk]
      congr 1
      push_cast
      ring
    rw [← hwu, jacobiTheta_neg_one_div hwim, hper, jacobiTheta_neg_one_div hτ]
    have e₁ : -I * w = (t : ℂ) * ((L : ℂ) ^ 2 / (1 - I * L * t)) := by
      rw [hwv]
      linear_combination (-((L : ℂ) ^ 2 * t / (1 - I * L * t))) * I_sq
    have e₂ : -I * nearPoint L t = t + I / L := by
      simp only [nearPoint]
      linear_combination (-(t : ℂ)) * I_sq
    have hc : ((L : ℂ) ^ 2 / (1 - I * L * t)) ≠ 0 := div_ne_zero (pow_ne_zero 2 hLC) hd
    rw [e₁, e₂, cpow_def_of_ne_zero (mul_ne_zero htC hc), log_ofReal_mul ht hc, add_mul,
      Complex.exp_add, ← cpow_def_of_ne_zero hc]
    have e₃ : cexp ((Real.log t : ℂ) * (1 / 2)) = (√t : ℂ) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht, ofReal_exp]
      congr 1
      push_cast
      exact rfl
    rw [e₃]
    ring
  have hone : Tendsto (fun t : ℝ => jacobiTheta (u t)) (𝓝[>] 0) (𝓝 1) := by
    have him : Tendsto u (𝓝[>] 0) (comap Complex.im atTop) := by
      rw [tendsto_comap_iff]
      have hinv : Tendsto (fun t : ℝ => 1 / ((L : ℝ) ^ 2 * t)) (𝓝[>] 0) atTop := by
        refine (tendsto_inv_nhdsGT_zero.const_mul_atTop (inv_pos.2 (pow_pos hLr 2))).congr
          fun t => ?_
        rw [one_div, mul_inv]
      refine hinv.congr fun t => ?_
      simp [hu, -one_div, -ofReal_div]
    have hexp : Tendsto (fun τ : ℂ => Real.exp (-Real.pi * τ.im)) (comap Complex.im atTop) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_comap.const_mul_atTop_of_neg (neg_lt_zero.2 Real.pi_pos))
    simpa [Function.comp_def] using
      ((isBigO_at_im_infty_jacobiTheta_sub_one.trans_tendsto hexp).comp him).add_const 1
  have hlim : Tendsto (fun t : ℝ => ((L : ℂ) ^ 2 / (1 - I * L * t)) ^ (1 / 2 : ℂ) *
      (t + I / L) ^ (1 / 2 : ℂ) * ((√t : ℂ) * jacobiTheta (nearPoint L t))) (𝓝[>] 0)
      (𝓝 ((L : ℂ) * (I / L) ^ (1 / 2 : ℂ) * (chirpSum L / L))) := by
    refine (Tendsto.mul ?_ ?_).mul (tendsto_sqrt_mul_theta_nearPoint hL hpos)
    · have hsq : (L : ℂ) = ((L : ℂ) ^ 2 / (1 - I * L * ((0 : ℝ) : ℂ))) ^ (1 / 2 : ℂ) := by
        rw [ofReal_zero, mul_zero, sub_zero, div_one,
          show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← ofReal_natCast, ← ofReal_pow,
          ← ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq hLr.le]
      conv => arg 3; rw [hsq]
      refine tendsto_nhdsWithin_of_tendsto_nhds (ContinuousAt.tendsto ?_)
      refine ContinuousAt.cpow ?_ continuousAt_const ?_
      · exact continuousAt_const.div (by fun_prop) (by simp)
      · simp [slitPlane, ← Nat.cast_pow, hpos]
    · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have hh : ContinuousAt (fun t : ℝ => ((t : ℂ) + I / L) ^ (1 / 2 : ℂ)) 0 :=
        ContinuousAt.cpow (by fun_prop) continuousAt_const (by simp [slitPlane, hpos.ne'])
      simpa using hh.tendsto
  have h1 := tendsto_nhds_unique (hlim.congr' (key.mono fun t h => h.symm)) hone
  have hsqrtI : (I / L : ℂ) ^ (1 / 2 : ℂ) = cexp (Real.pi * I / 4) * ((√(L : ℝ))⁻¹ : ℝ) := by
    have hIL : (I / L : ℂ) = ((((L : ℝ))⁻¹ : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [hIL, cpow_def_of_ne_zero (mul_ne_zero (by simp [hLC]) I_ne_zero),
      log_ofReal_mul (inv_pos.2 hLr) I_ne_zero, log_I, add_mul, Complex.exp_add,
      ← Real.sqrt_inv, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (inv_pos.2 hLr), ofReal_exp,
      mul_comm (cexp (Real.pi * I / 4))]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  rw [hsqrtI] at h1
  have hs : (√(L : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hLr)
  have hE : cexp (Real.pi * I / 4) * cexp (-(Real.pi * I / 4)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  push_cast at h1
  field_simp at h1
  linear_combination cexp (-(Real.pi * I / 4)) * h1 - chirpSum L * hE

end GaussSum

end
