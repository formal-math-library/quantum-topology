/-
Two holes which cross at different times.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.JoinHole

/-!
# Two holes which cross at different times

The function `passHole` of the time and of two angles vanishes where one of its two factors does,
along a fibre at one time.  Its derivatives along the time and in the direction in which both angles
grow are independent.

## Main result

* `FurtherProofs.PropertyP.exists_deriv_passHole`
-/

open Complex Set
open scoped ComplexConjugate

noncomputable section

namespace FurtherProofs.PropertyP

/-- The hole along the fibre is at the time zero. -/
theorem fibreHole_eq_zero_iff {s : ℝ} {z : ℂ} (hz : ‖z‖ = 1) :
    fibreHole s z = 0 ↔ s = 0 ∧ z = 1 := by
  refine ⟨fun h => ?_, fun h => by simp [fibreHole, h.1, h.2]⟩
  have h1 : ((1 - s : ℝ) : ℂ) = (1 + s : ℝ) * z := by
    push_cast
    exact sub_eq_zero.1 h
  have h2 : (1 - s) ^ 2 = (1 + s) ^ 2 := by
    have h3 := congrArg norm h1
    rw [norm_mul, hz, mul_one, norm_real, norm_real] at h3
    exact (sq_eq_sq_iff_abs_eq_abs _ _).2 h3
  have h3 : s = 0 := by linarith
  exact ⟨h3, by simpa [h3] using h1.symm⟩

private theorem differentiableAt_fibreHole {σ : ℝ → ℝ} {g : ℝ → ℂ} {x : ℝ}
    (hσ : DifferentiableAt ℝ σ x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun u => fibreHole (σ u) (g u)) x := by
  have := ofRealCLM.differentiableAt.comp x hσ
  exact (this.const_sub 1).sub ((this.const_add 1).mul hg)

/-- Let `F` and `F'` be products with the hole along a fibre, where the angle is constant or changes
at the rate `q`.  At a zero of the hole their derivatives are independent. -/
private theorem exists_deriv_fibreHole_mul {σ σ' α : ℝ → ℝ} {r r' q : ℝ} {F F' G G' : ℝ → ℂ} {z : ℂ}
    (hF : ∀ u, F u = fibreHole (σ u) z * G u)
    (hF' : ∀ u, F' u = fibreHole (σ' u) (exp (α u * I)) * G' u)
    (hσ : HasDerivAt σ r 0) (hσ' : HasDerivAt σ' r' 0) (hα : HasDerivAt α q 0)
    (hG : DifferentiableAt ℝ G 0) (hG' : DifferentiableAt ℝ G' 0) (h0 : σ 0 = 0) (h0' : σ' 0 = 0)
    (hz : z = 1) (hα0 : exp (α 0 * I) = 1) (hGG : G 0 = G' 0) (hG0 : G' 0 ≠ 0) (hr : r ≠ 0)
    (hq : q ≠ 0) : ∃ w w' : ℂ, HasDerivAt F w 0 ∧ HasDerivAt F' w' 0 ∧ (w * conj w').im ≠ 0 := by
  rw [funext hF, funext hF']
  have h1 := ((hσ.ofReal_comp.const_sub 1).sub ((hσ.ofReal_comp.const_add 1).mul_const z)).mul
    hG.hasDerivAt
  have h2 := ((hσ'.ofReal_comp.const_sub 1).sub ((hσ'.ofReal_comp.const_add 1).mul
    (hα.ofReal_comp.mul_const I).cexp)).mul hG'.hasDerivAt
  refine ⟨-(2 * r) * G' 0, -(2 * r' + q * I) * G' 0, h1.congr_deriv ?_, h2.congr_deriv ?_, ?_⟩
  · simp only [Pi.sub_apply, h0, hz, hGG]
    push_cast
    ring
  · simp only [Pi.sub_apply, Pi.mul_apply, h0', hα0]
    push_cast
    ring
  · have h3 : -(2 * (r : ℂ)) * G' 0 * conj (-(2 * r' + q * I) * G' 0) =
        (2 * r * normSq (G' 0) : ℝ) * ⟨2 * r', -q⟩ := by
      rw [map_mul, mul_mul_mul_comm, mul_conj (G' 0), mk_eq_add_mul_I]
      simp only [map_neg, map_add, map_mul, conj_ofReal, conj_I, map_ofNat]
      push_cast
      ring
    rw [h3, im_ofReal_mul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hr) (normSq_pos.2 hG0).ne')
      (neg_ne_zero.2 hq)

/-- Along the time the cut-off function falls with the distance from the time zero. -/
private theorem exists_deriv_pairBump (s : ℝ) (z w : ℂ) :
    ∃ c : ℝ, 0 ≤ c ∧ HasDerivAt (fun u : ℝ => pairBump (s + u) z w) (-(c * s)) 0 := by
  by_cases h : 0 < z.re ∧ 0 < w.re
  · simp only [pairBump, if_pos h]
    have h1 := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      (2 - 100 * (s + 0) ^ 2 - 50 * (tanSq z + tanSq w)) |>.hasDerivAt
    have h2 : HasDerivAt (fun u : ℝ => 2 - 100 * (s + u) ^ 2 - 50 * (tanSq z + tanSq w))
        (-(200 * s)) 0 := by
      have h3 := (((hasDerivAt_id (0 : ℝ)).const_add s).pow 2).const_mul 100 |>.const_sub 2
        |>.sub_const (50 * (tanSq z + tanSq w))
      exact h3.congr_deriv (by simp; ring)
    refine ⟨deriv Real.smoothTransition (2 - 100 * (s + 0) ^ 2 - 50 * (tanSq z + tanSq w)) * 200,
      mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (by norm_num), ?_⟩
    refine (h1.comp 0 h2).congr_deriv ?_
    ring
  · simp only [pairBump, if_neg h]
    exact ⟨0, le_rfl, by simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)⟩

/-- The two holes do not cross. -/
private theorem not_fibreHole_eq_zero {η θ s : ℝ} {z w : ℂ} (hη : η = 1 ∨ η = -1)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (h : fibreHole (s + η * ((1 - θ) * pairBump s z w + θ) / 10 : ℝ) z = 0) :
    fibreHole (s - η * ((1 - θ) * pairBump s z w) / 10 : ℝ) w ≠ 0 := fun h' => by
  obtain ⟨h1, rfl⟩ := (fibreHole_eq_zero_iff hz).1 h
  obtain ⟨h2, rfl⟩ := (fibreHole_eq_zero_iff hw).1 h'
  have h3 := mul_nonneg (sub_nonneg.2 hθ.2) (pairBump_nonneg s 1 1)
  have h4 : η * (2 * ((1 - θ) * pairBump s 1 1) + θ) = 0 := by linarith
  have h5 : 2 * ((1 - θ) * pairBump s 1 1) + θ = 0 :=
    (mul_eq_zero.1 h4).resolve_left (by rcases hη with rfl | rfl <;> norm_num)
  have h6 : θ = 0 := by linarith [hθ.1]
  have h7 : pairBump s 1 1 = 0 := by
    rw [h6] at h5
    linarith
  have h8 : s = 0 := by
    rw [h7] at h2
    linarith
  rw [h8, pairBump, if_pos (by norm_num), tanSq,
    Real.smoothTransition.one_of_one_le (by norm_num)] at h7
  exact one_ne_zero h7

/-- **Two holes which cross at different times** are regular. -/
theorem exists_deriv_passHole {η θ s t β : ℝ} (hη : η = 1 ∨ η = -1) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (h : passHole η θ s (exp (quickAngle t * I)) (exp (β * I)) = 0) :
    ∃ w w' : ℂ, HasDerivAt (fun u : ℝ => passHole η θ (s + u)
        (exp (quickAngle t * I)) (exp (β * I))) w 0 ∧
      HasDerivAt (fun u : ℝ => passHole η θ s (exp (quickAngle (t + u) * I))
        (exp ((β + u : ℝ) * I))) w' 0 ∧ (w * conj w').im ≠ 0 := by
  have hα := hasDerivAt_quickAngle_add t
  have hE : DifferentiableAt ℝ (fun u : ℝ => exp (quickAngle (t + u) * I)) 0 :=
    (hα.ofReal_comp.mul_const I).cexp.differentiableAt
  have hB : DifferentiableAt ℝ (fun u : ℝ => exp ((β + u : ℝ) * I)) 0 := by fun_prop
  have hb' : DifferentiableAt ℝ (fun u : ℝ => pairBump s
      (exp (quickAngle (t + u) * I)) (exp ((β + u : ℝ) * I))) 0 :=
    ((contDiffAt_pairBump (norm_exp_ofReal_mul_I _) (norm_exp_ofReal_mul_I _)).differentiableAt
      (by simp)).comp 0 (f := fun u : ℝ =>
        (s, exp (quickAngle (t + u) * I), exp ((β + u : ℝ) * I)))
      ((differentiableAt_const s).prodMk (hE.prodMk hB))
  obtain ⟨k, hk, hb⟩ := exists_deriv_pairBump s (exp (quickAngle t * I)) (exp (β * I))
  set z := exp (quickAngle t * I) with hz
  set w := exp (β * I) with hw
  have hz1 : ‖z‖ = 1 := norm_exp_ofReal_mul_I _
  have hw1 : ‖w‖ = 1 := norm_exp_ofReal_mul_I _
  have hηη : η * η = 1 := by rcases hη with rfl | rfl <;> norm_num
  have hθ' := sub_nonneg.2 hθ.2
  have hp := mul_nonneg hθ' (pairBump_nonneg s z w)
  have hb1 := hb.const_mul (1 - θ)
  have hb2 := (hb'.const_mul (1 - θ)).hasDerivAt
  have hs := (hasDerivAt_id (0 : ℝ)).const_add s
  rcases mul_eq_zero.1 h with h1 | h1
  · obtain ⟨h2, h3⟩ := (fibreHole_eq_zero_iff hz1).1 h1
    have ht : t = 0 := by
      by_contra ht
      obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h3
      refine sin_quickAngle_ne_zero ht ?_
      rw [← mul_assoc, mul_left_inj' I_ne_zero] at hn
      rw [show quickAngle t = n * (2 * Real.pi) from mod_cast hn, mul_div_assoc,
        mul_div_cancel_left₀ _ two_ne_zero, Real.sin_int_mul_pi]
    refine exists_deriv_fibreHole_mul (fun _ => rfl) (fun _ => rfl)
      (hs.add (((hb1.add_const θ).const_mul η).div_const 10))
      ((((hb2.add_const θ).const_mul η).div_const 10).const_add s) hα
      (differentiableAt_fibreHole (hs.sub ((hb1.const_mul η).div_const 10)).differentiableAt
        (differentiableAt_const w))
      (differentiableAt_fibreHole
        (((hb2.const_mul η).div_const 10).const_sub s).differentiableAt hB)
      ?_ ?_ h3 ?_ ?_ ?_ ?_ ?_
    · rwa [add_zero]
    · rwa [add_zero, add_zero]
    · rwa [add_zero]
    · simp only [add_zero, hw]
      rfl
    · simp only [add_zero]
      exact not_fibreHole_eq_zero hη hθ hz1 hw1 h1
    · have h4 : s = -(η * ((1 - θ) * pairBump s z w + θ) / 10) := by linarith
      have h5 := mul_nonneg (mul_nonneg hθ' hk) (add_nonneg hp hθ.1)
      have h6 : 1 + η * ((1 - θ) * -(k * s)) / 10 =
          1 + (η * η) * ((1 - θ) * k * ((1 - θ) * pairBump s z w + θ)) / 100 := by
        nth_rw 1 [h4]
        ring
      rw [h6, hηη]
      positivity
    · exact ht ▸ (three_pos.trans three_lt_deriv_quickAngle).ne'
  · obtain ⟨h2, h3⟩ := (fibreHole_eq_zero_iff hw1).1 h1
    refine exists_deriv_fibreHole_mul (fun _ => mul_comm _ _) (fun _ => mul_comm _ _)
      (hs.sub ((hb1.const_mul η).div_const 10))
      (((hb2.const_mul η).div_const 10).const_sub s) ((hasDerivAt_id (0 : ℝ)).const_add β)
      (differentiableAt_fibreHole
        (hs.add (((hb1.add_const θ).const_mul η).div_const 10)).differentiableAt
        (differentiableAt_const z))
      (differentiableAt_fibreHole
        ((((hb2.add_const θ).const_mul η).div_const 10).const_add s).differentiableAt hE)
      ?_ ?_ h3 ?_ ?_ ?_ ?_ one_ne_zero
    · rwa [add_zero]
    · rwa [add_zero, add_zero]
    · rwa [add_zero]
    · simp only [add_zero, hz]
      rfl
    · simp only [add_zero]
      exact fun h4 => not_fibreHole_eq_zero hη hθ hz1 hw1 h4 h1
    · have h4 : s = η * ((1 - θ) * pairBump s z w) / 10 := by linarith
      have h5 := mul_nonneg (mul_nonneg hθ' hk) hp
      have h6 : 1 - η * ((1 - θ) * -(k * s)) / 10 =
          1 + (η * η) * ((1 - θ) * k * ((1 - θ) * pairBump s z w)) / 100 := by
        nth_rw 1 [h4]
        ring
      rw [h6, hηη]
      positivity

end FurtherProofs.PropertyP
