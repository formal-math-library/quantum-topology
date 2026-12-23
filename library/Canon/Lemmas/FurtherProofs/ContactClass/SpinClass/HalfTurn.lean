/-
Half turns under linear maps, and loops that bound a square up to two half turns.
-/
import Canon.Lemmas.ContinuousLog.Basic
import Canon.Lemmas.FloerAnalysis.SpinClass.SpinorLift

/-!
# Half turns

Under a linear map of the plane of positive determinant a half turn of a vector becomes a half
turn in the same direction.  Hence a function without zeros on a square, which makes half turns
in one direction along two opposite sides, gives a loop that turns zero times: the third side
followed by the opposite of the fourth one run backwards.

## Main results

* `FurtherProofs.ContactClass.log_sub_eq_of_halfTurn`: the logarithm along a half turn.
* `FurtherProofs.ContactClass.winds_zero_of_halfTurns`: the square.
-/

open Set Function PoleDegree ComplexConjugate FloerAnalysis.SpinClass
open scoped Real

noncomputable section

namespace FurtherProofs.ContactClass

/-- The area of the images of two vectors of the plane. -/
theorem im_conj_mul_map (R : ℂ →ₗ[ℝ] ℂ) (a b : ℂ) :
    (conj (R a) * R b).im = (conj a * b).im * (conj (R 1) * R Complex.I).im := by
  have e : ∀ c : ℂ, R c = c.re • R 1 + c.im • R Complex.I := fun c => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  rw [e a, e b]
  simp
  ring

/-- Continuous functions on an interval with one exponential change by the same amount. -/
theorem sub_eq_of_exp_eq {a b : ℝ} (hab : a ≤ b) {l l' : ℝ → ℂ} (hl : ContinuousOn l (Icc a b))
    (hl' : ContinuousOn l' (Icc a b))
    (he : ∀ t ∈ Icc a b, Complex.exp (l t) = Complex.exp (l' t)) : l b - l a = l' b - l' a := by
  have hP : ∀ {f : ℝ → ℂ}, ContinuousOn f (Icc a b) →
      Continuous fun t => f (projIcc a b hab t) := fun hf =>
    hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun t => (projIcc a b hab t).2
  have h := log_sub_eq (hP hl) (hP hl') fun t => he _ (projIcc a b hab t).2
  have h1 := h a
  have h2 := h b
  simp only [projIcc_left, projIcc_right] at h1 h2
  linear_combination h2 - h1

/-- **A half turn under a linear map.**  A logarithm along the image of a half turn changes by
half a period, in the direction of the turn times the sign of the determinant. -/
theorem log_sub_eq_of_halfTurn {R : ℂ →ₗ[ℝ] ℂ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hR : 0 < σ * (conj (R 1) * R Complex.I).im) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {z : ℂ} (hz : z ≠ 0)
    {l : ℝ → ℂ} (hl : ContinuousOn l (Icc 0 π))
    (he : ∀ t ∈ Icc 0 π, Complex.exp (l t) = R (Circle.exp (ε * t) * z)) :
    l π - l 0 = σ * ε * (π * Complex.I) := by
  have h00 : (0 : ℝ) ∈ Icc 0 π := left_mem_Icc.2 Real.pi_pos.le
  have h1π : π ∈ Icc 0 π := right_mem_Icc.2 Real.pi_pos.le
  set κ : ℝ := σ * ε with hκ
  have hκ1 : κ = 1 ∨ κ = -1 := by
    rcases hσ with rfl | rfl <;> rcases hε with rfl | rfl <;> simp [hκ]
  have hRz : R z ≠ 0 := by
    have h := he 0 h00
    simp only [mul_zero, Circle.exp_zero, Circle.coe_one, one_mul] at h
    rw [← h]
    exact Complex.exp_ne_zero _
  set ν := Complex.normSq (R z) with hν
  have hν0 : 0 < ν := Complex.normSq_pos.2 hRz
  set c : ℂ := conj (R z) * (-(κ * Complex.I)) with hc
  have hc0 : c ≠ 0 := by
    refine mul_ne_zero (fun h => hRz (by simpa using h))
      (neg_ne_zero.2 (mul_ne_zero ?_ Complex.I_ne_zero))
    rcases hκ1 with h | h <;> simp [h]
  -- the direction of the turn, a quarter back
  set f : ℝ → ℂ := fun t => R (Circle.exp (ε * t) * z) * c with hf
  have hf0 : f 0 = ν * (-κ * Complex.I) := by
    simp only [hf, hc, mul_zero, Circle.exp_zero, Circle.coe_one, one_mul, hν, ← Complex.mul_conj]
    ring
  have hfπ : f π = ν * (κ * Complex.I) := by
    have e : (Circle.exp (ε * π) : ℂ) * z = -z := by
      rcases hε with rfl | rfl <;> simp [Circle.coe_exp]
    simp only [hf, e, map_neg, hc, hν, ← Complex.mul_conj]
    ring
  have hre : ∀ t, (f t).re =
      Real.sin t * (σ * (conj (R 1) * R Complex.I).im) * Complex.normSq z := fun t => by
    have h1 : (f t).re = κ * (conj (R z) * R (Circle.exp (ε * t) * z)).im := by
      simp [hf, hc]
      ring
    have h2 : (conj z * ((Circle.exp (ε * t) : ℂ) * z)).im = ε * Real.sin t * Complex.normSq z := by
      rw [show conj z * ((Circle.exp (ε * t) : ℂ) * z) =
          (Complex.normSq z : ℂ) * Circle.exp (ε * t) by rw [← Complex.mul_conj]; ring,
        Complex.im_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      rcases hε with rfl | rfl <;> simp [mul_comm]
    rw [h1, im_conj_mul_map, h2, hκ]
    have : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    linear_combination σ * Real.sin t * Complex.normSq z * (conj (R 1) * R Complex.I).im * this
  have hslit : ∀ t ∈ Icc 0 π, f t ∈ Complex.slitPlane := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · subst h
      rw [hf0]
      right
      rcases hκ1 with h | h <;> simp [h, hν0.ne']
    rcases ht.2.eq_or_lt with h' | h'
    · subst h'
      rw [hfπ]
      right
      rcases hκ1 with h | h <;> simp [h, hν0.ne']
    left
    rw [hre]
    exact mul_pos (mul_pos (Real.sin_pos_of_pos_of_lt_pi h h') hR) (Complex.normSq_pos.2 hz)
  have hfc : Continuous f := by
    have := R.continuous_of_finiteDimensional
    fun_prop
  have key := sub_eq_of_exp_eq Real.pi_pos.le hl
    (l' := fun t => Complex.log (f t) - Complex.log c)
    ((hfc.continuousOn.clog hslit).sub continuousOn_const) fun t ht => by
      rw [Complex.exp_sub, Complex.exp_log (Complex.slitPlane_ne_zero (hslit t ht)),
        Complex.exp_log hc0, he t ht, hf, mul_div_cancel_right₀ _ hc0]
  rw [key]
  simp only [hf0, hfπ]
  rw [Complex.log_ofReal_mul hν0 (by rcases hκ1 with h | h <;> simp [h]),
    Complex.log_ofReal_mul hν0 (by rcases hκ1 with h | h <;> simp [h])]
  rcases hκ1 with h | h <;> rw [← Complex.ofReal_mul, ← hκ, h] <;>
    simp [Complex.log_I, Complex.log_neg_I] <;> ring

/-- **A square with two half turns.**  A function without zeros on a square makes half turns in
one direction along the sides over `0` and `π`.  The loop which follows the lower side and returns
along the opposite of the upper one turns zero times. -/
theorem winds_zero_of_halfTurns {N : ℝ × ℝ → ℂ} (hN : ContinuousOn N (Icc 0 π ×ˢ Icc 0 π))
    (h0 : ∀ p ∈ Icc 0 π ×ˢ Icc 0 π, N p ≠ 0) {R₀ R₁ : ℂ →ₗ[ℝ] ℂ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hR₀ : 0 < σ * (conj (R₀ 1) * R₀ Complex.I).im)
    (hR₁ : 0 < σ * (conj (R₁ 1) * R₁ Complex.I).im) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {z₀ z₁ : ℂ}
    (hz₀ : z₀ ≠ 0) (hz₁ : z₁ ≠ 0)
    (hN₀ : ∀ τ ∈ Icc 0 π, N (0, τ) = R₀ (Circle.exp (ε * τ) * z₀))
    (hN₁ : ∀ τ ∈ Icc 0 π, N (π, τ) = R₁ (Circle.exp (ε * τ) * z₁)) {g : ℝ → ℂ}
    (hg : Continuous g) (hp : Periodic g (2 * π)) (h₁ : ∀ t ∈ Icc 0 π, g t = N (t, 0))
    (h₂ : ∀ t ∈ Icc 0 π, g (2 * π - t) = -N (t, π)) : Winds g 0 := by
  have h00 : (0 : ℝ) ∈ Icc 0 π := left_mem_Icc.2 Real.pi_pos.le
  have h1π : π ∈ Icc 0 π := right_mem_Icc.2 Real.pi_pos.le
  obtain ⟨l, hl, hle⟩ := ContinuousLog.hasLogOn_of_isCompact_convex
    (isCompact_Icc.prod isCompact_Icc) ((convex_Icc _ _).prod (convex_Icc _ _)) hN h0
  have hg0 : ∀ θ, g θ ≠ 0 := fun θ => by
    obtain ⟨t, ht, e⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos θ
    rw [e]
    rcases le_total t π with h | h
    · rw [h₁ t ⟨ht.1, h⟩]
      exact h0 _ ⟨⟨ht.1, h⟩, h00⟩
    · rw [show t = 2 * π - (2 * π - t) by ring, h₂ _ ⟨by linarith [ht.2], by linarith⟩]
      exact neg_ne_zero.2 (h0 _ ⟨⟨by linarith [ht.2], by linarith⟩, h1π⟩)
  obtain ⟨n, L, hL, hLe, hn⟩ := exists_winds hg hg0 hp
  have e₁ := sub_eq_of_exp_eq Real.pi_pos.le hL.continuousOn (l' := fun t => l (t, 0))
    (hl.comp (by fun_prop) fun t ht => ⟨ht, h00⟩) fun t ht => by
      rw [hLe, h₁ t ht, hle _ ⟨ht, h00⟩]
  have e₂ := sub_eq_of_exp_eq Real.pi_pos.le (l := fun t => L (2 * π - t))
    (hL.comp (by fun_prop)).continuousOn (l' := fun t => l (t, π) + π * Complex.I)
    ((hl.comp (f := fun t : ℝ => (t, π)) (by fun_prop) fun t ht => ⟨ht, h1π⟩).add
      continuousOn_const) fun t ht => by
      rw [hLe, h₂ t ht, hle _ ⟨ht, h1π⟩, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have e₃ := log_sub_eq_of_halfTurn hσ hR₀ hε hz₀ (l := fun τ => l (0, τ))
    (hl.comp (by fun_prop) fun t ht => ⟨h00, ht⟩) fun τ hτ => by
      rw [← hle _ ⟨h00, hτ⟩, hN₀ τ hτ]
  have e₄ := log_sub_eq_of_halfTurn hσ hR₁ hε hz₁ (l := fun τ => l (π, τ))
    (hl.comp (by fun_prop) fun t ht => ⟨h1π, ht⟩) fun τ hτ => by
      rw [← hle _ ⟨h1π, hτ⟩, hN₁ τ hτ]
  refine ⟨L, hL, hLe, ?_⟩
  simp only [sub_zero, show 2 * π - π = π by ring] at e₁ e₂
  push_cast
  linear_combination e₁ - e₂ + e₃ - e₄

end FurtherProofs.ContactClass
