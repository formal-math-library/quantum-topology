/-
Two holes which are joined at their crossing, in three angles.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.QuickAngle

/-!
# Two joined holes

The function `joinHole` of two holes which are joined at their crossing vanishes only at the time
zero.  We compute its derivatives there in terms of the two angles: the holes are transversal.

## Main results

* `FurtherProofs.PropertyP.contDiffAt_pairBump`: the cut-off function is smooth.
* `FurtherProofs.PropertyP.exists_hasDerivAt_joinHole`: the derivatives at a zero.
* `FurtherProofs.PropertyP.exists_deriv_joinHole`: the derivatives along the time and along the
  collar are linearly independent.
-/

open scoped ContDiff ComplexConjugate
open Complex Set Filter Topology

noncomputable section

namespace FurtherProofs.PropertyP

theorem pairBump_comm (s : ℝ) (z w : ℂ) : pairBump s z w = pairBump s w z := by
  simp only [pairBump, and_comm (a := 0 < z.re), add_comm (tanSq z)]

private theorem pairBump_eq_zero {s : ℝ} {z w : ℂ} (hz : z.re < 1 / 2) (hw : w.re < 11 / 10) :
    pairBump s z w = 0 := by
  unfold pairBump
  split_ifs with h
  · refine Real.smoothTransition.zero_of_nonpos ?_
    have h₁ : 1 / 3 ≤ tanSq z := by
      unfold tanSq
      rw [le_div_iff₀ (by linarith [h.1])]
      linarith
    have h₂ : -1 / 21 ≤ tanSq w := by
      unfold tanSq
      rw [le_div_iff₀ (by linarith [h.2])]
      linarith
    nlinarith [sq_nonneg s]
  · rfl

/-- Where one of the two numbers of norm one has a real part which is not positive, the cut-off
function vanishes in a neighbourhood. -/
theorem eventually_pairBump_eq_zero {s : ℝ} {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (h : ¬(0 < z.re ∧ 0 < w.re)) :
    ∀ᶠ p : ℝ × ℂ × ℂ in 𝓝 (s, z, w), pairBump p.1 p.2.1 p.2.2 = 0 := by
  have hz' : z.re < 11 / 10 := (z.re_le_norm.trans hz.le).trans_lt (by norm_num)
  have hw' : w.re < 11 / 10 := (w.re_le_norm.trans hw.le).trans_lt (by norm_num)
  have h₁ : Continuous fun p : ℝ × ℂ × ℂ => p.2.1.re := by fun_prop
  have h₂ : Continuous fun p : ℝ × ℂ × ℂ => p.2.2.re := by fun_prop
  by_cases hz₀ : 0 < z.re
  · have hw₀ : w.re < 1 / 2 := by
      by_contra hcon
      exact h ⟨hz₀, by linarith⟩
    filter_upwards [h₁.continuousAt.eventually_lt_const (u := 11 / 10) hz',
      h₂.continuousAt.eventually_lt_const (u := 1 / 2) hw₀] with p hp hp'
    rw [pairBump_comm]
    exact pairBump_eq_zero hp' hp
  · filter_upwards [h₁.continuousAt.eventually_lt_const (u := 1 / 2) (by simp; linarith),
      h₂.continuousAt.eventually_lt_const (u := 11 / 10) hw'] with p hp hp'
    exact pairBump_eq_zero hp hp'

theorem eventually_pairBump_eq {s : ℝ} {z w : ℂ} (h : 0 < z.re ∧ 0 < w.re) :
    ∀ᶠ p : ℝ × ℂ × ℂ in 𝓝 (s, z, w), pairBump p.1 p.2.1 p.2.2 =
      Real.smoothTransition (2 - 100 * p.1 ^ 2 - 50 * (tanSq p.2.1 + tanSq p.2.2)) := by
  have h₁ : Continuous fun p : ℝ × ℂ × ℂ => p.2.1.re := by fun_prop
  have h₂ : Continuous fun p : ℝ × ℂ × ℂ => p.2.2.re := by fun_prop
  filter_upwards [h₁.continuousAt.eventually_const_lt (u := 0) h.1,
    h₂.continuousAt.eventually_const_lt (u := 0) h.2] with p hp hp'
  exact if_pos ⟨hp, hp'⟩

/-- The cut-off function of two holes is smooth. -/
theorem contDiffAt_pairBump {s : ℝ} {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℂ × ℂ => pairBump p.1 p.2.1 p.2.2) (s, z, w) := by
  by_cases h : 0 < z.re ∧ 0 < w.re
  · refine ContDiffAt.congr_of_eventuallyEq ?_ (eventually_pairBump_eq h)
    have h₁ : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℂ => p.2.1.re := reCLM.contDiff.comp (by fun_prop)
    have h₂ : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℂ => p.2.2.re := reCLM.contDiff.comp (by fun_prop)
    have h₃ : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ × ℂ => tanSq p.2.1) (s, z, w) :=
      (contDiff_const.sub h₁).contDiffAt.div (contDiff_const.add h₁).contDiffAt
        (by simp only; linarith [h.1])
    have h₄ : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ × ℂ => tanSq p.2.2) (s, z, w) :=
      (contDiff_const.sub h₂).contDiffAt.div (contDiff_const.add h₂).contDiffAt
        (by simp only; linarith [h.2])
    exact Real.smoothTransition.contDiffAt.comp _
      ((contDiff_const.sub (contDiff_const.mul (contDiff_fst.pow 2))).contDiffAt.sub
        (contDiffAt_const.mul (h₃.add h₄)))
  · exact contDiffAt_const.congr_of_eventuallyEq (eventually_pairBump_eq_zero hz hw h)

/-- The factor of `joinHole` which tells how much the two holes are joined. -/
private def factor (θ s : ℝ) (z w : ℂ) : ℝ := (1 - θ) * (pairBump s z w / 200) + θ * (1 - s ^ 2)

theorem pairBump_nonneg (s : ℝ) (z w : ℂ) : 0 ≤ pairBump s z w := by
  unfold pairBump
  split_ifs
  exacts [Real.smoothTransition.nonneg _, le_rfl]

private theorem exp_mul_I_eq (α : ℝ) :
    exp (α * I) = ((Real.cos (α / 2) : ℂ) + Real.sin (α / 2) * I) ^ 2 := by
  rw [ofReal_cos, ofReal_sin, ← exp_mul_I, ← exp_nat_mul]
  push_cast
  ring_nf

/-- The function of two joined holes in terms of half the angles. -/
private theorem joinHole_exp (θ s α β : ℝ) : joinHole θ s (exp (α * I)) (exp (β * I)) =
    4 * exp ((α + β) / 2 * I) *
      (((s ^ 2 + factor θ s (exp (α * I)) (exp (β * I))) * (Real.cos (α / 2) * Real.cos (β / 2)) -
        Real.sin (α / 2) * Real.sin (β / 2) : ℝ) + (s * Real.sin ((α + β) / 2) : ℝ) * I) := by
  have h₁ := Real.cos_sq_add_sin_sq (α / 2)
  have h₂ := Real.cos_sq_add_sin_sq (β / 2)
  have h₃ : exp ((α + β) / 2 * I) = ((Real.cos (α / 2) : ℂ) + Real.sin (α / 2) * I) *
      ((Real.cos (β / 2) : ℂ) + Real.sin (β / 2) * I) := by
    rw [ofReal_cos, ofReal_sin, ofReal_cos, ofReal_sin, ← exp_mul_I, ← exp_mul_I, ← exp_add]
    push_cast
    ring_nf
  have h₄ : Real.sin ((α + β) / 2) = Real.sin (α / 2) * Real.cos (β / 2) +
      Real.cos (α / 2) * Real.sin (β / 2) := by rw [add_div, Real.sin_add]
  unfold joinHole fibreHole
  rw [← factor, h₃, h₄]
  generalize factor θ s (exp (α * I)) (exp (β * I)) = c
  rw [exp_mul_I_eq α, exp_mul_I_eq β]
  generalize Real.cos (α / 2) = c₁ at *
  generalize Real.cos (β / 2) = c₂ at *
  generalize Real.sin (α / 2) = s₁ at *
  generalize Real.sin (β / 2) = s₂ at *
  replace h₁ : (c₁ : ℂ) ^ 2 + s₁ ^ 2 = 1 := by exact_mod_cast h₁
  replace h₂ : (c₂ : ℂ) ^ 2 + s₂ ^ 2 = 1 := by exact_mod_cast h₂
  push_cast
  have e₁ (r : ℂ) : 1 - r - (1 + r) * (c₁ + s₁ * I) ^ 2 =
      -2 * (c₁ + s₁ * I) * (r * c₁ + s₁ * I) := by
    linear_combination (1 - r) * (-1) * h₁ + (1 - r) * s₁ ^ 2 * I_sq
  have e₂ (r : ℂ) : 1 - r - (1 + r) * (c₂ + s₂ * I) ^ 2 =
      -2 * (c₂ + s₂ * I) * (r * c₂ + s₂ * I) := by
    linear_combination (1 - r) * (-1) * h₂ + (1 - r) * s₂ ^ 2 * I_sq
  have e₃ : 1 + ((c₁ : ℂ) + s₁ * I) ^ 2 = 2 * c₁ * (c₁ + s₁ * I) := by
    linear_combination -h₁ + s₁ ^ 2 * I_sq
  have e₄ : 1 + ((c₂ : ℂ) + s₂ * I) ^ 2 = 2 * c₂ * (c₂ + s₂ * I) := by
    linear_combination -h₂ + s₂ ^ 2 * I_sq
  rw [e₁, e₂, e₃, e₄]
  linear_combination 4 * (c₁ + s₁ * I) * (c₂ + s₂ * I) * s₁ * s₂ * I_sq

private theorem pairBump_zero_of_sin {α β : ℝ} (hα : Real.sin (α / 2) = 0)
    (hβ : Real.sin (β / 2) = 0) : pairBump 0 (exp (α * I)) (exp (β * I)) = 1 := by
  have h (γ : ℝ) (hγ : Real.sin (γ / 2) = 0) : exp (γ * I) = 1 := by
    rw [exp_mul_I_eq, hγ]
    have := Real.cos_sq_add_sin_sq (γ / 2)
    rw [hγ] at this
    simpa using congrArg ofReal this
  rw [h α hα, h β hβ]
  norm_num [pairBump, tanSq, Real.smoothTransition.one_of_one_le]

/-- Two joined holes vanish only at the time zero. -/
private theorem of_joinHole_eq_zero {θ s α β : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (h : joinHole θ s (exp (α * I)) (exp (β * I)) = 0) :
    s = 0 ∧ Real.sin ((α + β) / 2) ≠ 0 ∧ factor θ 0 (exp (α * I)) (exp (β * I)) *
      (Real.cos (α / 2) * Real.cos (β / 2)) = Real.sin (α / 2) * Real.sin (β / 2) := by
  rw [joinHole_exp, mul_eq_zero, or_iff_right (by simp [exp_ne_zero])] at h
  have h₀ (x y : ℝ) (h : (x : ℂ) + y * I = 0) : x = 0 ∧ y = 0 := by
    simpa [Complex.ext_iff] using h
  obtain ⟨h₁, h₂⟩ := h₀ _ _ h
  have h₃ := Real.cos_sq_add_sin_sq (α / 2)
  have h₄ := Real.cos_sq_add_sin_sq (β / 2)
  have h₅ : Real.sin ((α + β) / 2) ≠ 0 := by
    intro h₅
    rw [add_div, Real.sin_add] at h₅
    have hb := pairBump_nonneg s (exp (α * I)) (exp (β * I))
    have hc : s ^ 2 + factor θ s (exp (α * I)) (exp (β * I)) =
      (1 - θ) * (s ^ 2 + pairBump s (exp (α * I)) (exp (β * I)) / 200) + θ := by
      unfold factor
      ring
    have hk : 0 ≤ s ^ 2 + factor θ s (exp (α * I)) (exp (β * I)) := by
      rw [hc]
      have := sub_nonneg.2 hθ.2
      have := hθ.1
      positivity
    have h₆ : Real.sin (α / 2) * Real.cos (β / 2) = 0 := by
      have : (Real.sin (α / 2) * Real.cos (β / 2)) ^ 2 +
          (s ^ 2 + factor θ s (exp (α * I)) (exp (β * I))) *
            (Real.cos (α / 2) * Real.cos (β / 2)) ^ 2 = 0 := by
        linear_combination Real.cos (α / 2) * Real.cos (β / 2) * h₁ +
          Real.sin (α / 2) * Real.cos (β / 2) * h₅
      have h' := mul_nonneg hk (sq_nonneg (Real.cos (α / 2) * Real.cos (β / 2)))
      exact (pow_eq_zero_iff two_ne_zero).1
        (le_antisymm (by linarith) (sq_nonneg (Real.sin (α / 2) * Real.cos (β / 2))))
    have h₇ : Real.cos (α / 2) * Real.sin (β / 2) = 0 := by linarith
    rcases mul_eq_zero.1 h₆ with h₈ | h₈
    · have h₉ : Real.cos (α / 2) ≠ 0 := fun h => by simp [h, h₈] at h₃
      have h₁₀ := (mul_eq_zero.1 h₇).resolve_left h₉
      have h₁₁ : Real.cos (β / 2) ≠ 0 := fun h => by simp [h, h₁₀] at h₄
      rw [h₈, zero_mul, sub_zero, mul_eq_zero, or_iff_left (mul_ne_zero h₉ h₁₁), hc] at h₁
      have h₁₂ := mul_nonneg (sub_nonneg.2 hθ.2) (add_nonneg (sq_nonneg s)
        (div_nonneg hb (by norm_num : (0 : ℝ) ≤ 200)))
      obtain rfl : θ = 0 := le_antisymm (by linarith) hθ.1
      obtain rfl : s = 0 := pow_eq_zero_iff two_ne_zero |>.1
        (le_antisymm (by linarith) (sq_nonneg s))
      rw [pairBump_zero_of_sin h₈ h₁₀] at h₁
      norm_num at h₁
    · have h₉ : Real.sin (β / 2) ≠ 0 := fun h => by simp [h, h₈] at h₄
      have h₁₀ := (mul_eq_zero.1 h₇).resolve_right h₉
      rw [h₁₀, h₈, mul_zero, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero, or_iff_left h₉] at h₁
      simp [h₁, h₁₀] at h₃
  obtain rfl : s = 0 := (mul_eq_zero.1 h₂).resolve_right h₅
  exact ⟨rfl, h₅, by linarith⟩

/-- The derivative of two joined holes along the time. -/
private theorem hasDerivAt_joinHole_time {θ : ℝ} {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    HasDerivAt (fun u : ℝ => joinHole θ u z w) (2 * (z * w - 1)) 0 := by
  have h₀ : HasDerivAt (fun u : ℝ => pairBump u z w) 0 0 := by
    have h₁ : DifferentiableAt ℝ (fun u : ℝ => pairBump u z w) 0 :=
      ((contDiffAt_pairBump (s := 0) hz hw).differentiableAt (by simp)).comp (0 : ℝ)
        (f := fun u : ℝ => (u, z, w)) (by fun_prop)
    have h₂ : HasDerivAt (fun u : ℝ => pairBump u z w) (-deriv (fun u => pairBump u z w) 0) 0 := by
      have h₃ := (neg_zero (G := ℝ)).symm ▸ h₁.hasDerivAt
      refine ((h₃.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).congr_deriv
        (by simp)).congr_of_eventuallyEq (.of_forall fun u => ?_)
      simp [pairBump]
    have h₃ := h₁.hasDerivAt
    rwa [show deriv (fun u => pairBump u z w) 0 = 0 by linarith [h₃.unique h₂]] at h₃
  have h₁ (z : ℂ) : HasDerivAt (fun u : ℝ => fibreHole u z) (-(1 + z)) 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).ofReal_comp
    refine ((h.const_sub 1).sub ((h.const_add 1).mul_const z)).congr_deriv ?_
    simp
    ring
  have h₂ : HasDerivAt (fun u : ℝ => (1 - θ) * (pairBump u z w / 200) + θ * (1 - u ^ 2)) 0 0 := by
    refine (((h₀.div_const 200).const_mul (1 - θ)).add
      (((hasDerivAt_pow 2 (0 : ℝ)).const_sub 1).const_mul θ)).congr_deriv (by simp)
  refine (((h₁ z).mul (h₁ w)).add (h₂.ofReal_comp.mul_const ((1 + z) * (1 + w)))).congr_deriv ?_
  simp [fibreHole]
  ring

private theorem re_exp_mul_I (α : ℝ) : (exp (α * I)).re = Real.cos α := exp_ofReal_mul_I_re α

/-- The derivative of the cut-off function at the time zero when the angles `α` and `β` are changed:
it falls if the angles go away from zero. -/
private theorem exists_hasDerivAt_pairBump {α β : ℝ → ℝ} {a b : ℝ} (hα : HasDerivAt α a 0)
    (hβ : HasDerivAt β b 0) : ∃ d k l : ℝ, 0 ≤ k ∧ 0 ≤ l ∧
      (pairBump 0 (exp (α 0 * I)) (exp (β 0 * I)) = 0 → l = 0) ∧
      HasDerivAt (fun u => pairBump 0 (exp (α u * I)) (exp (β u * I))) d 0 ∧
      d * (Real.cos (α 0 / 2) * Real.cos (β 0 / 2)) =
        -(k * a * (Real.sin (α 0 / 2) * Real.cos (β 0 / 2)) +
          l * b * (Real.cos (α 0 / 2) * Real.sin (β 0 / 2))) := by
  have hc : ContinuousAt (fun u => ((0 : ℝ), exp (α u * I), exp (β u * I))) 0 := by
    have := hα.continuousAt
    have := hβ.continuousAt
    fun_prop
  by_cases h : 0 < (exp (α 0 * I)).re ∧ 0 < (exp (β 0 * I)).re
  · have h₀ := hc.eventually (eventually_pairBump_eq h)
    rw [re_exp_mul_I, re_exp_mul_I] at h
    have h₁ {γ : ℝ → ℝ} {g : ℝ} (hγ : HasDerivAt γ g 0) (h : 0 < Real.cos (γ 0)) :
        HasDerivAt (fun u => tanSq (exp (γ u * I)))
          (2 * Real.sin (γ 0) / (1 + Real.cos (γ 0)) ^ 2 * g) 0 := by
      simp only [tanSq, re_exp_mul_I]
      refine ((hγ.cos.const_sub 1).div (hγ.cos.const_add 1) (by positivity)).congr_deriv ?_
      ring
    have h₂ := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      |>.differentiableAt.hasDerivAt.comp (0 : ℝ)
        (((h₁ hα h.1).add (h₁ hβ h.2)).const_mul 50 |>.const_sub (2 - 100 * (0 : ℝ) ^ 2))
    set D := deriv Real.smoothTransition _ with hD'
    have hD : 0 ≤ D := Real.smoothTransition.monotone.deriv_nonneg
    have hD₀ (h₃ : pairBump 0 (exp (α 0 * I)) (exp (β 0 * I)) = 0) : D = 0 :=
      hD'.trans <| IsLocalMin.deriv_eq_zero <| .of_forall fun u =>
        (h₀.self_of_nhds.symm.trans h₃).le.trans (Real.smoothTransition.nonneg u)
    refine ⟨_, 200 * D * Real.cos (α 0 / 2) ^ 2 / (1 + Real.cos (α 0)) ^ 2,
      200 * D * Real.cos (β 0 / 2) ^ 2 / (1 + Real.cos (β 0)) ^ 2, by positivity, by positivity,
      fun h => by simp [hD₀ h], h₂.congr_of_eventuallyEq h₀, ?_⟩
    have h₃ (γ : ℝ) : Real.sin γ = 2 * Real.sin (γ / 2) * Real.cos (γ / 2) := by
      rw [← Real.sin_two_mul, mul_div_cancel₀ _ two_ne_zero]
    rw [h₃ (α 0), h₃ (β 0)]
    ring
  · have h₀ := hc.eventually (eventually_pairBump_eq_zero (norm_exp_ofReal_mul_I _)
      (norm_exp_ofReal_mul_I _) h)
    exact ⟨0, 0, 0, le_rfl, le_rfl, fun _ => rfl,
      (hasDerivAt_const _ _).congr_of_eventuallyEq h₀, by simp⟩

/-- **Derivatives of two joined holes** at a zero: along the time and when both angles are changed.
The holes are transversal if a linear expression in the speeds of the angles is not zero. -/
theorem exists_hasDerivAt_joinHole {θ s : ℝ} {α β : ℝ → ℝ} {a b : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (h : joinHole θ s (exp (α 0 * I)) (exp (β 0 * I)) = 0) (hα : HasDerivAt α a 0)
    (hβ : HasDerivAt β b 0) : s = 0 ∧ ∃ c ∈ Icc (0 : ℝ) 1, ∃ k l : ℝ, 0 ≤ k ∧ 0 ≤ l ∧
      (c * Real.cos (β 0 / 2) = 0 → l ≤ 1) ∧
      c * (Real.cos (α 0 / 2) * Real.cos (β 0 / 2)) = Real.sin (α 0 / 2) * Real.sin (β 0 / 2) ∧
      Real.sin (α 0 / 2) * Real.cos (β 0 / 2) + Real.cos (α 0 / 2) * Real.sin (β 0 / 2) ≠ 0 ∧
      (a * (k * (Real.sin (α 0 / 2) * Real.cos (β 0 / 2)) +
          Real.cos (α 0 / 2) * Real.sin (β 0 / 2)) +
        b * (l * (Real.cos (α 0 / 2) * Real.sin (β 0 / 2)) +
          Real.sin (α 0 / 2) * Real.cos (β 0 / 2)) ≠ 0 →
        ∃ w w' : ℂ,
          HasDerivAt (fun u : ℝ => joinHole θ (s + u) (exp (α 0 * I)) (exp (β 0 * I))) w 0 ∧
          HasDerivAt (fun u : ℝ => joinHole θ s (exp (α u * I)) (exp (β u * I))) w' 0 ∧
          (w * conj w').im ≠ 0) := by
  obtain ⟨rfl, h₁, h₂⟩ := of_joinHole_eq_zero hθ h
  obtain ⟨d, k, l, hk, hl, hl₀, hd, h₃⟩ := exists_hasDerivAt_pairBump hα hβ
  have hc : factor θ 0 (exp (α 0 * I)) (exp (β 0 * I)) =
      (1 - θ) * (pairBump 0 (exp (α 0 * I)) (exp (β 0 * I)) / 200) + θ := by simp [factor]
  have hb := pairBump_nonneg 0 (exp (α 0 * I)) (exp (β 0 * I))
  have hb₁ : pairBump 0 (exp (α 0 * I)) (exp (β 0 * I)) ≤ 1 := by
    unfold pairBump
    split_ifs
    exacts [Real.smoothTransition.le_one _, zero_le_one]
  have h₄ := sub_nonneg.2 hθ.2
  have h₅ := hθ.1
  set b₀ := pairBump 0 (exp (α 0 * I)) (exp (β 0 * I))
  have hc₀ : factor θ 0 (exp (α 0 * I)) (exp (β 0 * I)) ∈ Icc (0 : ℝ) 1 := by
    rw [hc]
    exact ⟨by positivity, by nlinarith⟩
  refine ⟨rfl, factor θ 0 (exp (α 0 * I)) (exp (β 0 * I)), hc₀,
    (1 - θ) * (k / 100) + factor θ 0 (exp (α 0 * I)) (exp (β 0 * I)),
    (1 - θ) * (l / 100) + factor θ 0 (exp (α 0 * I)) (exp (β 0 * I)),
    add_nonneg (by positivity) hc₀.1, add_nonneg (by positivity) hc₀.1, ?_, h₂, ?_, ?_⟩
  · intro h₆
    have h₇ : b₀ = 0 := by
      rcases mul_eq_zero.1 h₆ with h₇ | h₇
      · rw [hc] at h₇
        have h₈ := mul_nonneg h₄ (div_nonneg hb (by norm_num : (0 : ℝ) ≤ 200))
        obtain rfl : θ = 0 := le_antisymm (by linarith) h₅
        linarith
      · refine if_neg fun h => ?_
        have h₈ := h.2
        rw [re_exp_mul_I, ← mul_div_cancel₀ (β 0) two_ne_zero, Real.cos_two_mul, h₇] at h₈
        norm_num at h₈
    rw [hl₀ h₇, zero_div, mul_zero, zero_add]
    exact hc₀.2
  · rwa [add_div, Real.sin_add] at h₁
  intro hr
  set r := a * _ + b * _
  have h₆ : HasDerivAt (fun u => factor θ 0 (exp (α u * I)) (exp (β u * I)) *
      (Real.cos (α u / 2) * Real.cos (β u / 2)) - Real.sin (α u / 2) * Real.sin (β u / 2))
      (-r / 2) 0 := by
    refine (((((hd.div_const 200).const_mul (1 - θ)).add_const (θ * (1 - 0 ^ 2))).mul
      ((hα.div_const 2).cos.mul (hβ.div_const 2).cos)).sub
      ((hα.div_const 2).sin.mul (hβ.div_const 2).sin)).congr_deriv ?_
    simp only [r, factor, Pi.mul_apply]
    linear_combination (1 - θ) / 200 * h₃
  have h₇ : HasDerivAt (fun u => 4 * exp ((α u + β u) / 2 * I)) _ 0 :=
    (((hα.ofReal_comp.add hβ.ofReal_comp).div_const 2).mul_const I).cexp.const_mul 4
  have h₈ : HasDerivAt (fun u => joinHole θ 0 (exp (α u * I)) (exp (β u * I)))
      (4 * exp ((α 0 + β 0) / 2 * I) * (-r / 2 : ℝ)) 0 := by
    refine ((h₇.mul h₆.ofReal_comp).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun u => ?_)
    · rw [h₂, sub_self]
      simp
    · have := joinHole_exp θ 0 (α u) (β u)
      simpa using this
  refine ⟨2 * (exp (α 0 * I) * exp (β 0 * I) - 1), _, ?_, h₈, ?_⟩
  · simpa using hasDerivAt_joinHole_time (θ := θ) (norm_exp_ofReal_mul_I (α 0))
      (norm_exp_ofReal_mul_I (β 0))
  · have h₉ : exp ((α 0 + β 0) / 2 * I) = Real.cos ((α 0 + β 0) / 2) +
        Real.sin ((α 0 + β 0) / 2) * I := by
      rw [ofReal_cos, ofReal_sin, ← exp_mul_I]
      push_cast
      rfl
    have h₁₀ : exp (α 0 * I) * exp (β 0 * I) = exp ((α 0 + β 0) / 2 * I) ^ 2 := by
      rw [← exp_add, ← exp_nat_mul]
      ring_nf
    have h₁₁ : (Real.cos ((α 0 + β 0) / 2) : ℂ) ^ 2 + Real.sin ((α 0 + β 0) / 2) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq ((α 0 + β 0) / 2)
    have h₁₂ : 2 * (exp (α 0 * I) * exp (β 0 * I) - 1) *
        conj (4 * exp ((α 0 + β 0) / 2 * I) * (-r / 2 : ℝ)) =
        (-8 * Real.sin ((α 0 + β 0) / 2) * r : ℝ) * I := by
      rw [h₁₀, h₉]
      simp only [map_mul, map_add, conj_ofReal, conj_I, map_ofNat]
      generalize Real.cos ((α 0 + β 0) / 2) = C at h₁₁ ⊢
      generalize Real.sin ((α 0 + β 0) / 2) = S at h₁₁ ⊢
      push_cast
      linear_combination -4 * r * (C + S * I) * h₁₁ + 4 * r * (C + S * I) * S ^ 2 * I_sq
    rw [h₁₂, im_ofReal_mul, I_im, mul_one]
    simp [h₁, hr]

theorem three_lt_deriv_quickAngle : 3 < deriv quickAngle 0 := by
  obtain ⟨c, hc, h⟩ := exists_quickAngle_eq_mul
  have h₁ : quickAngle =ᶠ[𝓝 0] fun t => c * t := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 7 / 10)] with t ht
    exact h t (by simpa using (mem_ball_zero_iff.1 ht).le)
  rw [h₁.deriv_eq, deriv_const_mul_field, deriv_id'', mul_one]
  exact hc.1

theorem sin_quickAngle_ne_zero {t : ℝ} (h : t ≠ 0) : Real.sin (quickAngle t / 2) ≠ 0 := by
  wlog h₁ : 0 < t generalizing t
  · have h₂ := this (neg_ne_zero.2 h) (by linarith [lt_of_le_of_ne (not_lt.1 h₁) h])
    rwa [quickAngle_neg, neg_div, Real.sin_neg, neg_ne_zero] at h₂
  rcases lt_or_ge t 1 with h₂ | h₂
  · have h₃ := lt_quickAngle ⟨h₁, h₂.le⟩
    have h₄ := quickAngle_lt_pi ⟨h₁, h₂⟩
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  · simp [quickAngle_eq_pi h₂]

theorem hasDerivAt_quickAngle_add (t : ℝ) :
    HasDerivAt (fun u => quickAngle (t + u)) (deriv quickAngle t) 0 := by
  have := (contDiff_quickAngle.differentiable (by simp)).differentiableAt (x := t + 0) |>.hasDerivAt
  simpa using this.comp_const_add t 0

/-- **Two joined holes are transversal**: the derivatives along the time and along the collar are
linearly independent. -/
theorem exists_deriv_joinHole {θ s t β : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (h : joinHole θ s (exp (quickAngle t * I)) (exp (β * I)) = 0) :
    s = 0 ∧ ∃ w w' : ℂ, HasDerivAt (fun u : ℝ => joinHole θ (s + u)
        (exp (quickAngle t * I)) (exp (β * I))) w 0 ∧
      HasDerivAt (fun u : ℝ => joinHole θ s (exp (quickAngle (t + u) * I))
        (exp ((β + u : ℝ) * I))) w' 0 ∧ (w * conj w').im ≠ 0 := by
  obtain ⟨hs, c, hc, k, l, hk, hl, -, h₁, h₂, h₃⟩ := exists_hasDerivAt_joinHole hθ
    (by simpa using h) (hasDerivAt_quickAngle_add t) ((hasDerivAt_id (0 : ℝ)).const_add β)
  simp only [add_zero, id_eq] at h₁ h₂ h₃
  refine ⟨hs, h₃ fun h₄ => ?_⟩
  have ha := deriv_quickAngle_nonneg t
  have h₅ : 0 ≤ Real.sin (quickAngle t / 2) * Real.cos (β / 2) *
      (Real.cos (quickAngle t / 2) * Real.sin (β / 2)) := by
    have := mul_nonneg hc.1 (sq_nonneg (Real.cos (quickAngle t / 2) * Real.cos (β / 2)))
    linear_combination this + Real.cos (quickAngle t / 2) * Real.cos (β / 2) * h₁
  have h₆ : Real.sin (quickAngle t / 2) * Real.cos (β / 2) = 0 ∧
      deriv quickAngle t * (Real.cos (quickAngle t / 2) * Real.sin (β / 2)) ^ 2 = 0 := by
    set A := Real.sin (quickAngle t / 2) * Real.cos (β / 2)
    set B := Real.cos (quickAngle t / 2) * Real.sin (β / 2)
    have h₆ : A ^ 2 + deriv quickAngle t * B ^ 2 + (l * B ^ 2 + (l + 1) * (A * B) +
        deriv quickAngle t * (k * A ^ 2 + (k + 1) * (A * B))) = 0 := by
      linear_combination (A + B) * h₄
    have h₇ : 0 ≤ l * B ^ 2 + (l + 1) * (A * B) +
        deriv quickAngle t * (k * A ^ 2 + (k + 1) * (A * B)) := by positivity
    have h₈ : 0 ≤ deriv quickAngle t * B ^ 2 := by positivity
    exact ⟨(pow_eq_zero_iff two_ne_zero).1 (le_antisymm (by linarith) (sq_nonneg A)),
      le_antisymm (by linarith [sq_nonneg A]) h₈⟩
  rw [h₆.1, zero_add] at h₂
  have h₇ : t = 0 := by
    by_contra ht
    have h₇ := (mul_eq_zero.1 h₆.1).resolve_left (sin_quickAngle_ne_zero ht)
    rw [h₇, mul_zero, mul_zero, eq_comm, mul_eq_zero] at h₁
    exact h₁.elim (sin_quickAngle_ne_zero ht) (right_ne_zero_of_mul h₂)
  subst h₇
  exact (mul_ne_zero (by linarith [three_lt_deriv_quickAngle]) (pow_ne_zero 2 h₂)) h₆.2

end FurtherProofs.PropertyP
