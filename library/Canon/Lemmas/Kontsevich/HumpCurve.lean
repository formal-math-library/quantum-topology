/-
The hump: an explicit closed plane curve with two maxima and two minima of the height.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Data.Set.Card
import Canon.Lemmas.Knot.StandardCurves

/-!
# The hump curve

The hump is the closed curve `s ↦ (cos s, 0, sin s + cos² s - 1/2)` of `ℝ³`: the round circle
of the vertical plane `y = 0`, sheared upwards by `x² - 1/2`.  Its height (third coordinate) has
exactly four critical points in a period: two maxima of height `3/4` at `s = π/6` and `s = 5π/6`,
a local minimum of height `1/2` at `s = π/2` between them, and the minimum `-3/2` at `s = 3π/2`.

This file proves the raw facts about this curve, over Mathlib alone:

* `Kontsevich.humpCurve`, with smoothness, periodicity, nowhere vanishing velocity and injectivity
  modulo the period;
* `Kontsevich.humpHeight`, its first two derivatives, its critical parameters
  (`critical_humpHeight_Ico`, `ncard_critical_humpHeight_Ico`), non-degeneracy
  (`deriv_deriv_humpHeight_ne_zero`) and the nature of each critical point;
* `Kontsevich.humpFamily`: a smooth family of closed curves, each regular and injective modulo
  the period, which is the plane circle `Knot.unknotCurve` at `u = 0` and the hump at `u = 1`.
-/

open scoped ContDiff

noncomputable section

namespace Kontsevich

/-! ### The height -/

/-- The height along the hump: `s ↦ sin s + cos² s - 1/2`. -/
def humpHeight (s : ℝ) : ℝ := Real.sin s + Real.cos s ^ 2 - 1 / 2

/-- The height along the hump is the polynomial `y + 1/2 - y²` in `y = sin s`. -/
theorem humpHeight_eq_sin (s : ℝ) : humpHeight s = Real.sin s + 1 / 2 - Real.sin s ^ 2 := by
  unfold humpHeight
  rw [Real.cos_sq']
  ring

/-- The height along the hump is smooth. -/
theorem contDiff_humpHeight : ContDiff ℝ ∞ humpHeight := by
  unfold humpHeight
  exact (Real.contDiff_sin.add (Real.contDiff_cos.pow 2)).sub contDiff_const

/-- The height along the hump has period `2π`. -/
theorem periodic_humpHeight : Function.Periodic humpHeight (2 * Real.pi) := by
  intro s
  unfold humpHeight
  rw [Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- The derivative of the height along the hump is `cos s (1 - 2 sin s)`. -/
theorem hasDerivAt_humpHeight (s : ℝ) :
    HasDerivAt humpHeight (Real.cos s * (1 - 2 * Real.sin s)) s := by
  have h1 := Real.hasDerivAt_sin s
  have h2 := (Real.hasDerivAt_cos s).pow 2
  have h := (h1.add h2).sub_const (1 / 2)
  have e : Real.cos s + (2 : ℕ) * Real.cos s ^ (2 - 1) * -Real.sin s =
      Real.cos s * (1 - 2 * Real.sin s) := by
    norm_num
    ring
  rw [e] at h
  exact h

theorem deriv_humpHeight : deriv humpHeight = fun s => Real.cos s * (1 - 2 * Real.sin s) :=
  funext fun s => (hasDerivAt_humpHeight s).deriv

/-- The second derivative of the height along the hump. -/
theorem hasDerivAt_deriv_humpHeight (s : ℝ) :
    HasDerivAt (deriv humpHeight) (-Real.sin s * (1 - 2 * Real.sin s) - 2 * Real.cos s ^ 2) s := by
  rw [deriv_humpHeight]
  have h1 := Real.hasDerivAt_cos s
  have h2 : HasDerivAt (fun s => 1 - 2 * Real.sin s) (-(2 * Real.cos s)) s :=
    ((Real.hasDerivAt_sin s).const_mul 2).const_sub 1
  have h := h1.mul h2
  have e : -Real.sin s * (1 - 2 * Real.sin s) + Real.cos s * -(2 * Real.cos s) =
      -Real.sin s * (1 - 2 * Real.sin s) - 2 * Real.cos s ^ 2 := by ring
  rw [e] at h
  exact h

theorem deriv_deriv_humpHeight (s : ℝ) :
    deriv (deriv humpHeight) s = -Real.sin s * (1 - 2 * Real.sin s) - 2 * Real.cos s ^ 2 :=
  (hasDerivAt_deriv_humpHeight s).deriv

/-- The critical parameters of the height along the hump are those with `cos s = 0` or
`sin s = 1/2`. -/
theorem deriv_humpHeight_eq_zero_iff (s : ℝ) :
    deriv humpHeight s = 0 ↔ Real.cos s = 0 ∨ Real.sin s = 1 / 2 := by
  rw [deriv_humpHeight]
  simp only [mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by linarith)

/-- The height along the hump is a Morse function: its second derivative does not vanish at a
critical parameter. -/
theorem deriv_deriv_humpHeight_ne_zero {s : ℝ} (h : deriv humpHeight s = 0) :
    deriv (deriv humpHeight) s ≠ 0 := by
  rw [deriv_deriv_humpHeight]
  rw [deriv_humpHeight_eq_zero_iff] at h
  have hsc := Real.sin_sq_add_cos_sq s
  rcases h with h | h
  · rw [h] at hsc ⊢
    have h1 : Real.sin s = 1 ∨ Real.sin s = -1 := by
      have : (Real.sin s - 1) * (Real.sin s + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h' | h'
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases h1 with h1 | h1 <;> rw [h1] <;> norm_num
  · have hc : Real.cos s ^ 2 = 3 / 4 := by rw [h] at hsc; linarith
    rw [h, hc]
    norm_num

/-- The critical parameters of the height along the hump in the period `[0, 2π)` are `π/6`,
`π/2`, `5π/6` and `3π/2`. -/
theorem critical_humpHeight_Ico :
    {s | s ∈ Set.Ico 0 (2 * Real.pi) ∧ deriv humpHeight s = 0} =
      {Real.pi / 6, Real.pi / 2, 5 * Real.pi / 6, 3 * Real.pi / 2} := by
  have hpi := Real.pi_pos
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_insert_iff, Set.mem_singleton_iff,
    deriv_humpHeight_eq_zero_iff]
  constructor
  · rintro ⟨⟨h0, h1⟩, h | h⟩
    · obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 h
      have hk0 : (0 : ℝ) ≤ (2 * k + 1) * Real.pi / 2 := hk ▸ h0
      have hk1 : (2 * k + 1) * Real.pi / 2 < 2 * Real.pi := hk ▸ h1
      have hk0' : (-1 : ℝ) < k := by
        by_contra hcon
        rw [not_lt] at hcon
        nlinarith
      have hk1' : (k : ℝ) < 2 := by
        by_contra hcon
        rw [not_lt] at hcon
        nlinarith
      have hk0'' : (-1 : ℤ) < k := by exact_mod_cast hk0'
      have hk1'' : k < 2 := by exact_mod_cast hk1'
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl
      · right; left; rw [hk]; push_cast; ring
      · right; right; right; rw [hk]; push_cast; ring
    · rw [← Real.sin_pi_div_six] at h
      obtain ⟨k, hk⟩ := Real.sin_eq_sin_iff.1 h.symm
      rcases hk with hk | hk
      · have hk0 : (0 : ℝ) ≤ 2 * k * Real.pi + Real.pi / 6 := hk ▸ h0
        have hk1 : 2 * k * Real.pi + Real.pi / 6 < 2 * Real.pi := hk ▸ h1
        have hk0' : (-1 : ℝ) < k := by
          by_contra hcon
          rw [not_lt] at hcon
          nlinarith
        have hk1' : (k : ℝ) < 1 := by
          by_contra hcon
          rw [not_lt] at hcon
          nlinarith
        have hk0'' : (-1 : ℤ) < k := by exact_mod_cast hk0'
        have hk1'' : k < 1 := by exact_mod_cast hk1'
        have : k = 0 := by omega
        subst this
        left; rw [hk]; push_cast; ring
      · have hk0 : (0 : ℝ) ≤ (2 * k + 1) * Real.pi - Real.pi / 6 := hk ▸ h0
        have hk1 : (2 * k + 1) * Real.pi - Real.pi / 6 < 2 * Real.pi := hk ▸ h1
        have hk0' : (-1 : ℝ) < k := by
          by_contra hcon
          rw [not_lt] at hcon
          nlinarith
        have hk1' : (k : ℝ) < 1 := by
          by_contra hcon
          rw [not_lt] at hcon
          nlinarith
        have hk0'' : (-1 : ℤ) < k := by exact_mod_cast hk0'
        have hk1'' : k < 1 := by exact_mod_cast hk1'
        have : k = 0 := by omega
        subst this
        right; right; left; rw [hk]; push_cast; ring
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨⟨by positivity, by linarith⟩, Or.inr Real.sin_pi_div_six⟩
    · exact ⟨⟨by positivity, by linarith⟩, Or.inl Real.cos_pi_div_two⟩
    · refine ⟨⟨by positivity, by linarith⟩, Or.inr ?_⟩
      rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_six]
    · refine ⟨⟨by positivity, by linarith⟩, Or.inl ?_⟩
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_two, neg_zero]

/-- The height along the hump has exactly four critical parameters in a period. -/
theorem ncard_critical_humpHeight_Ico :
    {s | s ∈ Set.Ico 0 (2 * Real.pi) ∧ deriv humpHeight s = 0}.ncard = 4 := by
  rw [critical_humpHeight_Ico]
  have hpi := Real.pi_pos
  have h1 : Real.pi / 6 ≠ Real.pi / 2 := by intro h; linarith
  have h2 : Real.pi / 6 ≠ 5 * Real.pi / 6 := by intro h; linarith
  have h3 : Real.pi / 6 ≠ 3 * Real.pi / 2 := by intro h; linarith
  have h4 : Real.pi / 2 ≠ 5 * Real.pi / 6 := by intro h; linarith
  have h5 : Real.pi / 2 ≠ 3 * Real.pi / 2 := by intro h; linarith
  have h6 : 5 * Real.pi / 6 ≠ 3 * Real.pi / 2 := by intro h; linarith
  rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair h6]
  · simp [h4, h5]
  · simp [h1, h2, h3]

/-! ### Values and extrema of the height -/

theorem sin_five_pi_div_six : Real.sin (5 * Real.pi / 6) = 1 / 2 := by
  rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub, Real.sin_pi_div_six]

theorem sin_three_pi_div_two : Real.sin (3 * Real.pi / 2) = -1 := by
  rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]

theorem humpHeight_pi_div_six : humpHeight (Real.pi / 6) = 3 / 4 := by
  rw [humpHeight_eq_sin, Real.sin_pi_div_six]; norm_num

theorem humpHeight_five_pi_div_six : humpHeight (5 * Real.pi / 6) = 3 / 4 := by
  rw [humpHeight_eq_sin, sin_five_pi_div_six]; norm_num

theorem humpHeight_pi_div_two : humpHeight (Real.pi / 2) = 1 / 2 := by
  rw [humpHeight_eq_sin, Real.sin_pi_div_two]; norm_num

theorem humpHeight_three_pi_div_two : humpHeight (3 * Real.pi / 2) = -3 / 2 := by
  rw [humpHeight_eq_sin, sin_three_pi_div_two]; norm_num

/-- The height along the hump is at most `3/4`. -/
theorem humpHeight_le (s : ℝ) : humpHeight s ≤ 3 / 4 := by
  rw [humpHeight_eq_sin]
  nlinarith [sq_nonneg (Real.sin s - 1 / 2)]

/-- The height along the hump is at least `-3/2`. -/
theorem le_humpHeight (s : ℝ) : -3 / 2 ≤ humpHeight s := by
  rw [humpHeight_eq_sin]
  nlinarith [Real.neg_one_le_sin s, Real.sin_le_one s]

/-- The height `3/4` is reached exactly where `sin s = 1/2`. -/
theorem humpHeight_eq_three_quarters_iff (s : ℝ) :
    humpHeight s = 3 / 4 ↔ Real.sin s = 1 / 2 := by
  rw [humpHeight_eq_sin]
  constructor
  · intro h
    have : (Real.sin s - 1 / 2) ^ 2 = 0 := by nlinarith
    have := pow_eq_zero_iff (two_ne_zero) |>.1 this
    linarith
  · intro h
    rw [h]; norm_num

/-- On the upper half of the parameter circle (where `sin s ≥ 0`) the height along the hump is at
least `1/2`. -/
theorem half_le_humpHeight {s : ℝ} (h : 0 ≤ Real.sin s) : 1 / 2 ≤ humpHeight s := by
  rw [humpHeight_eq_sin]
  nlinarith [Real.sin_le_one s]

/-- The parameter `π/6` is a maximum of the height along the hump. -/
theorem isLocalMax_humpHeight_pi_div_six : IsLocalMax humpHeight (Real.pi / 6) :=
  Filter.Eventually.of_forall fun s => by rw [humpHeight_pi_div_six]; exact humpHeight_le s

/-- The parameter `5π/6` is a maximum of the height along the hump. -/
theorem isLocalMax_humpHeight_five_pi_div_six : IsLocalMax humpHeight (5 * Real.pi / 6) :=
  Filter.Eventually.of_forall fun s => by rw [humpHeight_five_pi_div_six]; exact humpHeight_le s

/-- The parameter `3π/2` is a minimum of the height along the hump. -/
theorem isLocalMin_humpHeight_three_pi_div_two : IsLocalMin humpHeight (3 * Real.pi / 2) :=
  Filter.Eventually.of_forall fun s => by
    rw [humpHeight_three_pi_div_two]; exact le_humpHeight s

/-- The parameter `π/2` is a local minimum of the height along the hump. -/
theorem isLocalMin_humpHeight_pi_div_two : IsLocalMin humpHeight (Real.pi / 2) := by
  have hpos : ∀ᶠ s in nhds (Real.pi / 2), 0 < Real.sin s :=
    (Real.continuous_sin.tendsto (Real.pi / 2)).eventually_const_lt
      (by rw [Real.sin_pi_div_two]; norm_num)
  filter_upwards [hpos] with s hs
  rw [humpHeight_pi_div_two]
  exact half_le_humpHeight hs.le

/-- The second derivative of the height along the hump is positive at `π/2`, so that `π/2` is not
a local maximum. -/
theorem not_isLocalMax_humpHeight_pi_div_two : ¬ IsLocalMax humpHeight (Real.pi / 2) := by
  intro hmax
  have hconst : ∀ᶠ s in nhds (Real.pi / 2), humpHeight s = 1 / 2 := by
    filter_upwards [hmax, isLocalMin_humpHeight_pi_div_two] with s h1 h2
    rw [humpHeight_pi_div_two] at h1 h2
    exact le_antisymm h1 h2
  have hd : deriv (deriv humpHeight) (Real.pi / 2) = 0 := by
    have h1 : deriv humpHeight =ᶠ[nhds (Real.pi / 2)] fun _ => 0 := by
      have : humpHeight =ᶠ[nhds (Real.pi / 2)] fun _ => 1 / 2 := hconst
      have h2 := this.deriv
      filter_upwards [h2] with s hs
      rw [hs]
      simp
    rw [h1.deriv_eq]
    simp
  rw [deriv_deriv_humpHeight, Real.sin_pi_div_two, Real.cos_pi_div_two] at hd
  norm_num at hd

/-- The parameter `3π/2` is not a local maximum of the height along the hump. -/
theorem not_isLocalMax_humpHeight_three_pi_div_two :
    ¬ IsLocalMax humpHeight (3 * Real.pi / 2) := by
  intro hmax
  have hconst : ∀ᶠ s in nhds (3 * Real.pi / 2), humpHeight s = -3 / 2 := by
    filter_upwards [hmax, isLocalMin_humpHeight_three_pi_div_two] with s h1 h2
    rw [humpHeight_three_pi_div_two] at h1 h2
    exact le_antisymm h1 h2
  have hd : deriv (deriv humpHeight) (3 * Real.pi / 2) = 0 := by
    have h1 : deriv humpHeight =ᶠ[nhds (3 * Real.pi / 2)] fun _ => 0 := by
      have : humpHeight =ᶠ[nhds (3 * Real.pi / 2)] fun _ => -3 / 2 := hconst
      have h2 := this.deriv
      filter_upwards [h2] with s hs
      rw [hs]
      simp
    rw [h1.deriv_eq]
    simp
  have hc : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  rw [deriv_deriv_humpHeight, sin_three_pi_div_two, hc] at hd
  norm_num at hd

/-! ### The curve -/

/-- The hump curve `s ↦ (cos s, 0, sin s + cos² s - 1/2)` of `ℝ³`. -/
def humpCurve (s : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[Real.cos s, 0, humpHeight s]

/-- The hump is a smooth curve. -/
theorem contDiff_humpCurve : ContDiff ℝ ∞ humpCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_cos
  · exact contDiff_const
  · exact contDiff_humpHeight

/-- The hump has period `2π`. -/
theorem periodic_humpCurve : Function.Periodic humpCurve (2 * Real.pi) := by
  intro s
  simp only [humpCurve, Real.cos_add_two_pi, periodic_humpHeight s]

/-- The velocity of the hump. -/
theorem hasDerivAt_humpCurve (s : ℝ) :
    HasDerivAt humpCurve
      (!₂[-Real.sin s, 0, Real.cos s * (1 - 2 * Real.sin s)] : EuclideanSpace ℝ (Fin 3)) s := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact Real.hasDerivAt_cos s
  · exact hasDerivAt_const s (0 : ℝ)
  · exact hasDerivAt_humpHeight s

/-- The velocity of the hump vanishes nowhere. -/
theorem deriv_humpCurve_ne_zero (s : ℝ) : deriv humpCurve s ≠ 0 := by
  rw [(hasDerivAt_humpCurve s).deriv]
  intro h
  have h0 : -Real.sin s = 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h2 : Real.cos s * (1 - 2 * Real.sin s) = 0 := congrFun (congrArg WithLp.ofLp h) 2
  have hs : Real.sin s = 0 := by linarith
  rw [hs] at h2
  have := Real.sin_sq_add_cos_sq s
  rw [hs] at this
  nlinarith

/-- The hump is injective modulo its period. -/
theorem humpCurve_injective {s t : ℝ} (h : humpCurve s = humpCurve t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : Real.cos s = Real.cos t := congrFun (congrArg WithLp.ofLp h) 0
  have h2 : humpHeight s = humpHeight t := congrFun (congrArg WithLp.ofLp h) 2
  unfold humpHeight at h2
  rw [h0] at h2
  exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq h0 (by linarith)

/-! ### From the plane circle to the hump -/

/-- A family of closed curves from the plane circle (`u = 0`) to the hump (`u = 1`): the circle
`(cos s, sin s, 0)` is turned about the first axis by the angle `u π / 2` while the shear of the
hump is switched on. -/
def humpFamily (u s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos s, Real.cos (u * (Real.pi / 2)) * Real.sin s,
    Real.sin (u * (Real.pi / 2)) * humpHeight s]

/-- At `u = 0` the family is the plane circle. -/
theorem humpFamily_zero : humpFamily 0 = Knot.unknotCurve := by
  funext s
  simp [humpFamily, Knot.unknotCurve]

/-- At `u = 1` the family is the hump. -/
theorem humpFamily_one : humpFamily 1 = humpCurve := by
  funext s
  simp [humpFamily, humpCurve]

/-- The family is smooth in both variables together. -/
theorem contDiff_humpFamily : ContDiff ℝ ∞ fun p : ℝ × ℝ => humpFamily p.1 p.2 := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_cos.comp contDiff_snd
  · exact (Real.contDiff_cos.comp (contDiff_fst.mul contDiff_const)).mul
      (Real.contDiff_sin.comp contDiff_snd)
  · exact (Real.contDiff_sin.comp (contDiff_fst.mul contDiff_const)).mul
      (contDiff_humpHeight.comp contDiff_snd)

/-- Each curve of the family is smooth. -/
theorem contDiff_humpFamily_right (u : ℝ) : ContDiff ℝ ∞ (humpFamily u) :=
  contDiff_humpFamily.comp (contDiff_const.prodMk contDiff_id)

/-- Each curve of the family has period `2π`. -/
theorem periodic_humpFamily (u : ℝ) : Function.Periodic (humpFamily u) (2 * Real.pi) := by
  intro s
  simp only [humpFamily, Real.cos_add_two_pi, Real.sin_add_two_pi, periodic_humpHeight s]

/-- The velocity of a curve of the family. -/
theorem hasDerivAt_humpFamily (u s : ℝ) :
    HasDerivAt (humpFamily u)
      (!₂[-Real.sin s, Real.cos (u * (Real.pi / 2)) * Real.cos s,
        Real.sin (u * (Real.pi / 2)) * (Real.cos s * (1 - 2 * Real.sin s))] :
        EuclideanSpace ℝ (Fin 3)) s := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact Real.hasDerivAt_cos s
  · exact (Real.hasDerivAt_sin s).const_mul _
  · exact (hasDerivAt_humpHeight s).const_mul _

/-- The velocity of a curve of the family vanishes nowhere. -/
theorem deriv_humpFamily_ne_zero (u s : ℝ) : deriv (humpFamily u) s ≠ 0 := by
  rw [(hasDerivAt_humpFamily u s).deriv]
  intro h
  have h0 : -Real.sin s = 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : Real.cos (u * (Real.pi / 2)) * Real.cos s = 0 := congrFun (congrArg WithLp.ofLp h) 1
  have h2 : Real.sin (u * (Real.pi / 2)) * (Real.cos s * (1 - 2 * Real.sin s)) = 0 :=
    congrFun (congrArg WithLp.ofLp h) 2
  have hs : Real.sin s = 0 := by linarith
  rw [hs] at h2
  have hc := Real.sin_sq_add_cos_sq s
  rw [hs] at hc
  have hθ := Real.sin_sq_add_cos_sq (u * (Real.pi / 2))
  have hc' : Real.cos s ^ 2 = 1 := by linarith
  have e1 : Real.cos (u * (Real.pi / 2)) ^ 2 = 0 := by
    have : (Real.cos (u * (Real.pi / 2)) * Real.cos s) ^ 2 = 0 := by rw [h1]; ring
    rw [mul_pow, hc', mul_one] at this
    exact this
  have e2 : Real.sin (u * (Real.pi / 2)) ^ 2 = 0 := by
    have : (Real.sin (u * (Real.pi / 2)) * (Real.cos s * (1 - 2 * 0))) ^ 2 = 0 := by rw [h2]; ring
    rw [mul_pow] at this
    have e : (Real.cos s * (1 - 2 * 0)) ^ 2 = Real.cos s ^ 2 := by ring
    rw [e, hc', mul_one] at this
    exact this
  rw [e1, e2] at hθ
  norm_num at hθ

/-- Each curve of the family is injective modulo its period. -/
theorem humpFamily_injective {u s t : ℝ} (h : humpFamily u s = humpFamily u t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : Real.cos s = Real.cos t := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : Real.cos (u * (Real.pi / 2)) * Real.sin s = Real.cos (u * (Real.pi / 2)) * Real.sin t :=
    congrFun (congrArg WithLp.ofLp h) 1
  have h2 : Real.sin (u * (Real.pi / 2)) * humpHeight s =
      Real.sin (u * (Real.pi / 2)) * humpHeight t := congrFun (congrArg WithLp.ofLp h) 2
  unfold humpHeight at h2
  rw [h0] at h2
  have hθ := Real.sin_sq_add_cos_sq (u * (Real.pi / 2))
  have e1 : Real.cos (u * (Real.pi / 2)) * (Real.sin s - Real.sin t) = 0 := by linarith
  have e2 : Real.sin (u * (Real.pi / 2)) * (Real.sin s - Real.sin t) = 0 := by linarith
  have e : Real.sin s - Real.sin t = 0 := by
    have : (Real.sin (u * (Real.pi / 2)) ^ 2 + Real.cos (u * (Real.pi / 2)) ^ 2) *
        (Real.sin s - Real.sin t) = 0 := by
      have a : Real.sin (u * (Real.pi / 2)) ^ 2 * (Real.sin s - Real.sin t) =
          Real.sin (u * (Real.pi / 2)) *
            (Real.sin (u * (Real.pi / 2)) * (Real.sin s - Real.sin t)) := by
        ring
      have b : Real.cos (u * (Real.pi / 2)) ^ 2 * (Real.sin s - Real.sin t) =
          Real.cos (u * (Real.pi / 2)) *
            (Real.cos (u * (Real.pi / 2)) * (Real.sin s - Real.sin t)) := by
        ring
      rw [add_mul, a, b, e1, e2]
      ring
    rw [hθ, one_mul] at this
    exact this
  exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq h0 (by linarith)

end Kontsevich
