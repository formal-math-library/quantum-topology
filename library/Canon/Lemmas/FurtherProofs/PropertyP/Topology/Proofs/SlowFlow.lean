/-
A flow that turns a map to the circle and stops at a side.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Closing.Convergence
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Exchange
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.TurnRate
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Flows that stop at a side

A map `E` that turns outside a side turns along a flow that stops next to the side.  Where `Im E` is
positive the flow approaches the side, and where it is negative it leaves it.  So a point with the
angle `θ` in `[0, π]` reaches in the time `π - θ` the level `E = -1` or a neighbourhood of the side;
and from the level `E = -1` away from the side it takes the time `π` to the fibre over `1`.

## Main definitions

* `FurtherProofs.PropertyP.IsSlowFlow`

## Main results

* `FurtherProofs.PropertyP.TurnsOutside.exists_slowFlow`
* `FurtherProofs.PropertyP.IsSlowFlow.reverse`
* `FurtherProofs.PropertyP.IsSlowFlow.arrive`, `FurtherProofs.PropertyP.IsSlowFlow.leave`
-/

noncomputable section

open Set Filter Function Topology Complex Canon Canon.Sutured
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {H h : N → ℝ} {E : N → ℂ} {φ : ℝ → N → N} {x : N} {θ T δ : ℝ}

/-- A flow that turns the map `E` at the speed `1 - H`, where the function `H`, with values between
`0` and `1`, moves with the sign of `Im E`. -/
structure IsSlowFlow (H : N → ℝ) (E : N → ℂ) (φ : ℝ → N → N) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × N => φ p.1 p.2
  zero : ∀ x, φ 0 x = x
  add : ∀ s t x, φ (s + t) x = φ s (φ t x)
  mem_Icc : ∀ x, H x ∈ Icc (0 : ℝ) 1
  fixed : ∀ x, H x = 1 → ∀ t, φ t x = x
  exists_angle : ∀ x, ∃ α : ℝ → ℝ, α 0 = 0 ∧ ∀ t, E (φ t x) = exp (α t * I) * E x ∧
    HasDerivAt α (1 - H (φ t x)) t
  exists_rate : ∀ x t, ∃ w ≥ 0, HasDerivAt (fun t => H (φ t x)) (w * (E (φ t x)).im) t

namespace IsSlowFlow

/-- The reversed flow turns the conjugate map. -/
theorem reverse (hφ : IsSlowFlow H E φ) :
    IsSlowFlow H (fun x => conj (E x)) fun t => φ (-t) where
  contMDiff := hφ.contMDiff.comp ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  zero x := by rw [neg_zero, hφ.zero]
  add s t x := by rw [neg_add, hφ.add]
  mem_Icc := hφ.mem_Icc
  fixed x hx t := hφ.fixed x hx _
  exists_angle x := by
    obtain ⟨α, h0, h1⟩ := hφ.exists_angle x
    refine ⟨fun t => -α (-t), by simp [h0], fun t => ⟨?_, ?_⟩⟩
    · rw [(h1 (-t)).1, map_mul, ← exp_conj]
      simp
    · exact ((h1 (-t)).2.scomp t (hasDerivAt_neg t)).fun_neg.congr_deriv (by simp)
  exists_rate x t := by
    obtain ⟨w, hw, h1⟩ := hφ.exists_rate x (-t)
    refine ⟨w, hw, (h1.scomp t (hasDerivAt_neg t)).congr_deriv ?_⟩
    simp

/-- The angle grows at most at unit speed. -/
theorem exists_mem_Icc (hφ : IsSlowFlow H E φ) (x : N) :
    ∃ α : ℝ → ℝ, (∀ t, E (φ t x) = exp (α t * I) * E x) ∧ (∀ t ≥ 0, α t ∈ Icc 0 t) ∧
      ∀ T, (∀ t ∈ Icc 0 T, H (φ t x) = 0) → ∀ t ∈ Icc 0 T, α t = t := by
  obtain ⟨α, h0, h1⟩ := hφ.exists_angle x
  have hd : Differentiable ℝ α := fun t => (h1 t).2.differentiableAt
  refine ⟨α, fun t => (h1 t).1, fun t ht => ⟨?_, ?_⟩, fun T hz t ht => ?_⟩
  · rw [← h0]
    exact monotone_of_deriv_nonneg hd (fun s => by
      rw [(h1 s).2.deriv]; linarith [(hφ.mem_Icc (φ s x)).2]) ht
  · have h2 := monotone_of_deriv_nonneg (f := fun t => t - α t) (differentiable_id.sub hd)
      (fun s => by
        rw [((hasDerivAt_id' s).fun_sub (h1 s).2).deriv]
        linarith [(hφ.mem_Icc (φ s x)).1]) ht
    simp only [h0, sub_zero] at h2
    linarith
  · have h2 := constant_of_has_deriv_right_zero (f := fun t => α t - t) (a := 0) (b := T)
      (hd.sub differentiable_id).continuous.continuousOn (fun s hs => by
        have := ((h1 s).2.sub (hasDerivAt_id' s)).hasDerivWithinAt (s := Ici s)
        rwa [hz s (Ico_subset_Icc_self hs), sub_zero, sub_self] at this) t ht
    simp only [h0, sub_zero] at h2
    linarith

/-- Where `Im E` is not negative the function does not decrease. -/
theorem monotoneOn (hφ : IsSlowFlow H E φ) (h : ∀ t ∈ Icc 0 T, 0 ≤ (E (φ t x)).im) :
    MonotoneOn (fun t => H (φ t x)) (Icc 0 T) := by
  have hd : ∀ t, DifferentiableAt ℝ (fun t => H (φ t x)) t := fun t => by
    obtain ⟨w, -, h1⟩ := hφ.exists_rate x t
    exact h1.differentiableAt
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableWithinAt) fun t ht => ?_
  obtain ⟨w, hw, h1⟩ := hφ.exists_rate x t
  rw [h1.deriv]
  exact mul_nonneg hw (h t (interior_subset ht))

/-- **Arrival.**  A point with an angle `θ` in `[0, π]` does not pass the angle `π` in the time
`π - θ`, and if the function vanishes where it is then, it has turned at unit speed. -/
theorem arrive (hφ : IsSlowFlow H E φ) (hθ : 0 ≤ θ) (hT : 0 ≤ T) (hθT : θ + T ≤ Real.pi)
    (hx : E x = exp (θ * I)) (h0 : H (φ T x) = 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    H (φ t x) = 0 ∧ E (φ t x) = exp ((θ + t : ℝ) * I) := by
  obtain ⟨α, h1, h2, h3⟩ := hφ.exists_mem_Icc x
  have hE : ∀ t, E (φ t x) = exp ((θ + α t : ℝ) * I) := fun t => by
    rw [h1, hx, ← exp_add]
    congr 1
    push_cast
    ring
  have hm := hφ.monotoneOn (T := T) (x := x) fun t ht => by
    rw [hE, exp_ofReal_mul_I_im]
    have := h2 t ht.1
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [this.1]) (by linarith [this.2, ht.2])
  have hz : ∀ t ∈ Icc 0 T, H (φ t x) = 0 := fun t ht =>
    le_antisymm ((hm ht (right_mem_Icc.2 hT) ht.2).trans h0.le) (hφ.mem_Icc _).1
  exact ⟨hz t ht, by rw [hE, h3 T hz t ht]⟩

/-- **Departure.**  From the level `-1`, where the function vanishes, the map turns at unit speed
until it is `1`. -/
theorem leave (hφ : IsSlowFlow H E φ) (hx : E x = -1) (h0 : H x = 0) {t : ℝ}
    (ht : t ∈ Icc 0 Real.pi) : H (φ t x) = 0 ∧ E (φ t x) = -exp (t * I) := by
  obtain ⟨α, h1, h2, h3⟩ := hφ.exists_mem_Icc x
  have hE : ∀ t, E (φ t x) = -exp (α t * I) := fun t => by rw [h1, hx, mul_neg_one]
  have hz : ∀ t ∈ Icc 0 Real.pi, H (φ t x) = 0 := fun t ht => by
    have hd : ∀ t, DifferentiableAt ℝ (fun t => H (φ t x)) t := fun t => by
      obtain ⟨w, -, h1⟩ := hφ.exists_rate x t
      exact h1.differentiableAt
    have hm := antitoneOn_of_deriv_nonpos (convex_Icc 0 Real.pi)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableWithinAt) fun s hs => by
        obtain ⟨w, hw, h4⟩ := hφ.exists_rate x s
        have hs' := interior_subset hs
        have := h2 s hs'.1
        rw [h4.deriv, hE, neg_im, exp_ofReal_mul_I_im]
        exact mul_nonpos_of_nonneg_of_nonpos hw (neg_nonpos.2
          (Real.sin_nonneg_of_nonneg_of_le_pi this.1 (this.2.trans hs'.2)))
    have h5 := hm (left_mem_Icc.2 Real.pi_pos.le) ht ht.1
    simp only [hφ.zero, h0] at h5
    exact le_antisymm h5 (hφ.mem_Icc _).1
  exact ⟨hz t ht, by rw [hE, h3 _ hz t ht]⟩

end IsSlowFlow

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]

/-- **A map that turns outside a side turns along a flow that stops at the side.** -/
theorem TurnsOutside.exists_slowFlow (hE : TurnsOutside h E) :
    ∃ d > 0, ∀ δ ∈ Ioc 0 d, ∃ (H : N → ℝ) (φ : ℝ → N → N), IsSlowFlow H E φ ∧
      (∀ x, H x = 0 ↔ h x ≤ -2 * δ) ∧ ∀ x, H x = 1 ↔ -δ ≤ h x := by
  obtain ⟨V, d, hd, hV, hr⟩ := hE.exists_field
  refine ⟨d / 2, half_pos hd, fun δ hδ => ?_⟩
  have hh := hE.isCompactSide.contMDiff
  set q : ℝ → ℝ := fun r => Real.smoothTransition ((r + 2 * δ) / δ) with hq
  have hqs : ContDiff ℝ ∞ q :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const δ)
  have hq0 : ∀ r, q r = 0 ↔ r ≤ -2 * δ := fun r => by
    rw [hq, Real.smoothTransition.zero_iff_nonpos, div_le_iff₀ hδ.1]
    constructor <;> intro h <;> linarith
  have hq1 : ∀ r, q r = 1 ↔ -δ ≤ r := fun r => by
    rw [hq, Real.smoothTransition.eq_one_iff_one_le, one_le_div hδ.1]
    constructor <;> intro h <;> linarith
  have hqI : ∀ r, q r ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hq' : ∀ r, 0 ≤ deriv q r := fun r => Monotone.deriv_nonneg fun a b hab =>
    Real.smoothTransition.monotone (by gcongr; exact hδ.1.le)
  -- the field
  have hre : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (E y).re :=
    Complex.reCLM.contDiff.contMDiff.comp hE.contMDiff
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (E y).im :=
    Complex.imCLM.contDiff.contMDiff.comp hE.contMDiff
  have htr : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (turnRate V E) :=
    (hre.mul (contMDiff_rateAlong him hV)).sub (him.mul (contMDiff_rateAlong hre hV))
  set w : N → ℝ := fun x => (1 - q (h x)) / turnRate V E x with hw
  have hwd : ∀ x, d < h x → q (h x) = 1 := fun x hx => (hq1 _).2 (by linarith [hδ.1])
  have hws : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ w := fun x => by
    rcases le_or_gt (h x) d with hx | hx
    · exact ((contMDiff_const.sub (hqs.contMDiff.comp hh)) x).div₀ (htr x) ((hr x).1 hx).ne'
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hh.continuous.continuousAt.eventually_const_lt hx] with y hy
      simp [hw, hwd y hy]
  set Y : N → EuclideanSpace ℝ (Fin 3) := fun x => w x • V x
  have hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) N) :=
    hws.smul_section hV
  have hYr : ∀ (u : N → ℝ) x, rateAlong Y u x = w x * rateAlong V u x := fun u x =>
    (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x).map_smul _ _
  have hYt : ∀ x, turnRate Y E x = 1 - q (h x) := fun x => by
    have h1 : turnRate Y E x = w x * turnRate V E x := by
      simp only [turnRate, hYr]
      ring
    rw [h1]
    rcases le_or_gt (h x) d with hx | hx
    · exact div_mul_cancel₀ _ ((hr x).1 hx).ne'
    · simp [hw, hwd x hx]
  -- its flow
  obtain ⟨φ, hφ, h0, hcurve, hadd, -, -, huniq⟩ := Manifold.exists_contMDiff_flow (I := 𝓡 3) hY
    isCompact_univ (fun _ _ => BoundarylessManifold.isInteriorPoint)
    fun x hx => absurd (mem_univ x) hx
  have hφ' : IsFlowOf φ Y := ⟨hφ, h0, hadd, hcurve⟩
  have hEd : ∀ x t, HasDerivAt (fun t => E (φ t x)) ((1 - q (h (φ t x)) : ℝ) * I * E (φ t x)) t :=
    fun x t => by
      let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E (φ t x)
      have hD : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) E (φ t x) D :=
        (hE.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
      rw [← hYt, ← complexRate_eq (hE.contMDiff.mdifferentiableAt (by simp))
        (.of_forall hE.norm_eq_one)]
      have h1 : HasFDerivAt (fun t => E (φ t x))
          (D.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (Y (φ t x)))) t :=
        (hD.comp t (hcurve x t)).hasFDerivAt
      refine h1.hasDerivAt.congr_deriv ?_
      show D ((1 : ℝ) • Y (φ t x)) = D (Y (φ t x))
      rw [one_smul]
  have hc : ∀ x, Continuous fun t => φ t x := fun x =>
    hφ.continuous.comp (continuous_id.prodMk continuous_const)
  refine ⟨fun x => q (h x), φ, ⟨hφ, h0, hadd, fun x => hqI _, fun x hx t => ?_, fun x => ?_,
    fun x t => ?_⟩, fun x => hq0 _, fun x => hq1 _⟩
  · have hx0 : Y x = 0 := by
      show w x • V x = 0
      simp [hw, hx]
    have h1 := huniq (fun _ => x) (-(|t| + 1)) (|t| + 1)
      ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩
      ((isMIntegralCurve_const hx0).isMIntegralCurveOn _) t
      ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    exact h1.symm
  · have hcont : Continuous fun t => 1 - q (h (φ t x)) :=
      continuous_const.sub (hqs.continuous.comp (hh.continuous.comp (hc x)))
    set α : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, 1 - q (h (φ s x))
    have hα : ∀ t, HasDerivAt α (1 - q (h (φ t x))) t := fun t =>
      intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
        (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
    refine ⟨α, intervalIntegral.integral_same, fun t => ⟨?_, hα t⟩⟩
    have h1 : ∀ t, HasDerivAt (fun t : ℝ => exp (-(α t * I)) * E (φ t x)) 0 t := fun t =>
      (((hα t).ofReal_comp.mul_const I).fun_neg.cexp.mul (hEd x t)).congr_deriv (by ring)
    have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
      (fun t => (h1 t).deriv) t 0
    have h3 : α 0 = 0 := intervalIntegral.integral_same
    simp only [h3, ofReal_zero, zero_mul, neg_zero, exp_zero, one_mul, h0] at h2
    rw [← h2, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  · have h1 := hasDerivAt_flow hφ' (hqs.contMDiff.comp hh) x t
    set y := φ t x
    have h2 : rateAlong Y (q ∘ h) y = deriv q (h y) * rateAlong Y h y :=
      rateAlong_real_comp Y (hqs.differentiable (by simp) _) (hh.mdifferentiableAt (by simp))
    rw [h2, hYr] at h1
    have hw0 : 0 ≤ w y := by
      rcases le_or_gt (h y) d with hy | hy
      · exact div_nonneg (by linarith [(hqI (h y)).2]) ((hr y).1 hy).le
      · simp [hw, hwd y hy]
    refine ⟨deriv q (h y) * w y, mul_nonneg (hq' _) hw0, h1.congr_deriv ?_⟩
    by_cases hy : |h y| ≤ d
    · rw [(hr y).2 hy, mul_assoc]
    · have h3 : deriv q (h y) = 0 := by
        rcases lt_abs.1 (not_le.1 hy) with hy | hy
        · refine (EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)) ?_).trans (deriv_const _ _)
          filter_upwards [lt_mem_nhds hy] with r hr
          exact (hq1 r).2 (by linarith [hδ.1])
        · refine (EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) ?_).trans (deriv_const _ _)
          filter_upwards [gt_mem_nhds (show h y < -d by linarith)] with r hr
          exact (hq0 r).2 (by linarith [hδ.2])
      rw [h3, zero_mul, zero_mul, zero_mul]

end FurtherProofs.PropertyP

end
