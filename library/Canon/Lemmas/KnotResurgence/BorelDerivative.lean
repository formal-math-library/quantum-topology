/-
Resurgence by the derivative of the Borel transform.
-/
import Canon.Analysis.BorelSummation
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.HasPrimitives

/-!
# Resurgence by the derivative of the Borel transform

The Borel transform of `∑ aₙ τⁿ` is written here `∑ aₙ ζⁿ / n!`.  Others take `∑ aₙ₊₁ ζⁿ / n!`,
which is its derivative and does not see the constant term.  A germ continues along a path exactly
when its derivative does, so the two give the same resurgent series.

## Main results

* `PowerSeries.isResurgent_iff_continuesAlong`: resurgence with the other transform.
-/

open Filter Metric Set
open scoped Nat Topology unitInterval

namespace PowerSeries

/-- The functions that a Borel transform represents at `0`. -/
private theorem hasFPowerSeriesAt_zero_iff_iteratedDeriv {f : PowerSeries ℂ} {g : ℂ → ℂ} :
    HasFPowerSeriesAt g (borelSeries f) 0 ↔
      AnalyticAt ℂ g 0 ∧ ∀ n, iteratedDeriv n g 0 = coeff n f := by
  have hn : ∀ n : ℕ, (n ! : ℂ) ≠ 0 := fun n => by exact_mod_cast n.factorial_ne_zero
  constructor
  · intro h
    refine ⟨h.analyticAt, fun n => ?_⟩
    have e := congrArg (fun p => FormalMultilinearSeries.coeff p n)
      (h.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries h)
    simp only [borelSeries, borelTransform, FormalMultilinearSeries.coeff_ofScalars, coeff_mk] at e
    exact (div_left_inj' (hn n)).1 e
  · rintro ⟨h, e⟩
    have h1 := h.hasFPowerSeriesAt
    simp only [e] at h1
    simpa only [borelSeries, borelTransform, coeff_mk] using h1

/-- Two primitives of one function differ by a constant. -/
private theorem eventually_sub_eq {P Q h : ℂ → ℂ} {z₀ : ℂ}
    (hP : ∀ᶠ z in 𝓝 z₀, HasDerivAt P (h z) z) (hQ : ∀ᶠ z in 𝓝 z₀, HasDerivAt Q (h z) z) :
    ∀ᶠ z in 𝓝 z₀, P z - P z₀ = Q z - Q z₀ := by
  obtain ⟨r, hr, H⟩ := eventually_nhds_iff_ball.1 (hP.and hQ)
  have hd : ∀ z ∈ ball z₀ r, HasDerivAt (P - Q) 0 z := fun z hz => by
    simpa using (H z hz).1.sub (H z hz).2
  filter_upwards [ball_mem_nhds z₀ hr] with z hz
  have e : P z - Q z = P z₀ - Q z₀ := isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball z₀ r).isPreconnected
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) (fun z hz => (hd z hz).deriv)
    hz (mem_ball_self hr)
  linear_combination e

/-- The nearest point of a step of a partition. -/
private def clamp (τ : ℕ → I) (n : ℕ) (s : I) : I := max (τ n) (min s (τ (n + 1)))

private theorem sum_clamp {τ : ℕ → I} (h0 : τ 0 = 0) (hτ : Monotone τ) (q : I → ℂ) (s : I) (N : ℕ) :
    ∑ n ∈ Finset.range N, (q (clamp τ n s) - q (τ n)) = q (min s (τ N)) - q 0 := by
  induction N with
  | zero => simp [h0]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, clamp]
    rcases le_total s (τ N) with h | h
    · rw [min_eq_left h, min_eq_left (h.trans (hτ N.le_succ)), max_eq_left h]
      ring
    · rw [min_eq_right h, max_eq_right (le_min h (hτ N.le_succ))]
      ring

/-- **The primitives along a path** of functions that agree near it. -/
private theorem exists_values {γ : C(I, ℂ)} {P h : I → ℂ → ℂ}
    (hP : ∀ t, ∀ᶠ z in 𝓝 (γ t), HasDerivAt (P t) (h t z) z)
    (hh : ∀ t, ∀ᶠ s in 𝓝 t, h s =ᶠ[𝓝 (γ s)] h t) :
    ∃ F : I → ℂ, ∀ t, ∀ᶠ s in 𝓝 t, F s - F t = P t (γ s) - P t (γ t) := by
  -- near every time the functions are one function with a primitive
  set U : I → Set I := fun t => interior {s | h s =ᶠ[𝓝 (γ s)] h t ∧
    ∀ᶠ z in 𝓝 (γ s), HasDerivAt (P t) (h t z) z}
  have hU : ∀ t, t ∈ U t := fun t => mem_interior_iff_mem_nhds.2
    ((hh t).and ((γ.continuous.tendsto t).eventually (hP t).eventually_nhds))
  obtain ⟨τ, h0, hτ, ⟨N, hN⟩, hi⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := U) (fun _ => isOpen_interior) fun t _ => mem_iUnion.2 ⟨t, hU t⟩
  choose i hi using hi
  refine ⟨fun s => ∑ n ∈ Finset.range N, (P (i n) (γ (clamp τ n s)) - P (i n) (γ (τ n))),
    fun t => ?_⟩
  have hc : ∀ n, Continuous (clamp τ n) := fun n => by unfold clamp; fun_prop
  have key : ∀ n, ∀ᶠ s in 𝓝 t, P (i n) (γ (clamp τ n s)) - P (i n) (γ (clamp τ n t)) =
      P t (γ (clamp τ n s)) - P t (γ (clamp τ n t)) := fun n => by
    rcases lt_or_ge t (τ n) with h1 | h1
    · filter_upwards [Iio_mem_nhds h1] with s hs
      have e : ∀ s, s < τ n → clamp τ n s = τ n := fun s hs =>
        max_eq_left ((min_le_left _ _).trans hs.le)
      rw [e s hs, e t h1, sub_self, sub_self]
    rcases lt_or_ge (τ (n + 1)) t with h2 | h2
    · filter_upwards [Ioi_mem_nhds h2] with s hs
      have e : ∀ s, τ (n + 1) < s → clamp τ n s = τ (n + 1) := fun s hs => by
        rw [clamp, min_eq_right hs.le, max_eq_right (hτ n.le_succ)]
      rw [e s hs, e t h2, sub_self, sub_self]
    have ht : clamp τ n t = t := by rw [clamp, min_eq_left h2, max_eq_right h1]
    obtain ⟨e1, e2⟩ := interior_subset (hi n ⟨h1, h2⟩)
    have hQ : ∀ᶠ z in 𝓝 (γ t), HasDerivAt (P t) (h (i n) z) z := by
      filter_upwards [hP t, e1] with z hz hz'
      rwa [← hz']
    have hlim : Tendsto (fun s => γ (clamp τ n s)) (𝓝 t) (𝓝 (γ t)) := by
      have := (γ.continuous.comp (hc n)).tendsto t
      rwa [Function.comp_apply, ht] at this
    rw [ht]
    exact hlim.eventually (eventually_sub_eq e2 hQ)
  filter_upwards [(Finset.range N).eventually_all.2 fun n _ => key n] with s hs
  have e := sum_clamp h0 hτ (fun s => P t (γ s))
  rw [← Finset.sum_sub_distrib]
  have e1 := e s N
  have e2 := e t N
  rw [hN N le_rfl, min_eq_left (show s ≤ 1 from s.2.2)] at e1
  rw [hN N le_rfl, min_eq_left (show t ≤ 1 from t.2.2)] at e2
  calc _ = ∑ n ∈ Finset.range N, ((P t (γ (clamp τ n s)) - P t (γ (τ n))) -
        (P t (γ (clamp τ n t)) - P t (γ (τ n)))) :=
        Finset.sum_congr rfl fun n hn => by linear_combination hs n hn
    _ = _ := by
      rw [Finset.sum_sub_distrib, e1, e2]
      ring

/-- **A germ continues along a path** exactly when its derivative does. -/
theorem continuesAlong_borelSeries_iff (f : PowerSeries ℂ) {γ : C(I, ℂ)} (h0 : γ 0 = 0) :
    ContinuesAlong (borelSeries (mk fun n => coeff (n + 1) f)) γ ↔
      ContinuesAlong (borelSeries f) γ := by
  unfold ContinuesAlong
  rw [h0]
  constructor
  · rintro ⟨h, hh0, hha, hhc⟩
    rw [hasFPowerSeriesAt_zero_iff_iteratedDeriv] at hh0
    have hP : ∀ t, ∃ P : ℂ → ℂ, ∀ᶠ z in 𝓝 (γ t), HasDerivAt P (h t z) z := fun t => by
      obtain ⟨r, hr, H⟩ := eventually_nhds_iff_ball.1 (hha t).eventually_analyticAt
      obtain ⟨P, hP⟩ := DifferentiableOn.isExactOn_ball fun z hz =>
        (H z hz).differentiableAt.differentiableWithinAt
      exact ⟨P, eventually_nhds_iff_ball.2 ⟨r, hr, hP⟩⟩
    choose P hP using hP
    obtain ⟨F, hF⟩ := exists_values hP hhc
    set C : I → ℂ := fun t => F t - F 0 + coeff 0 f - P t (γ t) with hC
    have hG : ∀ t, ∀ᶠ z in 𝓝 (γ t), HasDerivAt (fun z => P t z + C t) (h t z) z := fun t =>
      (hP t).mono fun z hz => hz.add_const (C t)
    have hGa : ∀ t, AnalyticAt ℂ (fun z => P t z + C t) (γ t) := fun t => by
      obtain ⟨r, hr, H⟩ := eventually_nhds_iff_ball.1 (hG t)
      exact DifferentiableOn.analyticAt (fun z hz =>
        (H z hz).differentiableAt.differentiableWithinAt) (ball_mem_nhds _ hr)
    refine ⟨fun t z => P t z + C t,
      hasFPowerSeriesAt_zero_iff_iteratedDeriv.2 ⟨h0 ▸ hGa 0, fun n => ?_⟩, hGa, fun t => ?_⟩
    · rcases n with _ | n
      · simp [hC, h0]
      · have e : deriv (fun z => P 0 z + C 0) =ᶠ[𝓝 0] h 0 := h0 ▸ (hG 0).mono fun z hz => hz.deriv
        rw [iteratedDeriv_succ', e.iteratedDeriv_eq n, hh0.2 n, coeff_mk]
    · filter_upwards [hF t, hhc t, (γ.continuous.tendsto t).eventually (hP t).eventually_nhds]
        with s hs hs' hs''
      have e := eventually_sub_eq (hP s) (Q := P t) (by
        filter_upwards [hs', hs''] with z hz hz'
        rwa [hz])
      filter_upwards [e] with z hz
      simp only [hC]
      linear_combination hz + hs
  · rintro ⟨g, hg0, hga, hgc⟩
    rw [hasFPowerSeriesAt_zero_iff_iteratedDeriv] at hg0
    refine ⟨fun t => deriv (g t),
      hasFPowerSeriesAt_zero_iff_iteratedDeriv.2 ⟨hg0.1.deriv, fun n => ?_⟩,
      fun t => (hga t).deriv, fun t => (hgc t).mono fun s hs => hs.deriv⟩
    rw [← iteratedDeriv_succ', hg0.2, coeff_mk]

/-- **Resurgence with the transform** `∑ aₙ₊₁ ζⁿ / n!`: the series `∑ aₙ τⁿ` is resurgent exactly
when this transform has positive radius of convergence and there is a closed discrete set `Ω` such
that the germ at `0` continues along every path that starts at `0` and afterwards avoids `Ω`. -/
theorem isResurgent_iff_continuesAlong (f : PowerSeries ℂ) : f.IsResurgent ↔
    0 < (FormalMultilinearSeries.ofScalars ℂ fun n => coeff (n + 1) f / (n ! : ℂ)).radius ∧
      ∃ Ω : Set ℂ, IsClosed Ω ∧ IsDiscrete Ω ∧
        ∀ γ : C(I, ℂ), γ 0 = 0 → (∀ t, t ≠ 0 → γ t ∉ Ω) → ContinuesAlong
          (FormalMultilinearSeries.ofScalars ℂ fun n => coeff (n + 1) f / (n ! : ℂ)) γ := by
  have hr : ∀ f : PowerSeries ℂ, 0 < (borelSeries f).radius ↔
      ContinuesAlong (borelSeries f) (ContinuousMap.const I 0) := fun f =>
    ⟨fun h => ⟨fun _ => (borelSeries f).sum,
      ((borelSeries f).hasFPowerSeriesOnBall h).hasFPowerSeriesAt, fun _ =>
        ((borelSeries f).hasFPowerSeriesOnBall h).analyticAt, fun _ => .of_forall fun _ => .rfl⟩,
      fun ⟨_, h, _⟩ => h.radius_pos⟩
  have e : FormalMultilinearSeries.ofScalars ℂ (fun n => coeff (n + 1) f / (n ! : ℂ)) =
      borelSeries (mk fun n => coeff (n + 1) f) := by
    simp [borelSeries, borelTransform]
  unfold IsResurgent
  rw [e, hr, hr (mk _), continuesAlong_borelSeries_iff f rfl]
  refine and_congr_right fun _ => exists_congr fun Ω => and_congr_right fun _ =>
    and_congr_right fun _ => forall_congr' fun γ => forall_congr' fun h0 => ?_
  rw [continuesAlong_borelSeries_iff f h0]

end PowerSeries
