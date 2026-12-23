/-
The Wronskian of two holomorphic functions and the square roots of quadratic forms in them.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Forms
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Removable

/-!
# The Wronskian and square roots of quadratic forms

If `u² = a f² + b g²` and `v² = c f² + d g²` for holomorphic functions on the half-plane, then the
Wronskian `f g' - f' g` is divisible by `u v`: with `r = g / f` the square roots of `a + b r²` and
`c + d r²` have no common zero, and each of them divides the derivative of `r`.

## Main results

* `FurtherNotions.HitchinOperator.exists_wronskian_eq_mul`: the quotient is holomorphic.
* `FurtherNotions.HitchinOperator.exists_eq_mul_of_wronskian`: functions with Wronskian zero.
-/

open FurtherTheory.Faithful Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

noncomputable section

namespace FurtherNotions.HitchinOperator

variable {z₀ a b c d : ℂ} {r s t : ℂ → ℂ}

/-- The derivative of `r` is divisible by every square root of `a + b r²`. -/
theorem exists_deriv_eq_mul (hr : AnalyticAt ℂ r z₀) (hs : AnalyticAt ℂ s z₀) (ha : a ≠ 0)
    (hb : b ≠ 0) (h : ∀ᶠ z in 𝓝 z₀, s z ^ 2 = a + b * r z ^ 2) :
    ∃ G, AnalyticAt ℂ G z₀ ∧ ∀ᶠ z in 𝓝 z₀, deriv r z = s z * G z := by
  by_cases hs0 : s z₀ = 0
  · have hr0 : b * r z₀ ≠ 0 := mul_ne_zero hb fun h0 => ha <| by
      simpa [hs0, h0] using h.self_of_nhds.symm
    refine ⟨fun z => deriv s z / (b * r z), hs.deriv.div (analyticAt_const.mul hr) hr0, ?_⟩
    filter_upwards [h.eventually_nhds, hs.eventually_analyticAt, hr.eventually_analyticAt,
      (hr.continuousAt.const_mul b).eventually_ne hr0] with z hz hsz hrz hbz
    have e1 := hsz.differentiableAt.hasDerivAt.pow 2
    have e2 := ((hrz.differentiableAt.hasDerivAt.pow 2).const_mul b).const_add a
    have e3 := (e1.congr_of_eventuallyEq (hz.mono fun w hw => hw.symm)).unique e2
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at e3
    rw [mul_div_assoc', eq_div_iff hbz]
    linear_combination -e3 / 2
  · refine ⟨fun z => deriv r z / s z, hr.deriv.div hs hs0, ?_⟩
    filter_upwards [hs.continuousAt.eventually_ne hs0] with z hz
    rw [mul_div_cancel₀ _ hz]

/-- The derivative of `r` is divisible by the product of two such square roots. -/
theorem exists_deriv_eq_mul_mul (hr : AnalyticAt ℂ r z₀) (hs : AnalyticAt ℂ s z₀)
    (ht : AnalyticAt ℂ t z₀) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hD : a * d ≠ b * c) (hs' : ∀ᶠ z in 𝓝 z₀, s z ^ 2 = a + b * r z ^ 2)
    (ht' : ∀ᶠ z in 𝓝 z₀, t z ^ 2 = c + d * r z ^ 2) :
    ∃ G, AnalyticAt ℂ G z₀ ∧ ∀ᶠ z in 𝓝 z₀, deriv r z = s z * t z * G z := by
  obtain ⟨G, hG, hG'⟩ := exists_deriv_eq_mul hr hs ha hb hs'
  obtain ⟨K, hK, hK'⟩ := exists_deriv_eq_mul hr ht hc hd ht'
  by_cases ht0 : t z₀ = 0
  · have hs0 : s z₀ ≠ 0 := fun hs0 => hD <| by
      have e1 := hs'.self_of_nhds
      have e2 := ht'.self_of_nhds
      rw [hs0] at e1
      rw [ht0] at e2
      linear_combination b * e2 - d * e1
    refine ⟨fun z => K z / s z, hK.div hs hs0, ?_⟩
    filter_upwards [hK', hs.continuousAt.eventually_ne hs0] with z hz hsz
    rw [hz]
    field_simp
  · refine ⟨fun z => G z / t z, hG.div ht ht0, ?_⟩
    filter_upwards [hG', ht.continuousAt.eventually_ne ht0] with z hz htz
    rw [hz]
    field_simp

variable {f g u v : ℂ → ℂ}

/-- A square root of a quadratic form in `f` and `r f` is a multiple of `f`. -/
theorem exists_eq_mul_of_sq (hf : AnalyticAt ℂ f z₀) (hu : AnalyticAt ℂ u z₀)
    (hr : AnalyticAt ℂ r z₀) (hf0 : ∀ᶠ z in 𝓝[≠] z₀, f z ≠ 0)
    (h : ∀ᶠ z in 𝓝[≠] z₀, u z ^ 2 = f z ^ 2 * (a + b * r z ^ 2)) :
    ∃ s, AnalyticAt ℂ s z₀ ∧ (∀ᶠ z in 𝓝[≠] z₀, u z = f z * s z) ∧
      ∀ᶠ z in 𝓝 z₀, s z ^ 2 = a + b * r z ^ 2 := by
  have hm : MeromorphicAt (u / f) z₀ := hu.meromorphicAt.div hf.meromorphicAt
  have hv : AnalyticAt ℂ (fun z => a + b * r z ^ 2) z₀ := by fun_prop
  have hsq : (u / f) ^ 2 =ᶠ[𝓝[≠] z₀] fun z => a + b * r z ^ 2 := by
    filter_upwards [h, hf0] with z hz h0
    rw [Pi.pow_apply, Pi.div_apply, div_pow, hz, mul_div_cancel_left₀ _ (pow_ne_zero 2 h0)]
  have h0 : 0 ≤ meromorphicOrderAt (u / f) z₀ := by
    have h1 := hv.meromorphicOrderAt_nonneg
    rw [← meromorphicOrderAt_congr hsq, sq, meromorphicOrderAt_mul hm hm] at h1
    by_contra! hn
    cases ho : meromorphicOrderAt (u / f) z₀ with
    | top => simp [ho] at hn
    | coe n =>
      rw [ho] at h1 hn
      norm_cast at h1 hn
      omega
  obtain ⟨s, hs, hus⟩ := hm.meromorphicOrderAt_nonneg_iff.1 h0
  refine ⟨s, hs, ?_, (ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    (hs.continuousAt.pow 2) hv.continuousAt).1 ?_⟩
  · filter_upwards [hus, hf0] with z hz h0
    rw [← hz, Pi.div_apply, mul_div_cancel₀ _ h0]
  · filter_upwards [hus, hsq] with z hz hz'
    rwa [Pi.pow_apply, hz] at hz'

/-- **The Wronskian of two functions is divisible by the square roots of two quadratic forms in
them**, near a point where the second function is a multiple of the first one. -/
theorem exists_wronskian_div (hf : AnalyticAt ℂ f z₀) (hg : AnalyticAt ℂ g z₀)
    (hu : AnalyticAt ℂ u z₀) (hv : AnalyticAt ℂ v z₀) (hf0 : ∀ᶠ z in 𝓝[≠] z₀, f z ≠ 0)
    (hu0 : ∀ᶠ z in 𝓝[≠] z₀, u z ≠ 0) (hv0 : ∀ᶠ z in 𝓝[≠] z₀, v z ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (hD : a * d ≠ b * c)
    (hu' : ∀ᶠ z in 𝓝[≠] z₀, u z ^ 2 = a * f z ^ 2 + b * g z ^ 2)
    (hv' : ∀ᶠ z in 𝓝[≠] z₀, v z ^ 2 = c * f z ^ 2 + d * g z ^ 2)
    (h : 0 ≤ meromorphicOrderAt (g / f) z₀) :
    ∃ G, AnalyticAt ℂ G z₀ ∧
      ∀ᶠ z in 𝓝[≠] z₀, (f z * deriv g z - deriv f z * g z) / (u z * v z) = G z := by
  obtain ⟨r, hr, hgr⟩ := (hg.meromorphicAt.div hf.meromorphicAt).meromorphicOrderAt_nonneg_iff.1 h
  have hgr' : ∀ᶠ z in 𝓝[≠] z₀, g z = f z * r z := by
    filter_upwards [hgr, hf0] with z hz h0
    rw [← hz, Pi.div_apply, mul_div_cancel₀ _ h0]
  obtain ⟨s, hs, hs1, hs2⟩ := exists_eq_mul_of_sq (a := a) (b := b) hf hu hr hf0 (by
    filter_upwards [hu', hgr'] with z hz hz'
    rw [hz, hz']
    ring)
  obtain ⟨t, ht, ht1, ht2⟩ := exists_eq_mul_of_sq (a := c) (b := d) hf hv hr hf0 (by
    filter_upwards [hv', hgr'] with z hz hz'
    rw [hz, hz']
    ring)
  obtain ⟨G, hG, hG'⟩ := exists_deriv_eq_mul_mul hr hs ht ha hb hc hd hD hs2 ht2
  refine ⟨G, hG, ?_⟩
  filter_upwards [eventually_eventually_nhdsWithin.2 hgr', hgr', hf0, hu0, hv0, hs1, ht1,
    nhdsWithin_le_nhds hG', nhdsWithin_le_nhds hf.eventually_analyticAt,
    nhdsWithin_le_nhds hr.eventually_analyticAt, self_mem_nhdsWithin] with z hz e f0 u0 v0 e1 e2 e3
    hfz hrz hne
  have e4 : deriv g z = deriv f z * r z + f z * deriv r z := by
    rw [isOpen_compl_singleton.nhdsWithin_eq hne] at hz
    exact ((hfz.differentiableAt.hasDerivAt.mul
      hrz.differentiableAt.hasDerivAt).congr_of_eventuallyEq hz).deriv
  rw [div_eq_iff (mul_ne_zero u0 v0), e4, e, e1, e2, e3]
  ring

/-- The zeros of a holomorphic function on the half-plane are isolated. -/
theorem eventually_ne_zero (hf : DifferentiableOn ℂ f upperHalfPlaneSet)
    (hf0 : ∃ z ∈ upperHalfPlaneSet, f z ≠ 0) (hz₀ : z₀ ∈ upperHalfPlaneSet) :
    ∀ᶠ z in 𝓝[≠] z₀, f z ≠ 0 := by
  have hf' := hf.analyticOnNhd isOpen_upperHalfPlaneSet
  refine ((hf' z₀ hz₀).eventually_eq_zero_or_eventually_ne_zero).resolve_left fun h0 => ?_
  obtain ⟨z, hz, hfz⟩ := hf0
  exact hfz (hf'.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    convex_upperHalfPlaneSet.isPreconnected hz₀ h0 hz)

/-- **The Wronskian of two functions is divisible by the square roots of two quadratic forms in
them.** -/
theorem exists_wronskian_eq_mul (hf : DifferentiableOn ℂ f upperHalfPlaneSet)
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (hu : DifferentiableOn ℂ u upperHalfPlaneSet)
    (hv : DifferentiableOn ℂ v upperHalfPlaneSet) (hf0 : ∃ z ∈ upperHalfPlaneSet, f z ≠ 0)
    (hg0 : ∃ z ∈ upperHalfPlaneSet, g z ≠ 0) (hu0 : ∃ z ∈ upperHalfPlaneSet, u z ≠ 0)
    (hv0 : ∃ z ∈ upperHalfPlaneSet, v z ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hD : a * d ≠ b * c) (hu' : ∀ z ∈ upperHalfPlaneSet, u z ^ 2 = a * f z ^ 2 + b * g z ^ 2)
    (hv' : ∀ z ∈ upperHalfPlaneSet, v z ^ 2 = c * f z ^ 2 + d * g z ^ 2) :
    ∃ F, DifferentiableOn ℂ F upperHalfPlaneSet ∧ ∀ z ∈ upperHalfPlaneSet,
      f z * deriv g z - deriv f z * g z = u z * v z * F z := by
  have hA : ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f upperHalfPlaneSet → ∀ z ∈ upperHalfPlaneSet,
      AnalyticAt ℂ f z := fun hf => hf.analyticOnNhd isOpen_upperHalfPlaneSet
  have key : ∀ z₀ ∈ upperHalfPlaneSet, ∃ G, AnalyticAt ℂ G z₀ ∧
      ∀ᶠ z in 𝓝[≠] z₀, (f z * deriv g z - deriv f z * g z) / (u z * v z) = G z := fun z₀ hz₀ => by
    have e : ∀ᶠ z in 𝓝[≠] z₀, z ∈ upperHalfPlaneSet :=
      nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz₀)
    by_cases h : 0 ≤ meromorphicOrderAt (g / f) z₀
    · exact exists_wronskian_div (hA hf _ hz₀) (hA hg _ hz₀) (hA hu _ hz₀) (hA hv _ hz₀)
        (eventually_ne_zero hf hf0 hz₀) (eventually_ne_zero hu hu0 hz₀)
        (eventually_ne_zero hv hv0 hz₀) ha hb hc hd hD (e.mono hu') (e.mono hv') h
    · obtain ⟨G, hG, hG'⟩ := exists_wronskian_div (hA hg _ hz₀) (hA hf _ hz₀) (hA hu _ hz₀)
        (hA hv _ hz₀) (eventually_ne_zero hg hg0 hz₀) (eventually_ne_zero hu hu0 hz₀)
        (eventually_ne_zero hv hv0 hz₀) hb ha hd hc (fun h => hD (by linear_combination -h))
        (e.mono fun z hz => by rw [hu' z hz]; ring) (e.mono fun z hz => by rw [hv' z hz]; ring) (by
          rw [← inv_div, meromorphicOrderAt_inv]
          cases ho : meromorphicOrderAt (g / f) z₀ with
          | top => exact le_top
          | coe n =>
            rw [ho] at h
            norm_cast at h ⊢
            omega)
      refine ⟨fun z => -G z, hG.neg, hG'.mono fun z hz => ?_⟩
      beta_reduce
      rw [← hz]
      ring
  refine ⟨regularise fun z => (f z * deriv g z - deriv f z * g z) / (u z * v z), fun z₀ hz₀ => ?_,
    fun z₀ hz₀ => ?_⟩
  all_goals
    obtain ⟨G, hG, hG'⟩ := key z₀ hz₀
    have h1 := regularise_eventuallyEq hG'
      (hG.eventually_analyticAt.mono fun z hz => hz.continuousAt)
  · exact (hG.congr (h1.mono fun z hz => hz.symm)).differentiableAt.differentiableWithinAt
  · have h2 : ∀ᶠ z in 𝓝 z₀, f z * deriv g z - deriv f z * g z = u z * v z * G z := by
      refine (ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
        (((hA hf _ hz₀).mul (hA hg _ hz₀).deriv).sub
          ((hA hf _ hz₀).deriv.mul (hA hg _ hz₀))).continuousAt
        (((hA hu _ hz₀).mul (hA hv _ hz₀)).mul hG).continuousAt).1 ?_
      filter_upwards [hG', eventually_ne_zero hu hu0 hz₀, eventually_ne_zero hv hv0 hz₀] with z hz
        h3 h4
      exact ((div_eq_iff (mul_ne_zero h3 h4)).1 hz).trans (mul_comm _ _)
    rw [h2.self_of_nhds, h1.self_of_nhds]

/-- Functions with Wronskian zero are proportional. -/
theorem exists_eq_mul_of_wronskian (hf : DifferentiableOn ℂ f upperHalfPlaneSet)
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (hf0 : ∃ z ∈ upperHalfPlaneSet, f z ≠ 0)
    (h : ∀ z ∈ upperHalfPlaneSet, f z * deriv g z - deriv f z * g z = 0) :
    ∃ k : ℂ, ∀ z ∈ upperHalfPlaneSet, g z = k * f z := by
  obtain ⟨z₀, hz₀, hne⟩ := hf0
  have hd : ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f upperHalfPlaneSet → ∀ z ∈ upperHalfPlaneSet,
      DifferentiableAt ℂ f z := fun hf z hz =>
    hf.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)
  obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff_ball.1
    ((isOpen_upperHalfPlaneSet.eventually_mem hz₀).and
      ((hd hf z₀ hz₀).continuousAt.eventually_ne hne))
  have hc : ∀ z ∈ Metric.ball z₀ r, g z = g z₀ / f z₀ * f z := fun z hz => by
    have h1 := Metric.isOpen_ball.is_const_of_deriv_eq_zero (f := fun z => g z / f z)
      (convex_ball z₀ r).isPreconnected (fun w hw => ((hd hg w (hB w hw).1).div
        (hd hf w (hB w hw).1) (hB w hw).2).differentiableWithinAt) (fun w hw => ?_) hz
      (Metric.mem_ball_self hr)
    · rw [← h1, div_mul_cancel₀ _ (hB z hz).2]
    · obtain ⟨hw1, hw2⟩ := hB w hw
      refine (deriv_fun_div (hd hg w hw1) (hd hf w hw1) hw2).trans ?_
      rw [Pi.zero_apply, div_eq_zero_iff]
      exact Or.inl (by linear_combination h w hw1)
  exact ⟨g z₀ / f z₀,
    (hg.analyticOnNhd isOpen_upperHalfPlaneSet).eqOn_of_preconnected_of_eventuallyEq
      ((hf.const_mul _).analyticOnNhd isOpen_upperHalfPlaneSet)
      convex_upperHalfPlaneSet.isPreconnected hz₀
      (eventually_of_mem (Metric.ball_mem_nhds z₀ hr) hc)⟩

end FurtherNotions.HitchinOperator
