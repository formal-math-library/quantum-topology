/-
The conjugate point at a simple ramification point.
-/
import Canon.Lemmas.TopologicalRecursion.DeckInvolution

/-!
# The conjugate point

Near a simple ramification point `a` of `x` every other point `z` has exactly one conjugate, the
second point near `a` at which `x` takes the value `x z`.  The conjugation of the sheets takes `z`
to it.

## Main results

* `FurtherNotions.Recursion.isDeckInvolution_deriv_iff`: this for the differential of `x`.
* `FurtherNotions.Recursion.isDeckInvolution_logDeriv_iff`: this for the differential of `log x`.
-/

noncomputable section

namespace FurtherNotions.Recursion

open Filter Metric TopologicalRecursion
open scoped Topology

variable {x σ : ℂ → ℂ} {a : ℂ}

/-- In a square root coordinate for the differential of `x` the function `x` is a constant plus a
multiple of the square of the coordinate. -/
theorem eventually_eq_sq {τ : ℂ → ℂ} {c : ℂ} (hx : AnalyticAt ℂ x a) (hτ : AnalyticAt ℂ τ a)
    (hτ0 : τ a = 0) (he : ∀ᶠ z in 𝓝 a, deriv x z = c * τ z * deriv τ z) :
    ∀ᶠ z in 𝓝 a, x z = x a + c / 2 * τ z ^ 2 := by
  have key : ∀ᶠ z in 𝓝 a, HasDerivAt (fun w => x w - c / 2 * τ w ^ 2) 0 z := by
    filter_upwards [he, hx.eventually_analyticAt, hτ.eventually_analyticAt] with z hz hxz hτz
    refine (hxz.differentiableAt.hasDerivAt.fun_sub
      ((hτz.differentiableAt.hasDerivAt.fun_pow 2).const_mul (c / 2))).congr_deriv ?_
    rw [hz]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 key
  filter_upwards [ball_mem_nhds a hε] with z hz
  have := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball a ε).isPreconnected
    (fun w hw => (hb (mem_ball.1 hw)).differentiableAt.differentiableWithinAt)
    (fun w hw => (hb (mem_ball.1 hw)).deriv) hz (mem_ball_self hε)
  simp only [hτ0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]
    at this
  linear_combination this

/-- **The conjugate point.**  At a simple ramification point `a` of `x` the conjugation of the two
sheets is the map, continuous at `a`, which takes every other point near `a` to the second point
with the same value of `x`. -/
theorem isDeckInvolution_deriv_iff (hx : AnalyticAt ℂ x a) (h0 : deriv x a = 0)
    (h1 : deriv (deriv x) a ≠ 0) :
    IsDeckInvolution (deriv x) a σ ↔
      σ a = a ∧ ContinuousAt σ a ∧ ∀ᶠ z in 𝓝[≠] a, σ z ≠ z ∧ x (σ z) = x z := by
  obtain ⟨τ, hτ, hτ0, hτ1, he⟩ := exists_squareRootCoordinate hx.deriv h0 h1
  have hsq := eventually_eq_sq hx hτ hτ0 he
  have hlim : ∀ {ρ : ℂ → ℂ}, ContinuousAt ρ a → ρ a = a → Tendsto ρ (𝓝 a) (𝓝 a) :=
    fun h ha => by simpa [ha] using h.tendsto
  constructor
  · intro h
    refine ⟨h.1, h.2.1.continuousAt, ?_⟩
    filter_upwards [h.eventually_ne, mem_nhdsWithin_of_mem_nhds
      (h.eventually_coordinate hτ hτ0 hτ1 h1 he), mem_nhdsWithin_of_mem_nhds hsq,
      mem_nhdsWithin_of_mem_nhds ((hlim h.2.1.continuousAt h.1).eventually hsq)]
      with z hne hc hz hσz
    exact ⟨hne.1, by rw [hσz, hz, hc, neg_sq]⟩
  · rintro ⟨hσa, hσ, hev⟩
    obtain ⟨ρ, hρ⟩ := exists_isDeckInvolution hx.deriv h0 h1
    obtain ⟨φ, -, -, -, hl, -⟩ := exists_localInverse hτ (by simp [hτ1])
    have heq : σ =ᶠ[𝓝 a] ρ := by
      filter_upwards [eventually_nhdsWithin_iff.1 hev, hl, (hlim hσ hσa).eventually hl,
        (hlim hρ.2.1.continuousAt hρ.1).eventually hl, hsq, (hlim hσ hσa).eventually hsq,
        hρ.eventually_coordinate hτ hτ0 hτ1 h1 he] with z hz e1 e2 e3 s1 s2 e4
      rcases eq_or_ne z a with rfl | hza
      · rw [hσa, hρ.1]
      obtain ⟨hne, hxz⟩ := hz hza
      rw [s1, s2] at hxz
      have h2 := mul_left_cancel₀ (div_ne_zero h1 two_ne_zero) (add_left_cancel hxz)
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
      · exact absurd (by rw [← e2, h3, e1]) hne
      · rw [← e2, ← e3, h3, e4]
    refine ⟨hσa, hρ.2.1.congr heq.symm, heq.deriv_eq.trans hρ.2.2.1, ?_, hρ.2.2.2.2⟩
    filter_upwards [heq, heq.deriv, hρ.2.2.2.1] with z e1 e2 e3
    rw [e1, e2, e3]

/-- The conjugation depends only on the germ of the differential. -/
theorem isDeckInvolution_congr {dx dx' : ℂ → ℂ} (h : dx =ᶠ[𝓝 a] dx') :
    IsDeckInvolution dx a σ ↔ IsDeckInvolution dx' a σ := by
  suffices ∀ {f g : ℂ → ℂ}, f =ᶠ[𝓝 a] g → IsDeckInvolution f a σ → IsDeckInvolution g a σ from
    ⟨this h, this h.symm⟩
  rintro f g h ⟨h1, h2, h3, h4, h5, h6, h7⟩
  have hlim : Tendsto σ (𝓝 a) (𝓝 a) := by simpa [h1] using h2.continuousAt.tendsto
  refine ⟨h1, h2, h3, ?_, h5.congr h, h.self_of_nhds.symm.trans h6, h.deriv_eq ▸ h7⟩
  filter_upwards [h4, h, hlim.eventually h] with z e1 e2 e3
  rw [← e2, ← e3, e1]

/-- **The conjugate point** for a multiplicative coordinate: the curve enters by the differential of
`log x`, and conjugate points are those with the same value of `x`. -/
theorem isDeckInvolution_logDeriv_iff (hx : AnalyticAt ℂ x a) (ha : x a ≠ 0) (h0 : deriv x a = 0)
    (h1 : deriv (deriv x) a ≠ 0) :
    IsDeckInvolution (logDeriv x) a σ ↔
      σ a = a ∧ ContinuousAt σ a ∧ ∀ᶠ z in 𝓝[≠] a, σ z ≠ z ∧ x (σ z) = x z := by
  set y : ℂ → ℂ := fun z => Complex.log (x z / x a) with hy
  have hslit : ∀ᶠ z in 𝓝 a, x z / x a ∈ Complex.slitPlane :=
    hx.div_const.continuousAt.eventually (Complex.isOpen_slitPlane.eventually_mem
      (by simp [div_self ha]))
  have hya : AnalyticAt ℂ y a := hx.div_const.clog (by simp [div_self ha])
  have hd : deriv y =ᶠ[𝓝 a] logDeriv x := by
    filter_upwards [hslit, hx.eventually_analyticAt] with z hz hxz
    rw [hy, ((hxz.differentiableAt.hasDerivAt.div_const (x a)).clog hz).deriv, logDeriv_apply]
    field_simp
  have hd0 : deriv y a = 0 := by rw [hd.self_of_nhds, logDeriv_apply, h0, zero_div]
  have hd1 : deriv (deriv y) a ≠ 0 := by
    rw [hd.deriv_eq, show logDeriv x = fun z => deriv x z / x z from rfl,
      (hx.deriv.differentiableAt.hasDerivAt.fun_div hx.differentiableAt.hasDerivAt ha).deriv, h0]
    simp [ha, h1]
  rw [← isDeckInvolution_congr hd, isDeckInvolution_deriv_iff hya hd0 hd1]
  refine and_congr_right fun hσa => and_congr_right fun hσ => ?_
  have hlim : Tendsto σ (𝓝 a) (𝓝 a) := by simpa [hσa] using hσ.tendsto
  refine eventually_congr ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds hslit,
    mem_nhdsWithin_of_mem_nhds (hlim.eventually hslit)] with z hz hσz
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => by simp only [hy, h]⟩
  have := congrArg Complex.exp h
  rw [hy, Complex.exp_log (Complex.slitPlane_ne_zero hσz),
    Complex.exp_log (Complex.slitPlane_ne_zero hz)] at this
  exact (div_left_inj' ha).1 this

end FurtherNotions.Recursion

end
