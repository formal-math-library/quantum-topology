/-
Coordinates at a simple ramification point of the logarithm of a function.
-/
import Canon.Lemmas.TopologicalRecursion.DeckInvolution
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Square root coordinates of `log m`

Let `m` be a function on a Riemann surface and `ψ` a coordinate at the point `ψ 0` with
`m (ψ z) = m (ψ 0) exp (k z²)`.

## Main results

* `FurtherTheory.SpectralCurve.exists_involution`: near `ψ 0` there is exactly one map other than
  the identity under which `m` is unchanged; in the coordinate it is `z ↦ -z`.
* `FurtherTheory.SpectralCurve.eventually_eq_or_eq_neg`: `ψ` is determined up to `z ↦ -z`.
* `FurtherTheory.SpectralCurve.exists_squareCoordinate`: such a `ψ` exists at every simple
  critical point at which `m` is not zero.
-/

noncomputable section

namespace FurtherTheory.SpectralCurve

open Filter TopologicalRecursion
open scoped Topology

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {m : X → ℂ} {ψ ψ' : ℂ → X} {k : ℂ}

/-- A coordinate has a local inverse. -/
theorem exists_coordinateInverse (hc : ContinuousAt ψ 0)
    (ha : AnalyticAt ℂ (chartAt ℂ (ψ 0) ∘ ψ) 0) (hd : deriv (chartAt ℂ (ψ 0) ∘ ψ) 0 ≠ 0) :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ (chartAt ℂ (ψ 0) (ψ 0)) ∧ φ (chartAt ℂ (ψ 0) (ψ 0)) = 0 ∧
      (∀ᶠ z in 𝓝 0, φ (chartAt ℂ (ψ 0) (ψ z)) = z) ∧
        ∀ᶠ p in 𝓝 (ψ 0), ψ (φ (chartAt ℂ (ψ 0) p)) = p := by
  obtain ⟨φ, hφ, hφ0, -, hl, hr⟩ := exists_localInverse ha hd
  refine ⟨φ, hφ, hφ0, hl, ?_⟩
  have hchart : ContinuousAt (chartAt ℂ (ψ 0)) (ψ 0) :=
    (chartAt ℂ (ψ 0)).continuousAt (mem_chart_source ℂ (ψ 0))
  have hτ : Tendsto (fun p => φ (chartAt ℂ (ψ 0) p)) (𝓝 (ψ 0)) (𝓝 0) := by
    have := hφ.continuousAt.tendsto.comp hchart.tendsto
    rwa [hφ0] at this
  filter_upwards [hchart.eventually hr, (chartAt ℂ (ψ 0)).open_source.mem_nhds
    (mem_chart_source ℂ (ψ 0)), (hc.tendsto.comp hτ).eventually
      ((chartAt ℂ (ψ 0)).open_source.mem_nhds (mem_chart_source ℂ (ψ 0)))] with p h1 h2 h3
  exact (chartAt ℂ (ψ 0)).injOn h3 h2 h1

/-- Near the origin the squares of two numbers are equal if their exponentials are. -/
theorem eventually_exp_sq_eq (hk : k ≠ 0) :
    ∀ᶠ x : ℂ × ℂ in 𝓝 (0, 0), Complex.exp (k * x.1 ^ 2) = Complex.exp (k * x.2 ^ 2) →
      x.1 = x.2 ∨ x.1 = -x.2 := by
  have h : ContinuousAt (fun x : ℂ × ℂ => k * x.1 ^ 2 - k * x.2 ^ 2) (0, 0) := by fun_prop
  have h1 : ∀ᶠ x : ℂ × ℂ in 𝓝 (0, 0), k * x.1 ^ 2 - k * x.2 ^ 2 ∈ Metric.ball (0 : ℂ) 1 :=
    h.eventually_mem (by simpa using Metric.ball_mem_nhds (0 : ℂ) one_pos)
  filter_upwards [h1] with x hx he
  rw [Metric.mem_ball, dist_zero_right] at hx
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have hn0 : n = 0 := by
    by_contra h0
    have h2 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    have h3 : ‖k * x.1 ^ 2 - k * x.2 ^ 2‖ = |(n : ℝ)| * (2 * Real.pi) := by
      rw [show k * x.1 ^ 2 - k * x.2 ^ 2 = (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by
        push_cast; linear_combination hn, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith [Real.two_le_pi]
  refine sq_eq_sq_iff_eq_or_eq_neg.1 (mul_left_cancel₀ hk ?_)
  rw [hn, hn0]
  simp

/-- **The local involution.**  Near the ramification point `ψ 0` exactly one map other than the
identity leaves `m` unchanged; it is an involution, in the coordinate `ψ` the map `z ↦ -z`. -/
theorem exists_involution (hc : ContinuousAt ψ 0)
    (ha : AnalyticAt ℂ (chartAt ℂ (ψ 0) ∘ ψ) 0) (hd : deriv (chartAt ℂ (ψ 0) ∘ ψ) 0 ≠ 0)
    (hk : k ≠ 0)
    (hm : m (ψ 0) ≠ 0) (hsq : ∀ᶠ z in 𝓝 0, m (ψ z) = m (ψ 0) * Complex.exp (k * z ^ 2)) :
    ∃ j : X → X, ContinuousAt j (ψ 0) ∧ j (ψ 0) = ψ 0 ∧ (∀ᶠ z in 𝓝 0, j (ψ z) = ψ (-z)) ∧
      (∀ᶠ p in 𝓝 (ψ 0), m (j p) = m p ∧ j (j p) = p ∧ (p ≠ ψ 0 → j p ≠ p)) ∧
      ∀ j' : X → X, ContinuousAt j' (ψ 0) → j' (ψ 0) = ψ 0 →
        (∀ᶠ p in 𝓝 (ψ 0), m (j' p) = m p ∧ (p ≠ ψ 0 → j' p ≠ p)) →
          ∀ᶠ p in 𝓝 (ψ 0), j' p = j p := by
  obtain ⟨φ, hφ, hφ0, hl, hr⟩ := exists_coordinateInverse hc ha hd
  have hchart : ContinuousAt (chartAt ℂ (ψ 0)) (ψ 0) :=
    (chartAt ℂ (ψ 0)).continuousAt (mem_chart_source ℂ (ψ 0))
  set τ : X → ℂ := fun p => φ (chartAt ℂ (ψ 0) p) with hτdef
  have hτ0 : τ (ψ 0) = 0 := hφ0
  have hτ : Tendsto τ (𝓝 (ψ 0)) (𝓝 0) := by
    have := hφ.continuousAt.tendsto.comp hchart.tendsto
    rwa [hφ0] at this
  have hneg : Tendsto (fun z : ℂ => -z) (𝓝 0) (𝓝 0) := continuous_neg.tendsto' 0 0 neg_zero
  have hj : Tendsto (fun p => ψ (-τ p)) (𝓝 (ψ 0)) (𝓝 (ψ 0)) := hc.tendsto.comp (hneg.comp hτ)
  refine ⟨fun p => ψ (-τ p), ?_, by simp [hτ0], ?_, ?_, fun j' hj' hj0 hm' => ?_⟩
  · simpa [ContinuousAt, hτ0] using hj
  · filter_upwards [hl] with z hz
    rw [hτdef]
    simp only [hz]
  · filter_upwards [hr, (hneg.comp hτ).eventually hsq, hτ.eventually hsq,
      (hneg.comp hτ).eventually hl] with p h1 h2 h3 h4
    change ψ (τ p) = p at h1
    change m (ψ (-τ p)) = m (ψ 0) * Complex.exp (k * (-τ p) ^ 2) at h2
    change τ (ψ (-τ p)) = -τ p at h4
    refine ⟨?_, by rw [h4, neg_neg, h1], fun hp he => hp ?_⟩
    · rw [h2, neg_sq, ← h3, h1]
    · rw [he] at h4
      rw [← h1, show τ p = 0 by linear_combination h4 / 2]
  · have hj'' : Tendsto j' (𝓝 (ψ 0)) (𝓝 (ψ 0)) := by simpa [ContinuousAt, hj0] using hj'
    have hpair : Tendsto (fun p => (τ (j' p), τ p)) (𝓝 (ψ 0)) (𝓝 (0, 0)) :=
      (hτ.comp hj'').prodMk_nhds hτ
    filter_upwards [hm', hr, hj''.eventually hr, hτ.eventually hsq,
      (hτ.comp hj'').eventually hsq, hpair.eventually (eventually_exp_sq_eq hk)]
      with p h1 h2 h3 h4 h5 h6
    change ψ (τ p) = p at h2
    change ψ (τ (j' p)) = j' p at h3
    change m (ψ (τ (j' p))) = m (ψ 0) * Complex.exp (k * τ (j' p) ^ 2) at h5
    rw [h3, h1.1] at h5
    rw [h2, h5] at h4
    rcases h6 (mul_left_cancel₀ hm h4) with h7 | h7
    · by_cases hp : p = ψ 0
      · rw [hp, hj0, hτ0, neg_zero]
      · refine absurd ?_ (h1.2 hp)
        rw [← h3, h7, h2]
    · rw [← h3, h7]

/-- **The coordinate is unique up to its sign.** -/
theorem eventually_eq_or_eq_neg (hc : ContinuousAt ψ 0)
    (ha : AnalyticAt ℂ (chartAt ℂ (ψ 0) ∘ ψ) 0) (hd : deriv (chartAt ℂ (ψ 0) ∘ ψ) 0 ≠ 0)
    (hk : k ≠ 0) (hm : m (ψ 0) ≠ 0)
    (hsq : ∀ᶠ z in 𝓝 0, m (ψ z) = m (ψ 0) * Complex.exp (k * z ^ 2)) (h0 : ψ' 0 = ψ 0)
    (hc' : ContinuousAt ψ' 0) (ha' : AnalyticAt ℂ (chartAt ℂ (ψ 0) ∘ ψ') 0)
    (hsq' : ∀ᶠ z in 𝓝 0, m (ψ' z) = m (ψ 0) * Complex.exp (k * z ^ 2)) :
    (∀ᶠ z in 𝓝 0, ψ' z = ψ z) ∨ ∀ᶠ z in 𝓝 0, ψ' z = ψ (-z) := by
  obtain ⟨φ, hφ, hφ0, hl, hr⟩ := exists_coordinateInverse hc ha hd
  have hψ' : Tendsto ψ' (𝓝 0) (𝓝 (ψ 0)) := by simpa [ContinuousAt, h0] using hc'
  set t : ℂ → ℂ := fun z => φ (chartAt ℂ (ψ 0) (ψ' z)) with ht
  have hta : AnalyticAt ℂ t 0 := AnalyticAt.fun_comp (f := chartAt ℂ (ψ 0) ∘ ψ')
    (by simpa [h0] using hφ) ha'
  have ht0 : t 0 = 0 := by rw [ht]; simpa [h0] using hφ0
  have hlim : Tendsto t (𝓝 0) (𝓝 0) := by simpa [ht0] using hta.continuousAt.tendsto
  have hψt : ∀ᶠ z in 𝓝 0, ψ (t z) = ψ' z := hψ'.eventually hr
  have key : ∀ᶠ z in 𝓝 0, (t z - z) * (t z + z) = 0 := by
    filter_upwards [hψt, hsq', hlim.eventually hsq,
      (hlim.prodMk_nhds tendsto_id).eventually (eventually_exp_sq_eq hk)] with z h1 h2 h3 h4
    rw [h1, h2] at h3
    rcases h4 (mul_left_cancel₀ hm h3.symm) with h5 | h5
    · rw [h5]; simp
    · rw [h5]; simp
  have h1 : AnalyticAt ℂ (fun z => t z - z) 0 := hta.sub analyticAt_id
  rcases h1.eventually_eq_zero_or_eventually_ne_zero with h2 | h2
  · refine Or.inl ?_
    filter_upwards [h2, hψt] with z h3 h4
    rw [← h4, sub_eq_zero.1 h3]
  · refine Or.inr ?_
    filter_upwards [eventually_nhdsWithin_iff.1 h2, key, hψt] with z h3 h4 h5
    rcases eq_or_ne z 0 with rfl | hz
    · rw [neg_zero, h0]
    · rw [← h5, eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 h4).resolve_left (h3 hz))]

/-- **Existence.**  At a simple critical point where `m` is not zero there is a coordinate in which
`log m` is a constant plus `k` times the square. -/
theorem exists_squareCoordinate (hk : k ≠ 0) {a : X}
    (ha : AnalyticAt ℂ (m ∘ (chartAt ℂ a).symm) (chartAt ℂ a a)) (hm : m a ≠ 0)
    (h1 : deriv (m ∘ (chartAt ℂ a).symm) (chartAt ℂ a a) = 0)
    (h2 : deriv (deriv (m ∘ (chartAt ℂ a).symm)) (chartAt ℂ a a) ≠ 0) :
    ∃ ψ : ℂ → X, ψ 0 = a ∧ ContinuousAt ψ 0 ∧ AnalyticAt ℂ (chartAt ℂ a ∘ ψ) 0 ∧
      deriv (chartAt ℂ a ∘ ψ) 0 ≠ 0 ∧ ∀ᶠ z in 𝓝 0, m (ψ z) = m a * Complex.exp (k * z ^ 2) := by
  set b := chartAt ℂ a a with hb
  set F := m ∘ (chartAt ℂ a).symm with hF
  have hFb : F b = m a := by
    rw [hF, hb, Function.comp_apply, (chartAt ℂ a).left_inv (mem_chart_source ℂ a)]
  have hFb0 : F b ≠ 0 := hFb ▸ hm
  have hdd : HasDerivAt (fun w => deriv F w / F w) (deriv (deriv F) b / F b) b := by
    refine (ha.deriv.differentiableAt.hasDerivAt.fun_div ha.differentiableAt.hasDerivAt
      hFb0).congr_deriv ?_
    rw [h1]
    field_simp
    simp
  obtain ⟨τ, hτ, hτ0, hτ1, he⟩ := exists_squareRootCoordinate (dx := fun w => deriv F w / F w)
    (a := b) (ha.deriv.fun_div ha hFb0) (by simp [h1])
      (by rw [hdd.deriv]; exact div_ne_zero h2 hFb0)
  rw [hdd.deriv] at he
  obtain ⟨κ, hκ⟩ := Complex.isSquare (deriv (deriv F) b / F b / (2 * k))
  have hκ0 : κ ≠ 0 := fun h => by
    rw [h, mul_zero, div_eq_zero_iff] at hκ
    exact hκ.elim (div_ne_zero h2 hFb0) (mul_ne_zero two_ne_zero hk)
  have hκ' : deriv (deriv F) b / F b = 2 * k * κ ^ 2 := by
    rw [sq, ← hκ, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hk)]
  -- `F = F b exp (k (κ τ)²)` near `b`
  have hexp : ∀ᶠ w in 𝓝 b, F w = F b * Complex.exp (k * (κ * τ w) ^ 2) := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      (he.and ((ha.continuousAt.eventually_ne hFb0).and
        (ha.eventually_analyticAt.and hτ.eventually_analyticAt)))
    have hder : ∀ w ∈ Metric.ball b ε,
        HasDerivAt (fun w => F w * Complex.exp (-(k * (κ * τ w) ^ 2))) 0 w := fun w hw => by
      obtain ⟨e1, e2, e3, e4⟩ := hball (Metric.mem_ball.1 hw)
      refine (e3.differentiableAt.hasDerivAt.fun_mul
        ((((e4.differentiableAt.hasDerivAt.const_mul κ).fun_pow 2).const_mul
          k).fun_neg).cexp).congr_deriv ?_
      rw [div_eq_iff e2] at e1
      rw [e1]
      push_cast
      linear_combination (τ w * deriv τ w * F w * Complex.exp (-(k * (κ * τ w) ^ 2))) * hκ'
    filter_upwards [Metric.ball_mem_nhds b hε] with w hw
    have h3 := IsOpen.is_const_of_deriv_eq_zero Metric.isOpen_ball
      (convex_ball b ε).isPreconnected
      (fun w hw => (hder w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hder w hw).deriv) hw (Metric.mem_ball_self hε)
    simp only [hτ0, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
      Complex.exp_zero, mul_one] at h3
    rw [← h3, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hs : HasDerivAt (fun w => κ * τ w) κ b := by
    simpa [hτ1] using hτ.differentiableAt.hasDerivAt.const_mul κ
  obtain ⟨φ, hφ, hφ0, hφ1, -, hr⟩ := exists_localInverse (τ := fun w => κ * τ w) (a := b)
    (analyticAt_const.mul hτ) (by rwa [hs.deriv])
  simp only [hτ0, mul_zero, hs.deriv] at hφ hφ0 hφ1 hr
  have hlim : Tendsto φ (𝓝 0) (𝓝 b) := by simpa [hφ0] using hφ.continuousAt.tendsto
  have hψ0 : (chartAt ℂ a).symm (φ 0) = a := by
    rw [hφ0, hb, (chartAt ℂ a).left_inv (mem_chart_source ℂ a)]
  have hφt : ∀ᶠ z in 𝓝 0, chartAt ℂ a ((chartAt ℂ a).symm (φ z)) = φ z :=
    (hlim.eventually_mem ((chartAt ℂ a).open_target.mem_nhds (mem_chart_target ℂ a))).mono
      fun z hz => (chartAt ℂ a).right_inv hz
  refine ⟨fun z => (chartAt ℂ a).symm (φ z), hψ0, ?_, hφ.congr (hφt.mono fun _ h => h.symm), ?_, ?_⟩
  · have h3 : ContinuousAt (chartAt ℂ a).symm (φ 0) := by
      rw [hφ0]
      exact (chartAt ℂ a).continuousAt_symm (mem_chart_target ℂ a)
    exact h3.comp hφ.continuousAt
  · rw [show deriv (chartAt ℂ a ∘ fun z => (chartAt ℂ a).symm (φ z)) 0 = deriv φ 0 from
      Filter.EventuallyEq.deriv_eq hφt, hφ1]
    exact inv_ne_zero hκ0
  · filter_upwards [hlim.eventually hexp, hr] with z h3 h4
    rw [h4, hFb] at h3
    exact h3

end FurtherTheory.SpectralCurve
