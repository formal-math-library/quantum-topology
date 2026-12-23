/-
Coordinates at the ramification points of a spectral curve of genus one.
-/
import Canon.Lemmas.FurtherTheory.GenusOne.Curves
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv
import Canon.Lemmas.StatementNotions.EynardOrantin.Chart
import Canon.Lemmas.TopologicalRecursion.DeckInvolution

/-!
# Coordinates at a ramification point in genus one

On a quotient of the plane there is a coordinate at each ramification point, an analytic function
with values in the plane, in which `du` is a multiple of `z dz`.  Its image under the involution of
the curve is such a coordinate at the image of the point, with the opposite multiple.

## Main results

* `FurtherTheory.GenusOne.exists_coordinate`: the coordinate.
* `FurtherTheory.GenusOne.exists_lift`: its image.
* `FurtherTheory.GenusOne.eventually_du_eq_neg`: the involution changes the sign of `du`.
-/

noncomputable section

open Filter Set Function TopologicalRecursion StableMappingClass.Moduli
open scoped Topology Manifold ContDiff

namespace FurtherTheory.GenusOne

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {τ : ℂ} {p : ℂ → X}
  {φ ψ : ℂ → ℂ}

/-- A coordinate of the plane is one of the surface. -/
theorem exists_leftInverse (h : IsTorusMap τ p) (hφ : AnalyticAt ℂ φ 0) (h0 : deriv φ 0 ≠ 0) :
    ∃ F : X → ℂ, ∀ᶠ u in 𝓝 0, F (p (φ u)) = u := by
  obtain ⟨P, hP, hPp, -⟩ := h.exists_localInverse (φ 0)
  obtain ⟨f, -, -, -, hf, -⟩ := exists_localInverse hφ h0
  refine ⟨f ∘ P.symm, ?_⟩
  filter_upwards [hf, hφ.continuousAt.preimage_mem_nhds (P.open_source.mem_nhds hP)] with u hu hu'
  rw [← hPp, comp_apply, P.left_inv hu', hu]

/-- The image of a coordinate under an injective holomorphic map. -/
theorem exists_lift (h : IsTorusMap τ p) {σ : X → X} (hσ : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω σ)
    (hi : Injective σ) (hφ : AnalyticAt ℂ φ 0) (h0 : deriv φ 0 ≠ 0) :
    ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ deriv ψ 0 ≠ 0 ∧ ∀ᶠ u in 𝓝 0, p (ψ u) = σ (p (φ u)) := by
  obtain ⟨z, hz⟩ := h.surjective (σ (p (φ 0)))
  obtain ⟨P, hP, hPp, hPd⟩ := h.exists_localInverse z
  obtain ⟨F, hF⟩ := exists_leftInverse h hφ h0
  have hc : ContinuousAt (fun u => σ (p (φ u))) 0 :=
    (hσ.continuous.comp h.mdifferentiable.continuous).continuousAt.comp hφ.continuousAt
  have ht : ∀ᶠ u in 𝓝 0, σ (p (φ u)) ∈ P.target :=
    hc.preimage_mem_nhds (P.open_target.mem_nhds (by rw [← hz, ← hPp]; exact P.map_source hP))
  have hp : ∀ᶠ u in 𝓝 0, p (P.symm (σ (p (φ u)))) = σ (p (φ u)) := ht.mono fun u hu =>
    (congrFun hPp _).symm.trans (P.right_inv hu)
  have hd : ∀ᶠ u in 𝓝 0, DifferentiableAt ℂ (fun u => P.symm (σ (p (φ u)))) u := by
    filter_upwards [ht, hφ.eventually_analyticAt] with u hu hφu
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (σ ∘ p ∘ φ) u :=
      (hσ.mdifferentiable (by simp) _).comp u ((h.mdifferentiable _).comp u
        hφu.differentiableAt.mdifferentiableAt)
    exact mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp u
      ((hPd _ hu).mdifferentiableAt (P.open_target.mem_nhds hu)) h1)
  obtain ⟨U, hU, hUo, hU0⟩ := eventually_nhds_iff.1 (hp.and (hd.and hF))
  refine ⟨_, Complex.analyticAt_iff_eventually_differentiableAt.2 hd,
    deriv_ne_zero_of_injOn hUo (fun u hu => (hU u hu).2.1.differentiableWithinAt)
      (fun u hu v hv huv => ?_) hU0, hp⟩
  rw [← (hU u hu).2.2, ← (hU v hv).2.2]
  refine congrArg F (hi ?_)
  rw [← (hU u hu).1, ← (hU v hv).1]
  exact congrArg p huv

/-- The form `df / f` in a coordinate. -/
theorem eventually_dlog_mul_speed (h : IsTorusMap τ p) (hφ : AnalyticAt ℂ φ 0)
    (h0 : deriv φ 0 ≠ 0) {f : X → ℂ} (hf : MeromorphicAt
      (f ∘ (extChartAt 𝓘(ℂ) (p (φ 0))).symm) (extChartAt 𝓘(ℂ) (p (φ 0)) (p (φ 0)))) :
    ∀ᶠ u in 𝓝[≠] 0, dlog f (p (φ u)) * speed p (φ u) * deriv φ u =
        logDeriv (fun u => f (p (φ u))) u ∧ DifferentiableAt ℂ (fun u => f (p (φ u))) u := by
  set e := chartAt ℂ (p (φ 0))
  have hc : AnalyticAt ℂ (e ∘ p) (φ 0) := analyticAt_chart_comp h (φ 0)
  have hd : HasDerivAt (e ∘ p ∘ φ) (speed p (φ 0) * deriv φ 0) 0 :=
    hc.differentiableAt.hasDerivAt.comp 0 hφ.differentiableAt.hasDerivAt
  have hs : ∀ᶠ u in 𝓝 0, p (φ u) ∈ e.source :=
    (h.mdifferentiable.continuous.continuousAt.comp hφ.continuousAt).preimage_mem_nhds
      (e.open_source.mem_nhds (mem_chart_source ℂ _))
  filter_upwards [(hd.tendsto_nhdsNE (mul_ne_zero (speed_ne_zero h _) h0)).eventually
      hf.eventually_analyticAt, mem_nhdsWithin_of_mem_nhds hs.eventually_nhds,
    mem_nhdsWithin_of_mem_nhds hφ.eventually_analyticAt,
    mem_nhdsWithin_of_mem_nhds (hφ.continuousAt.eventually hc.eventually_analyticAt),
    mem_nhdsWithin_of_mem_nhds (hφ.continuousAt.eventually
      (eventually_mul_speed_eq h (dlog f) (φ 0)))] with u h1 h2 h3 h4 h5
  have h6 : (fun u => f (p (φ u))) =ᶠ[𝓝 u] (f ∘ e.symm) ∘ (e ∘ p ∘ φ) := h2.mono fun v hv => by
    simp only [comp_apply, e.left_inv hv]
  have h7 : HasDerivAt (e ∘ p ∘ φ) (deriv (e ∘ p) (φ u) * deriv φ u) u :=
    h4.differentiableAt.hasDerivAt.comp u h3.differentiableAt.hasDerivAt
  have h8 : DifferentiableAt ℂ (f ∘ e.symm) ((e ∘ p ∘ φ) u) := h1.differentiableAt
  refine ⟨?_, (h8.comp u h7.differentiableAt).congr_of_eventuallyEq h6⟩
  rw [h5, (logDeriv_congr_nhds h6).self_of_nhds, logDeriv_comp h8 h7.differentiableAt, h7.deriv,
    chartCoeff_dlog f (show e (p (φ u)) ∈ (extChartAt 𝓘(ℂ) (p (φ 0))).target from ?_), mul_assoc]
  · rfl
  · rw [extChartAt_target]
    exact ⟨e.map_source h2.self_of_nhds, mem_range_self _⟩

variable [CompactSpace X] [ConnectedSpace X] {x ℓ : X → ℂ} {g : ℕ} {A B : Fin g → ℝ → X}
  (S : EynardOrantin.SpectralCurve x ℓ A B)

/-- At a ramification point there is a coordinate in which `du` is a multiple of `z dz`. -/
theorem exists_coordinate (h : IsTorusMap τ p) {a : X} (ha : a ∈ S.ramification) :
    ∃ (φ : ℂ → ℂ) (d : ℂ), AnalyticAt ℂ φ 0 ∧ deriv φ 0 ≠ 0 ∧ p (φ 0) = a ∧ d ≠ 0 ∧
      ∀ᶠ u in 𝓝 0, S.du (p (φ u)) * speed p (φ u) * deriv φ u = d * u := by
  obtain ⟨z, rfl⟩ := h.surjective a
  obtain ⟨-, -, -, -, h1, h2, h3⟩ := S.isDeckInvolution_conj _ ha
  obtain ⟨t, ht, ht0, ht1, he⟩ := exists_squareRootCoordinate h1 h2 h3
  set e := chartAt ℂ (p z)
  have hc : AnalyticAt ℂ (e ∘ p) z := analyticAt_chart_comp h z
  have hT : AnalyticAt ℂ (t ∘ (e ∘ p)) z := AnalyticAt.comp (g := t) (f := e ∘ p) ht hc
  have hd : HasDerivAt (t ∘ (e ∘ p)) (1 * speed p z) z :=
    (ht1 ▸ ht.differentiableAt.hasDerivAt).comp z hc.differentiableAt.hasDerivAt
  obtain ⟨φ, hφ, hφ0, hφ1, -, hr⟩ := exists_localInverse hT (by
    rw [hd.deriv, one_mul]
    exact speed_ne_zero h z)
  have hz : (t ∘ (e ∘ p)) z = 0 := ht0
  rw [hz] at hφ hφ0 hφ1 hr
  refine ⟨φ, _, hφ, ?_, congrArg p hφ0, h3, ?_⟩
  · rw [hφ1, hd.deriv, one_mul]
    exact inv_ne_zero (speed_ne_zero h z)
  have hlim : Tendsto φ (𝓝 0) (𝓝 z) := by
    have := hφ.continuousAt.tendsto
    rwa [hφ0] at this
  filter_upwards [hr.eventually_nhds, hφ.eventually_analyticAt,
    hlim.eventually hc.eventually_analyticAt, hlim.eventually (eventually_mul_speed_eq h S.du z),
    hlim.eventually (hc.continuousAt.eventually he),
    hlim.eventually (hc.continuousAt.eventually ht.eventually_analyticAt)]
    with u h4 h5 h6 h7 h8 h9
  have h10 : HasDerivAt (fun u => t ((e ∘ p) (φ u)))
      (deriv t ((e ∘ p) (φ u)) * (deriv (e ∘ p) (φ u) * deriv φ u)) u :=
    h9.differentiableAt.hasDerivAt.comp u
      (h6.differentiableAt.hasDerivAt.comp u h5.differentiableAt.hasDerivAt)
  have h11 := h10.unique ((hasDerivAt_id u).congr_of_eventuallyEq h4)
  have h12 : t ((e ∘ p) (φ u)) = u := h4.self_of_nhds
  have h13 : chartCoeff S.du (p z) ((e ∘ p) (φ u)) = _ := h8
  rw [h7, show e (p (φ u)) = (e ∘ p) (φ u) from rfl, h13, h12]
  linear_combination _ * u * h11

/-- The involution changes the sign of `du`. -/
theorem eventually_du_eq_neg (h : IsTorusMap τ p) {σ : X → X} (hσ : IsInversion x ℓ σ)
    (hφ : AnalyticAt ℂ φ 0) (hφ0 : deriv φ 0 ≠ 0) (hψ : AnalyticAt ℂ ψ 0) (hψ0 : deriv ψ 0 ≠ 0)
    (he : ∀ᶠ u in 𝓝 0, p (ψ u) = σ (p (φ u))) :
    ∀ᶠ u in 𝓝[≠] 0, S.du (p (ψ u)) * speed p (ψ u) * deriv ψ u =
      -(S.du (p (φ u)) * speed p (φ u) * deriv φ u) := by
  filter_upwards [eventually_dlog_mul_speed h hφ hφ0 (S.meromorphic _).1,
    eventually_dlog_mul_speed h hψ hψ0 (S.meromorphic _).1,
    mem_nhdsWithin_of_mem_nhds he.eventually_nhds] with u h1 h2 h3
  have h4 : (fun u => x (p (ψ u))) =ᶠ[𝓝 u] fun u => x (p (φ u)) ^ (-1 : ℤ) := h3.mono fun v hv => by
    simp only [hv, hσ.map_x, zpow_neg_one]
  have h5 := h2.1
  rw [(logDeriv_congr_nhds h4).self_of_nhds, logDeriv_fun_zpow h1.2, ← h1.1] at h5
  simp only [EynardOrantin.SpectralCurve.du]
  push_cast at h5
  linear_combination h5 / 2

end FurtherTheory.GenusOne

end
