/-
The holomorphic part of the differential of a harmonic function with a simple pole.
-/
import Canon.Lemmas.FurtherTheory.RiemannRelations.PolarFunction

/-!
# Forms with a double pole

The form `∂v` of a harmonic function `v` with a simple pole is holomorphic off the pole, and has a
double pole there.

## Main results

* `analyticAt_wirtinger`: `∂` of a harmonic function is holomorphic.
* `IsPolarFunction.analyticAt_del`, `IsPolarFunction.del_eq`: the form off the pole and near it.
-/

open Set Filter Metric StableMappingClass.Moduli RiemannSurface Complex
open scoped Topology ContDiff Manifold ComplexConjugate Real

noncomputable section

namespace FurtherTheory.RiemannRelations

/-- If `∂̄g` is minus the conjugate of a holomorphic function then `∂g` is holomorphic. -/
theorem analyticAt_wirtinger {g θ : ℂ → ℂ} {z₀ : ℂ} (hθ : AnalyticAt ℂ θ z₀)
    (hg : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ g z ∧ wirtingerBar g z = -conj (θ z)) :
    AnalyticAt ℂ (wirtinger g) z₀ := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hθ.eventually_analyticAt
  obtain ⟨Q, hQ⟩ := (DifferentiableOn.isExactOn_ball (f := θ) (c := z₀) (r := r)
    fun z hz => (hball z hz).differentiableAt.differentiableWithinAt)
  have h : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ (fun w => g w + conj (Q w)) z ∧
      deriv (fun w => g w + conj (Q w)) z = wirtinger g z := by
    filter_upwards [hg, Metric.ball_mem_nhds z₀ hr] with z h1 h2
    have h3 := (hQ z h2).differentiableAt
    have h4 : DifferentiableAt ℝ (fun w => conj (Q w)) z :=
      conjCLE.differentiableAt.comp z (h3.restrictScalars ℝ)
    have h5 := wirtinger_conj (h3.restrictScalars ℝ)
    rw [(wirtinger_of_differentiableAt h3).1, (wirtinger_of_differentiableAt h3).2, map_zero,
      (hQ z h2).deriv] at h5
    have h6 := wirtinger_add h1.1 h4
    rw [h5.1, h5.2, h1.2, add_zero, neg_add_cancel] at h6
    have h7 := differentiableAt_of_wirtingerBar_eq_zero (h1.1.add h4) h6.2
    exact ⟨h7, (wirtinger_of_differentiableAt h7).1.symm.trans h6.1⟩
  refine ((analyticAt_iff_eventually_differentiableAt.2 (h.mono fun _ h => h.1)).deriv).congr ?_
  exact h.mono fun _ h => h.2

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  {e : atlas ℂ X} {c : ℂ} {r : ℝ} {k z₀ : ℂ} {u F : X → ℂ} {τ ψ : atlas ℂ X → ℂ → ℂ}

/-- Off the pole the function is harmonic. -/
theorem IsPolarFunction.wirtingerBar_add (h : IsPolarFunction e c r k z₀ u F τ ψ) (e' : atlas ℂ X)
    {z : ℂ} (hz : z ∈ e'.1.target) (hne : e'.1.symm z ≠ e.1.symm z₀) :
    DifferentiableAt ℝ ((u + F) ∘ e'.1.symm) z ∧
      wirtingerBar ((u + F) ∘ e'.1.symm) z = -conj (ψ e' z) := by
  obtain ⟨h1, h2⟩ := h.wirtingerBar_eq e' z hz hne
  have h3 := h.smooth.differentiableAt e' hz
  refine ⟨h1.add h3, (wirtinger_add h1 h3).2.trans ?_⟩
  have h4 := congrFun (congrFun h.dbar_eq e') z
  rw [dbar, indicator_of_mem hz] at h4
  rw [h2, h4]
  simp

/-- Off the pole `∂` of the function is holomorphic. -/
theorem IsPolarFunction.analyticAt_del (h : IsPolarFunction e c r k z₀ u F τ ψ) (e' : atlas ℂ X)
    {z : ℂ} (hz : z ∈ e'.1.target) (hne : e'.1.symm z ≠ e.1.symm z₀) :
    AnalyticAt ℂ (del (u + F) e') z := by
  have h1 := e'.1.open_target.mem_nhds hz
  refine (analyticAt_wirtinger (g := (u + F) ∘ e'.1.symm)
    ((h.mem_holomorphicOneForms e' e').1.analyticAt h1) ?_).congr ?_
  · filter_upwards [h1, (e'.1.continuousAt_symm hz).eventually (isOpen_ne.mem_nhds hne)]
      with w h2 h3
    exact h.wirtingerBar_add e' h2 h3
  · filter_upwards [h1] with w h2
    exact (indicator_of_mem h2 _).symm

/-- Off the pole `∂` of the function is read in another chart. -/
theorem IsPolarFunction.del_transition (h : IsPolarFunction e c r k z₀ u F τ ψ) (e₁ e₂ : atlas ℂ X)
    {z : ℂ} (hz : z ∈ (e₂.1.symm.trans e₁.1).source) (hne : e₂.1.symm z ≠ e.1.symm z₀) :
    del (u + F) e₂ z =
      del (u + F) e₁ ((e₂.1.symm.trans e₁.1) z) * deriv (e₂.1.symm.trans e₁.1) z := by
  set T := e₂.1.symm.trans e₁.1
  have hz' : z ∈ e₂.1.target ∧ e₂.1.symm z ∈ e₁.1.source := by
    simpa [T, OpenPartialHomeomorph.trans_source] using hz
  have hT : T z ∈ e₁.1.target := e₁.1.map_source hz'.2
  have h1 := (h.wirtingerBar_add e₁ hT (by rwa [symm_transition e₁ e₂ hz])).1
  have h2 : (u + F) ∘ e₂.1.symm =ᶠ[𝓝 z] ((u + F) ∘ e₁.1.symm) ∘ T := by
    filter_upwards [T.open_source.mem_nhds hz] with y hy
    exact congrArg (u + F) (symm_transition e₁ e₂ hy).symm
  rw [del, del, indicator_of_mem hz'.1, indicator_of_mem hT, (wirtinger_congr h2).1,
    (wirtinger_comp_holomorphic h1 (differentiableAt_transition e₁ e₂ hz)).1]

/-- Where `∂̄` of the cut-off pole vanishes, `∂` of the smooth part is holomorphic. -/
theorem IsPolarFunction.analyticAt_del_smooth (h : IsPolarFunction e c r k z₀ u F τ ψ)
    (e' : atlas ℂ X) {z : ℂ} (hz : z ∈ e'.1.target) (hτ : ∀ᶠ w in 𝓝 z, τ e' w = 0) :
    AnalyticAt ℂ (del F e') z := by
  have h1 := e'.1.open_target.mem_nhds hz
  refine (analyticAt_wirtinger (g := F ∘ e'.1.symm)
    ((h.mem_holomorphicOneForms e' e').1.analyticAt h1) ?_).congr ?_
  · filter_upwards [h1, hτ] with w h2 h3
    have h4 := congrFun (congrFun h.dbar_eq e') w
    rw [dbar, indicator_of_mem h2] at h4
    refine ⟨h.smooth.differentiableAt e' h2, h4.trans ?_⟩
    simp [h3]
  · filter_upwards [h1] with w h2
    exact (indicator_of_mem h2 _).symm

/-- Near the pole `∂` of the function has a double pole. -/
theorem IsPolarFunction.del_eq (h : IsPolarFunction e c r k z₀ u F τ ψ) {z : ℂ}
    (hz : z ∈ ball c (2 * r)) (hne : z ≠ z₀) :
    del (u + F) e z = k / (z - z₀) ^ 2 + del F e z := by
  have hr : 0 < r := pos_of_mem_ball h.mem_ball
  have hzt : z ∈ e.1.target := h.ball_subset (ball_subset_ball (by linarith) hz)
  have h1 : HasDerivAt (fun y => -k / (y - z₀)) (k / (z - z₀) ^ 2) z := by
    refine ((hasDerivAt_const z (-k)).div ((hasDerivAt_id z).sub_const _)
      (sub_ne_zero.2 hne)).congr_deriv ?_
    simp
  have h2 : (u + F) ∘ e.1.symm =ᶠ[𝓝 z] fun y => -k / (y - z₀) + (F ∘ e.1.symm) y := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    exact congrArg (· + _) (h.eq_pole y hy)
  rw [del, del, indicator_of_mem hzt, indicator_of_mem hzt, (wirtinger_congr h2).1,
    (wirtinger_add (h1.differentiableAt.restrictScalars ℝ) (h.smooth.differentiableAt e hzt)).1,
    (wirtinger_of_differentiableAt h1.differentiableAt).1, h1.deriv]

/-- Off the larger disc the cut-off pole vanishes. -/
theorem IsPolarFunction.del_eq_of_notMem (h : IsPolarFunction e c r k z₀ u F τ ψ) (e' : atlas ℂ X)
    {z : ℂ} (hz : z ∈ e'.1.target) (hne : e'.1.symm z ∉ e.1.symm '' closedBall c (3 * r)) :
    del (u + F) e' =ᶠ[𝓝 z] del F e' := by
  have hr : 0 < r := pos_of_mem_ball h.mem_ball
  have hK : IsClosed (e.1.symm '' closedBall c (3 * r)) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (e.1.continuousOn_symm.mono
      ((closedBall_subset_ball (by linarith)).trans h.ball_subset))).isClosed
  filter_upwards [eventually_eventually_nhds.2 ((e'.1.continuousAt_symm hz).eventually
    (hK.isOpen_compl.mem_nhds hne)), e'.1.open_target.mem_nhds hz] with w h1 h2
  have h3 : (u + F) ∘ e'.1.symm =ᶠ[𝓝 w] F ∘ e'.1.symm := by
    filter_upwards [h1] with y hy
    simp [h.eq_zero _ hy]
  rw [del, del, indicator_of_mem h2, indicator_of_mem h2, (wirtinger_congr h3).1]

/-- The form `ψ` represents the evaluation of holomorphic forms at the pole. -/
theorem IsPolarFunction.formPairing_conj_eq (h : IsPolarFunction e c r k z₀ u F τ ψ)
    {θ : atlas ℂ X → ℂ → ℂ} (hθ : θ ∈ holomorphicOneForms X) :
    formPairing (fun e z => conj (ψ e z)) θ = -(π * k * θ e z₀) := by
  have h1 := formPairing_dbar_eq_zero h.smooth hθ
  have h2 := conjForm_mem h.mem_holomorphicOneForms
  rw [h.dbar_eq, formPairing_neg_left (add_mem h.mem_zeroOneForms h2) hθ,
    formPairing_add_left h.mem_zeroOneForms h2 hθ, h.formPairing_eq θ
      (fun e => (hθ e e).1.continuousOn) (fun e e' => (hθ e e').2.2)
      ((hθ e e).1.mono h.ball_subset), neg_eq_zero] at h1
  exact eq_neg_of_add_eq_zero_right h1

end FurtherTheory.RiemannRelations
