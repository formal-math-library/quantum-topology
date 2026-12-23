/-
The bilinear relation of a holomorphic form and a form with one double pole.
-/
import Canon.Lemmas.FurtherTheory.RiemannRelations.PeriodMatrix
import Canon.Lemmas.FurtherTheory.RiemannRelations.PolarForm

/-!
# Forms with a double pole

A form with one double pole on a compact Riemann surface, without residue, has along a loop the
period of a holomorphic form plus the conjugate of the period of another, which represents the
evaluation of holomorphic forms at the pole.  So Riemann's relations give its bilinear relation with
a holomorphic form, and its periods along the second loops of a canonical system when those along
the first loops vanish.

## Main definitions

* `HasDoublePole w p c`: the form `w` has the principal part `c / z ^ 2` at `p` and no other pole.

## Main results

* `sum_integralAlong_eq_of_hasDoublePole`: the bilinear relation.
* `integralAlong_eq_of_hasDoublePole`: the periods of a normalised form.
* `eq_of_hasDoublePole`: the normalised form is unique.
-/

open Set Filter StableMappingClass.Moduli RiemannSurface TopologicalRecursion Complex
open scoped Topology ContDiff Manifold ComplexConjugate Real

noncomputable section

namespace FurtherTheory.RiemannRelations

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- The form with the coefficients `w` has the principal part `c / z ^ 2` at `p`, in the preferred
chart there, and no other pole. -/
def HasDoublePole (w : X → ℂ) (p : X) (c : ℂ) : Prop :=
  (∀ q ≠ p, AnalyticAt ℂ (chartCoeff w q) (extChartAt 𝓘(ℂ) q q)) ∧
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (extChartAt 𝓘(ℂ) p p) ∧
      ∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ) p p),
        chartCoeff w p z = c / (z - extChartAt 𝓘(ℂ) p p) ^ 2 + F z

omit [RiemannSurface X] in
/-- The coefficient in the preferred chart. -/
theorem chartCoeff_eventuallyEq [IsManifold 𝓘(ℂ) ω X] (w : X → ℂ) (x : X) :
    chartCoeff w x =ᶠ[𝓝 (chartAt ℂ x x)] formOf w (chartMem x) := by
  filter_upwards [(chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x)] with z hz
  exact (formOf_eq_chartCoeff w hz).symm

/-- The pull-back of the form along a curve off the pole is continuous. -/
theorem HasDoublePole.continuous_formAlong {w : X → ℂ} {p : X} {c : ℂ} (hw : HasDoublePole w p c)
    {γ : ℝ → X} (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (hγp : ∀ t, γ t ≠ p) :
    Continuous (formAlong (formOf w) γ) :=
  RiemannRelations.continuous_formAlong (isCovariant_formOf w) (fun t =>
    (hw.1 (γ t) (hγp t)).continuousAt.congr (chartCoeff_eventuallyEq w (γ t))) hγ

/-- The value of the coefficient at a removable singularity of a form. -/
theorem analyticAt_chartCoeff_update [DecidableEq X] {w : X → ℂ} {p : X} {F : ℂ → ℂ}
    (hw : ∀ q ≠ p, AnalyticAt ℂ (chartCoeff w q) (extChartAt 𝓘(ℂ) q q))
    (hF : AnalyticAt ℂ F (extChartAt 𝓘(ℂ) p p))
    (h : ∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ) p p), chartCoeff w p z = F z) (q : X) :
    AnalyticAt ℂ (chartCoeff (Function.update w p (F (extChartAt 𝓘(ℂ) p p))) q)
      (extChartAt 𝓘(ℂ) q q) := by
  have hne : ∀ {q : X} {z : ℂ}, (chartAt ℂ q).symm z ≠ p →
      chartCoeff (Function.update w p (F (extChartAt 𝓘(ℂ) p p))) q z = chartCoeff w q z :=
    fun hz => congrArg (· * _) (Function.update_of_ne hz _ _)
  obtain rfl | hq := eq_or_ne q p
  · refine hF.congr ?_
    filter_upwards [eventually_nhdsWithin_iff.1 h,
      (chartAt ℂ q).open_target.mem_nhds (mem_chart_target ℂ q)] with z h1 h2
    by_cases hz : z = chartAt ℂ q q
    · rw [hz, ← formOf_eq_chartCoeff _ (mem_chart_target ℂ q), formOf_self,
        Function.update_self]
      rfl
    · rw [hne fun h3 => hz ((chartAt ℂ q).right_inv h2 ▸ congrArg (chartAt ℂ q) h3)]
      exact (h1 hz).symm
  · refine (hw q hq).congr ?_
    have h1 := (chartAt ℂ q).continuousAt_symm (mem_chart_target ℂ q)
    rw [ContinuousAt, (chartAt ℂ q).left_inv (mem_chart_source ℂ q)] at h1
    filter_upwards [h1.eventually (isOpen_ne.mem_nhds hq)] with z hz
    exact (hne hz).symm

/-- The difference of two forms with the same double pole is holomorphic. -/
theorem HasDoublePole.exists_sub {w w' : X → ℂ} {p : X} {c : ℂ} (hw : HasDoublePole w p c)
    (hw' : HasDoublePole w' p c) :
    ∃ η : X → ℂ, (∀ q, AnalyticAt ℂ (chartCoeff η q) (extChartAt 𝓘(ℂ) q q)) ∧
      ∀ q ≠ p, η q = w q - w' q := by
  classical
  obtain ⟨hwq, F, hF, hwF⟩ := hw
  obtain ⟨hwq', F', hF', hwF'⟩ := hw'
  refine ⟨_, analyticAt_chartCoeff_update (w := w - w') (p := p) (F := F - F')
    (fun q hq => ((hwq q hq).sub (hwq' q hq)).congr
      (Eventually.of_forall fun z => (sub_mul _ _ _).symm)) (hF.sub hF') ?_,
    fun q hq => Function.update_of_ne hq _ _⟩
  filter_upwards [hwF, hwF'] with z h1 h2
  refine (sub_mul _ _ _).trans ?_
  rw [show w _ * _ = chartCoeff w p z from rfl, show w' _ * _ = chartCoeff w' p z from rfl, h1, h2]
  exact add_sub_add_left_eq_sub _ _ _

/-- The integral of a form with a double pole which is changed by a holomorphic form. -/
theorem HasDoublePole.integralAlong_eq_add {w w' η : X → ℂ} {p : X} {c : ℂ}
    (hw : HasDoublePole w p c) (hη : ∀ q, AnalyticAt ℂ (chartCoeff η q) (extChartAt 𝓘(ℂ) q q))
    (h : ∀ q ≠ p, η q = w' q - w q) {γ : ℝ → X} (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ)
    (hγp : ∀ t, γ t ≠ p) : integralAlong w' γ = integralAlong w γ + integralAlong η γ := by
  rw [← loopIntegral_formOf, ← loopIntegral_formOf, ← loopIntegral_formOf, loopIntegral,
    loopIntegral, loopIntegral, ← intervalIntegral.integral_add
      ((hw.continuous_formAlong hγ hγp).intervalIntegrable 0 1)
      ((continuous_formAlong_of_mem (formOf_mem hη) hγ).intervalIntegrable 0 1)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h1 : ∀ u : X → ℂ, formAlong (formOf u) γ t =
      u (γ t) * deriv (fun s => chartAt ℂ (γ t) (γ s)) t := fun u =>
    congrArg (· * _) (formOf_self u _)
  simp only [h1, h _ (hγp t)]
  ring

variable [CompactSpace X]

section PolarFunction

variable {e : atlas ℂ X} {c : ℂ} {r : ℝ} {k z₀ : ℂ} {u F : X → ℂ} {τ ψ : atlas ℂ X → ℂ → ℂ}

/-- The coefficients of `∂` of a harmonic function with a simple pole. -/
theorem IsPolarFunction.formOf_eq (h : IsPolarFunction e c r k z₀ u F τ ψ) (e' : atlas ℂ X) {z : ℂ}
    (hz : z ∈ e'.1.target) (hne : e'.1.symm z ≠ e.1.symm z₀) :
    formOf (fun q => del (u + F) (chartMem q) (chartAt ℂ q q)) e' z = del (u + F) e' z := by
  rw [formOf_apply _ e' hz]
  exact (h.del_transition (chartMem (e'.1.symm z)) e' ⟨hz, mem_chart_source ℂ _⟩ hne).symm

/-- The integral of `∂` of a harmonic function with a simple pole round a loop. -/
theorem IsPolarFunction.integralAlong_eq (h : IsPolarFunction e c r k z₀ u F τ ψ) {γ : ℝ → X}
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (hγp : ∀ t, γ t ≠ e.1.symm z₀) (hγ1 : γ 1 = γ 0) :
    integralAlong (fun q => del (u + F) (chartMem q) (chartAt ℂ q q)) γ =
      conj (loopIntegral ψ γ) := by
  set d : X → ℂ := fun q => del (u + F) (chartMem q) (chartAt ℂ q q)
  have hs : ∀ q : X, (chartMem q).1.symm (chartAt ℂ q q) = q := fun q =>
    (chartAt ℂ q).left_inv (mem_chart_source ℂ q)
  have hd : ∀ t, formAlong (formOf d) γ t = formAlong (del (u + F)) γ t := fun t =>
    congrArg (· * _) (formOf_self d (γ t))
  have hv : ∀ t, HasDerivAt (fun s => (u + F) (γ s))
      (formAlong (formOf d) γ t - conj (formAlong ψ γ t)) t := fun t => by
    set e' := chartMem (γ t)
    have h1 := ((contDiffAt_chart hγ t).differentiableAt one_ne_zero).hasDerivAt
    obtain ⟨h2, h3⟩ := h.wirtingerBar_add e' (mem_chart_target ℂ (γ t)) (by rw [hs]; exact hγp t)
    have h4 := h2.hasFDerivAt.comp_hasDerivAt t h1
    rw [fderiv_apply_eq, h3] at h4
    refine (h4.congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [hd, formAlong, formAlong, map_mul, del,
        indicator_of_mem (show chartAt ℂ (γ t) (γ t) ∈ e'.1.target from mem_chart_target ℂ (γ t))]
      ring
    · filter_upwards [hγ.continuous.continuousAt.eventually
        (e'.1.open_source.mem_nhds (mem_chart_source ℂ (γ t)))] with s hs
      exact congrArg (u + F) (e'.1.left_inv hs).symm
  have hc : Continuous (formAlong (formOf d) γ) :=
    continuous_formAlong (isCovariant_formOf d) (fun t => by
      have h1 := h.analyticAt_del (chartMem (γ t)) (mem_chart_target ℂ (γ t))
        (by rw [hs]; exact hγp t)
      refine h1.continuousAt.congr ?_
      filter_upwards [(chartAt ℂ (γ t)).open_target.mem_nhds (mem_chart_target ℂ (γ t)),
        ((chartMem (γ t)).1.continuousAt_symm (mem_chart_target ℂ (γ t))).eventually
          (isOpen_ne.mem_nhds (show (chartMem (γ t)).1.symm (chartAt ℂ (γ t) (γ t)) ≠ e.1.symm z₀ by
            rw [hs]; exact hγp t))] with z h2 h3
      exact (h.formOf_eq (chartMem (γ t)) h2 h3).symm) hγ
  have hint : ∀ t, HasDerivAt (fun t => ∫ x in (0 : ℝ)..t, formAlong ψ γ x) (formAlong ψ γ t) t :=
    fun t => ((continuous_formAlong_of_mem h.mem_holomorphicOneForms hγ).integral_hasStrictDerivAt
      0 t).hasDerivAt
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ => ((hv t).add ((conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t
      (hint t))).congr_deriv (sub_add_cancel _ _)) (hc.intervalIntegrable 0 1)
  rw [← loopIntegral_formOf, loopIntegral, h1]
  simp [hγ1, loopIntegral]

/-- The coefficients of `∂` of a harmonic function with a simple pole have a double pole. -/
theorem IsPolarFunction.hasDoublePole {p : X}
    (h : IsPolarFunction (chartMem p) c r k (chartAt ℂ p p) u F τ ψ) :
    HasDoublePole (fun q => del (u + F) (chartMem q) (chartAt ℂ q q)) p k := by
  have hs : ∀ q : X, (chartMem q).1.symm (chartAt ℂ q q) = q := fun q =>
    (chartAt ℂ q).left_inv (mem_chart_source ℂ q)
  have ht := mem_chart_target ℂ p
  have hnear : ∀ᶠ z in 𝓝 (chartAt ℂ p p), z ∈ Metric.ball c (2 * r) ∧ z ∈ (chartAt ℂ p).target :=
    Eventually.and (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball
      (by linarith [Metric.pos_of_mem_ball h.mem_ball]) h.mem_ball))
      ((chartAt ℂ p).open_target.mem_nhds ht)
  refine ⟨fun q hq => ?_, del F (chartMem p), h.analyticAt_del_smooth (chartMem p) ht
    (hnear.mono fun z hz => h.form_eq_zero_of_mem z hz.1), ?_⟩
  · have hq' : (chartMem q).1.symm (chartAt ℂ q q) ≠ (chartMem p).1.symm (chartAt ℂ p p) := by
      rwa [hs, hs]
    refine (h.analyticAt_del (chartMem q) (mem_chart_target ℂ q) hq').congr ?_
    filter_upwards [chartCoeff_eventuallyEq _ q, (chartAt ℂ q).open_target.mem_nhds
      (mem_chart_target ℂ q), ((chartMem q).1.continuousAt_symm (mem_chart_target ℂ q)).eventually
        (isOpen_ne.mem_nhds hq')] with z h1 h2 h3
    exact ((h1.trans (h.formOf_eq (chartMem q) h2 h3))).symm
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (chartCoeff_eventuallyEq _ p), self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds hnear] with z h1 (h2 : z ≠ chartAt ℂ p p) h3
    rw [h1, h.formOf_eq (chartMem p) h3.2 fun h4 => h2 ((chartMem p).1.symm.injOn h3.2 ht h4),
      h.del_eq h3.1 h2]
    rfl

end PolarFunction

/-- The periods of a form with a double pole: those of a holomorphic form and of the conjugate of
another, which represents the evaluation of holomorphic forms at the pole. -/
theorem HasDoublePole.exists_periods {w : X → ℂ} {p : X} {c : ℂ} (hw : HasDoublePole w p c) :
    ∃ η ∈ holomorphicOneForms X, ∃ ψ ∈ holomorphicOneForms X,
      (∀ θ ∈ holomorphicOneForms X, formPairing (fun e z => conj (ψ e z)) θ =
        -(π * c * θ (chartMem p) (chartAt ℂ p p))) ∧
      ∀ γ : ℝ → X, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ → (∀ t, γ t ≠ p) → γ 1 = γ 0 →
        integralAlong w γ = loopIntegral η γ + conj (loopIntegral ψ γ) := by
  obtain ⟨r, u, F, τ, ψ, h, -⟩ :=
    exists_isPolarFunction_of_mem_nhds (chartMem p) (mem_chart_target ℂ p) c univ_mem
  have hd := h.hasDoublePole
  obtain ⟨η, hη, hηw⟩ := hw.exists_sub hd
  refine ⟨_, formOf_mem hη, ψ, h.mem_holomorphicOneForms, fun θ hθ => h.formPairing_conj_eq hθ,
    fun γ hγ hγp hγ1 => ?_⟩
  have hs : (chartMem p).1.symm (chartAt ℂ p p) = p := (chartAt ℂ p).left_inv (mem_chart_source ℂ p)
  rw [hd.integralAlong_eq_add hη hηw hγ hγp, h.integralAlong_eq hγ (by rwa [hs]) hγ1,
    loopIntegral_formOf, add_comm]

variable [ConnectedSpace X] {g : ℕ} {A B : Fin g → ℝ → X} {w : X → ℂ} {p : X} {c : ℂ}

/-- **The bilinear relation** of a holomorphic form and a form with one double pole. -/
theorem sum_integralAlong_eq_of_hasDoublePole
    (hg : Module.finrank ℂ (holomorphicOneForms X) = g) (h : IsCanonicalLoopSystem A B)
    (hw : HasDoublePole w p c) (hA : ∀ i t, A i t ≠ p) (hB : ∀ i t, B i t ≠ p) {ξ : X → ℂ}
    (hξ : ∀ q, AnalyticAt ℂ (chartCoeff ξ q) (extChartAt 𝓘(ℂ) q q)) :
    ∑ i, (integralAlong ξ (A i) * integralAlong w (B i) -
      integralAlong ξ (B i) * integralAlong w (A i)) = 2 * π * I * c * ξ p := by
  obtain ⟨η, hη, ψ, hψ, hψθ, hper⟩ := hw.exists_periods
  have hθ := formOf_mem hξ
  have h1 := (riemann_bilinear hg h hθ hη).1
  have h2 := congrArg conj (riemann_bilinear hg h hθ hψ).2
  have h3 := conj_hermitianProduct ⟨_, hθ⟩ ⟨ψ, hψ⟩
  rw [hermitianProduct_apply, hermitianProduct_apply, hψθ _ hθ, formOf_self] at h3
  have hper1 : ∀ {γ : ℝ → X}, Function.Periodic γ 1 → γ 1 = γ 0 := fun h => by simpa using h 0
  rw [map_mul, h3] at h2
  simp only [loopIntegral_formOf] at h1 h2
  simp only [fun i => hper (A i) (h.isSimpleLoop_A i).contMDiff (hA i)
    (hper1 (h.isSimpleLoop_A i).periodic), fun i => hper (B i) (h.isSimpleLoop_B i).contMDiff (hB i)
    (hper1 (h.isSimpleLoop_B i).periodic)]
  have h4 : 2 * π * I * c * ξ p = 0 + conj (2 * I) * -(π * c * ξ p) := by
    rw [map_mul, conj_I, map_ofNat]
    ring
  rw [h4, ← h1, ← h2, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_sub, map_mul, conj_conj]
  ring

/-- The periods along the second loops of a form with a double pole without periods along the first
loops. -/
theorem integralAlong_eq_of_hasDoublePole
    (hg : Module.finrank ℂ (holomorphicOneForms X) = g) (h : IsCanonicalLoopSystem A B)
    (hw : HasDoublePole w p c) (hA : ∀ i t, A i t ≠ p) (hB : ∀ i t, B i t ≠ p)
    (hwA : ∀ i, integralAlong w (A i) = 0) {j : Fin g} {ξ : X → ℂ}
    (hξ : ∀ q, AnalyticAt ℂ (chartCoeff ξ q) (extChartAt 𝓘(ℂ) q q))
    (hξA : ∀ i, integralAlong ξ (A i) = if j = i then 1 else 0) :
    integralAlong w (B j) = 2 * π * I * c * ξ p := by
  rw [← sum_integralAlong_eq_of_hasDoublePole hg h hw hA hB hξ]
  simp [hwA, hξA]

/-- A form with a given double pole is determined by its periods along the first loops. -/
theorem eq_of_hasDoublePole (hg : Module.finrank ℂ (holomorphicOneForms X) = g)
    (h : IsCanonicalLoopSystem A B) (hw : HasDoublePole w p c) {w' : X → ℂ}
    (hw' : HasDoublePole w' p c) (hA : ∀ i t, A i t ≠ p)
    (hwA : ∀ i, integralAlong w (A i) = integralAlong w' (A i)) {q : X} (hq : q ≠ p) :
    w q = w' q := by
  obtain ⟨η, hη, hηw⟩ := hw.exists_sub hw'
  have h2 : η = 0 := eq_of_integralAlong_eq hg h hη
    (fun q => (analyticAt_const (v := (0 : ℂ))).congr (Eventually.of_forall fun z =>
      (zero_mul _).symm)) fun i => by
    have h3 := hw'.integralAlong_eq_add hη hηw (h.isSimpleLoop_A i).contMDiff (hA i)
    rw [hwA i, left_eq_add] at h3
    rw [h3]
    simp [integralAlong]
  have h3 := hηw q hq
  rw [h2] at h3
  exact (sub_eq_zero.1 h3.symm)

end FurtherTheory.RiemannRelations
