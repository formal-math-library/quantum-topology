/-
The mean along a disc is continuous in the disc.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.ModuliQuotient
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Smooth

/-!
# Continuity of means

Conditions on the mean that are defined at a disc are defined at the nearby discs, and there the
mean is continuous, since the discs near a disc are uniformly near on compact parts of the strip.
The value of a form at one point of the strip is the derivative of a mean.

## Main definitions and results

* `SeidelSmith.MeanCondition.neg`: the conditions with the opposite values.
* `SeidelSmith.MeanCondition.continuousAt_value`: the mean is continuous in the disc.
* `SeidelSmith.MeanCondition.exists_slope_eq_apply`: a mean at one point.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric MeasureTheory FloerAnalysis

noncomputable section

namespace SeidelSmith.MeanCondition

variable {d k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  (h : MeanCondition d X k) {w : C(closedBall (0 : ℂ) 1, X)}

/-- The conditions with the opposite values. -/
def neg : MeanCondition d X k :=
  { h with coeff := fun q => -h.coeff q, continuous_coeff := h.continuous_coeff.neg }

/-- The mean of the opposite conditions. -/
theorem value_neg (u : ℝ × ℝ → X) : h.neg.value u = -h.value u :=
  integral_neg _

/-- The derivative of the mean of the opposite conditions. -/
theorem slope_neg (u : ℝ × ℝ → X) (v : ℝ × ℝ → Fin d → ℂ) :
    h.neg.slope u v = -h.slope u v :=
  integral_neg _

variable {h}

omit [ChartedSpace (Fin d → ℂ) X] in
/-- The value of a disc at a point of the strip is continuous in both. -/
theorem exists_continuous_eq_stripForm : ∃ f : C(closedBall (0 : ℂ) 1, X) × (ℝ × ℝ) → X,
    Continuous f ∧ ∀ u, ∀ q ∈ HeegaardFloer.strip, f (u, q) = stripForm u q := by
  let π : C(closedBall (0 : ℂ) 1, X) × (ℝ × ℝ) → Icc (0 : ℝ) 1 × ℝ :=
    fun a => (projIcc 0 1 zero_le_one a.2.1, a.2.2)
  have hπ : Continuous π := (continuous_projIcc.comp (by fun_prop)).prodMk (by fun_prop)
  refine ⟨fun a => a.1 (GLUB.stripPointIn (π a).1 (π a).2),
    continuous_eval.comp (continuous_fst.prodMk (GLUB.continuous_stripPointIn.comp hπ)),
    fun u q hq => (GLUB.apply_stripPointIn u _ q.2).trans ?_⟩
  simp only [π, projIcc_of_mem zero_le_one hq.1]

/-- Conditions that are defined at a disc are defined at the discs nearby. -/
theorem eventually_isDefinedAt (hw : h.IsDefinedAt (stripForm w)) :
    ∀ᶠ u in 𝓝 w, h.IsDefinedAt (stripForm u) := by
  obtain ⟨f, hf, hfu⟩ := exists_continuous_eq_stripForm (X := X)
  have hg : Continuous fun a : C(closedBall (0 : ℂ) 1, X) × (ℝ × ℝ) => (a.2, f a) :=
    continuous_snd.prodMk hf
  filter_upwards [h.isCompact_support.eventually_forall_of_forall_eventually (x₀ := w)
    (P := fun u q => (q, f (u, q)) ∈ h.source) fun q hq =>
      hg.continuousAt.eventually_mem (h.isOpen_source.mem_nhds (by
        rw [hfu w q (h.support_subset_strip hq)]
        exact hw q hq))] with u hu q hq
  have := hu q hq
  rwa [hfu u q (h.support_subset_strip hq)] at this

/-- The function of which the mean is taken is integrable. -/
theorem integrable_value (hw : h.IsDefinedAt (stripForm w)) :
    Integrable (fun q => h.coeff q (h.toFun (q, stripForm w q))) h.weight := by
  have : IsFiniteMeasure h.weight := ⟨h.weight_univ_lt_top⟩
  have h1 := ContinuousOn.integrableOn_compact (μ := h.weight) h.isCompact_support
    (h.continuous_coeff.continuousOn.clm_apply (h.contMDiffOn_toFun.continuousOn.comp
      (continuousOn_id.prodMk ((StripDisc.continuousOn_stripForm w).mono h.support_subset_strip))
        hw))
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem h.ae_mem_support] at h1

/-- **The mean is continuous** in the disc. -/
theorem continuousAt_value (hw : h.IsDefinedAt (stripForm w)) :
    ContinuousAt (fun u : C(closedBall (0 : ℂ) 1, X) => h.value (stripForm u)) w := by
  have : IsFiniteMeasure h.weight := ⟨h.weight_univ_lt_top⟩
  obtain ⟨f, hf, hfu⟩ := exists_continuous_eq_stripForm (X := X)
  let g : C(closedBall (0 : ℂ) 1, X) × (ℝ × ℝ) → Fin k → ℝ :=
    fun a => h.coeff a.2 (h.toFun (a.2, f a))
  have hg : ∀ q ∈ h.support, ContinuousAt g (w, q) := fun q hq =>
    (h.continuous_coeff.comp continuous_snd).continuousAt.clm_apply
      (ContinuousAt.comp (f := fun a : C(closedBall (0 : ℂ) 1, X) × (ℝ × ℝ) => (a.2, f a))
        (h.contMDiffOn_toFun.continuousOn.continuousAt (h.isOpen_source.mem_nhds (by
          rw [hfu w q (h.support_subset_strip hq)]
          exact hw q hq))) (continuous_snd.prodMk hf).continuousAt)
  refine Metric.continuousAt_iff'.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, δ * h.weight.real univ < ε := by
    refine ⟨ε / (h.weight.real univ + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hg' : ∀ q ∈ h.support, ContinuousAt (fun a => g (w, a.2)) (w, q) := fun q hq =>
    ContinuousAt.comp (x := (w, q)) (f := fun a : C(closedBall (0 : ℂ) 1, X) × (ℝ × ℝ) =>
      (w, a.2)) (hg q hq) (continuous_const.prodMk continuous_snd).continuousAt
  have hnear : ∀ᶠ u in 𝓝 w, ∀ q ∈ h.support, ‖g (u, q) - g (w, q)‖ < δ :=
    h.isCompact_support.eventually_forall_of_forall_eventually fun q hq =>
      ((hg q hq).sub (hg' q hq)).norm.eventually_lt continuousAt_const (by simpa using hδ)
  filter_upwards [eventually_isDefinedAt hw, hnear] with u hu hle
  rw [dist_eq_norm, value, value, ← integral_sub (integrable_value hu) (integrable_value hw)]
  refine (norm_integral_le_of_norm_le_const (C := δ)
    (h.ae_mem_support.mono fun q hq => ?_)).trans_lt hδε
  have := (hle q hq).le
  simpa only [g, hfu _ q (h.support_subset_strip hq)] using this

/-- **A mean at one point**: near a disc the value of a form at a point of the strip is the
derivative of a mean. -/
theorem exists_slope_eq_apply [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (w : C(closedBall (0 : ℂ) 1, X))
    {q : ℝ × ℝ} (hq : q ∈ Ioo (0 : ℝ) 1 ×ˢ univ) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) :
    ∃ g : MeanCondition d X 1, g.IsDefinedAt (stripForm w) ∧
      ∀ v : ℝ × ℝ → Fin d → ℂ, g.slope (stripForm w) v 0 = ℓ (v q) := by
  let L : (Fin d → ℂ) →L[ℝ] Fin 1 → ℝ := ContinuousLinearMap.pi fun _ => ℓ
  have hL : Function.Surjective L := fun y => by
    obtain ⟨z, hz⟩ := ℓ.toLinearMap.surjective_of_ne_zero
      (fun h0 => hℓ (ContinuousLinearMap.coe_injective h0)) (y 0)
    exact ⟨z, funext fun i => by rw [Subsingleton.elim i 0]; exact hz⟩
  set e := chartAt (Fin d → ℂ) (stripForm w q)
  have hd : ∀ x ∈ e.source, mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin 1 → ℝ) (fun x => L (e x)) x =
      L.comp (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) e x) := fun x hx => by
    refine (mfderiv_comp x L.differentiableAt.mdifferentiableAt
      (mdifferentiableAt_atlas (chart_mem_atlas _ _) hx)).trans ?_
    rw [L.mfderiv_eq]
    rfl
  let g : MeanCondition d X 1 :=
    { card := 1
      support := {q}
      weight := Measure.dirac q
      source := univ ×ˢ e.source
      toFun := fun a => L (e a.2)
      coeff := fun _ => .id ℝ _
      isCompact_support := isCompact_singleton
      support_subset := singleton_subset_iff.2 hq
      weight_univ_lt_top := by simp
      weight_compl_support := by simp
      isOpen_source := isOpen_univ.prod e.open_source
      contMDiffOn_toFun := L.contMDiff.comp_contMDiffOn
        (contMDiffOn_chart.comp contMDiffOn_snd fun a ha => ha.2)
      surjective_mfderiv := fun a ha => by
        rw [hd a.2 ha.2]
        exact hL.comp ((mdifferentiable_chart _).mfderiv_surjective ha.2)
      continuous_coeff := continuous_const }
  refine ⟨g, ?_, fun v => ?_⟩
  · intro q' hq'
    rw [mem_singleton_iff.1 hq']
    exact ⟨trivial, mem_chart_source _ _⟩
  · have h1 : g.slope (stripForm w) v = g.form q (stripForm w q) (v q) := integral_dirac _ q
    have h2 : g.form q (stripForm w q) = L := by
      refine (hd _ (mem_chart_source _ _)).trans ?_
      rw [mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source _ _)]
      exact ContinuousLinearMap.ext fun v =>
        congrArg L (tangentCoordChange_self (mem_extChartAt_source _))
    rw [h1, h2]
    rfl

end SeidelSmith.MeanCondition
