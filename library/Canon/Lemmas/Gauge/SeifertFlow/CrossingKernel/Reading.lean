/-
The twisted calculus of Seifert blocks read on the chart.
-/
import Canon.Lemmas.Gauge.SeifertFlow.ContactFibre
import Canon.Lemmas.Gauge.SeifertFlow.OperatorFormula.Sections

/-!
# Twisted derivatives on the chart

A smooth form on a manifold with Seifert blocks is read on the chart through its values on the
images of constant vectors. The twisted derivative of functions and of one-forms is there the
ordinary derivative plus the action of the pulled back coefficient.

* `Gauge.SeifertFlow.chartValue`, `Gauge.SeifertFlow.chartFunction`: the readings.
* `Gauge.SeifertFlow.chartDeriv`: the twisted derivative of a reading.
* `Gauge.SeifertFlow.twistedExtDeriv_chart_zero`, `twistedExtDeriv_chart_one`: the formulas.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.SeifertFlow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : Manifold3.SeifertBlocks o α β a b) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The image of a constant vector under the differential of the chart. -/
abbrev chartVector (p v : ℝ × ℂ) : TangentSpace (𝓡 3) (B.chart p) :=
  mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart p v

/-- A function, given as a form of degree zero, on the chart. -/
def chartFunction (h : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 0]→L[ℝ] W) (p : ℝ × ℂ) : W :=
  h (B.chart p) ![]

/-- A one-form on the image of a constant vector of the chart. -/
def chartValue (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W) (v p : ℝ × ℂ) : W :=
  η (B.chart p) ![chartVector B p v]

/-- The twisted derivative of a function on the chart. -/
def chartDeriv (Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)) (s : ℝ × ℂ → W)
    (p v : ℝ × ℂ) : W :=
  fderiv ℝ s p v + Φ (B.chart p) ![chartVector B p v] (s p)

variable {B}

/-- The chart is smooth near each of its points. -/
theorem eventually_contMDiffAt_chart (hβ : ∀ i, 0 < β i) {p : ℝ × ℂ}
    (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ)) :
    ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ B.chart q :=
  eventually_of_mem (((toFinite ({0, 1} : Set ℂ)).isClosed.isOpen_compl.preimage
    continuous_snd).mem_nhds hp) fun _ hq => B.contMDiffAt_chart hβ hq

/-- The pull-back of a smooth form to the chart is smooth. -/
theorem contDiffAt_pullback_chart (hβ : ∀ i, 0 < β i) {k : ℕ}
    {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] W} (hη : Manifold.IsSmoothForm (𝓡 3) η)
    {p : ℝ × ℂ} (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ)) :
    ContDiffAt ℝ ∞ (fun q => (show (ℝ × ℂ) [⋀^Fin k]→L[ℝ] W from
      Manifold.pullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart η q)) p := by
  have h := Manifold.contDiffWithinAt_formInChart_pullback (eventually_contMDiffAt_chart hβ hp)
    (hη.contDiffWithinAt (B.chart p))
  rw [Manifold.formInChart_modelSpace] at h
  simp only [modelWithCornersSelf_coe_symm, id_eq, modelWithCornersSelf_coe, range_id,
    extChartAt_self_apply] at h
  exact h

/-- The pull-back on one vector is the reading. -/
theorem pullback_chart_one (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W) (p v : ℝ × ℂ) :
    Manifold.pullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart η p ![v] = chartValue B η v p := by
  rw [Manifold.pullback_apply]
  refine congrArg (η (B.chart p)) (funext fun k => ?_)
  fin_cases k
  rfl

/-- The pull-back of a function is the reading. -/
theorem pullback_chart_zero (h : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 0]→L[ℝ] W) (p : ℝ × ℂ) :
    Manifold.pullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart h p ![] = chartFunction B h p := by
  rw [Manifold.pullback_apply]
  exact congrArg (h (B.chart p)) (funext fun k => k.elim0)

/-- The reading of a smooth one-form is smooth. -/
theorem contDiffAt_chartValue (hβ : ∀ i, 0 < β i)
    {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W} (hη : Manifold.IsSmoothForm (𝓡 3) η)
    (v : ℝ × ℂ) {p : ℝ × ℂ} (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ)) :
    ContDiffAt ℝ ∞ (chartValue B η v) p :=
  ((ContinuousAlternatingMap.apply ℝ (ℝ × ℂ) W ![v]).contDiff.contDiffAt.comp p
    (contDiffAt_pullback_chart (B := B) hβ hη hp)).congr_of_eventuallyEq
      (Eventually.of_forall fun q => (pullback_chart_one η q v).symm)

/-- The reading of a smooth function is smooth. -/
theorem contDiffAt_chartFunction (hβ : ∀ i, 0 < β i)
    {h : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 0]→L[ℝ] W} (hh : Manifold.IsSmoothForm (𝓡 3) h)
    {p : ℝ × ℂ} (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ)) :
    ContDiffAt ℝ ∞ (chartFunction B h) p :=
  ((ContinuousAlternatingMap.apply ℝ (ℝ × ℂ) W ![]).contDiff.contDiffAt.comp p
    (contDiffAt_pullback_chart (B := B) hβ hh hp)).congr_of_eventuallyEq
      (Eventually.of_forall fun q => (pullback_chart_zero h q).symm)

variable {Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}

/-- **The twisted derivative of a function on the chart.** -/
theorem twistedExtDeriv_chart_zero (hβ : ∀ i, 0 < β i)
    {h : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 0]→L[ℝ] W} (hh : Manifold.IsSmoothForm (𝓡 3) h)
    {p : ℝ × ℂ} (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ)) (v : ℝ × ℂ) :
    twistedExtDeriv Φ h (B.chart p) ![chartVector B p v] =
      chartDeriv B Φ (chartFunction B h) p v := by
  rw [twistedExtDeriv_apply_vec1]
  refine congrArg₂ (· + ·) ?_ rfl
  have h1 := Manifold.extDeriv_pullback_apply (eventually_contMDiffAt_chart (B := B) hβ hp)
    ((hh.contDiffWithinAt (B.chart p)).differentiableWithinAt (by simp))
  have h2 : Manifold.extDeriv 𝓘(ℝ, ℝ × ℂ) (Manifold.pullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart h) p ![v] =
      Manifold.extDeriv (𝓡 3) h (B.chart p) ![chartVector B p v] := by
    rw [h1]
    exact pullback_chart_one (Manifold.extDeriv (𝓡 3) h) p v
  rw [← h2, Manifold.extDeriv_congr_of_eventuallyEq (η' := fun q =>
    ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, ℝ × ℂ) q) (Fin 0)
      (chartFunction B h q)) (Eventually.of_forall fun q =>
        ContinuousAlternatingMap.ext fun w => by
          rw [show w = ![] from funext fun k => k.elim0, pullback_chart_zero]
          rfl)]
  refine (Manifold.extDeriv_constOfIsEmpty_apply (I := 𝓘(ℝ, ℝ × ℂ)) (chartFunction B h) p
    ((contDiffAt_chartFunction hβ hh hp).differentiableAt (by simp)).mdifferentiableAt v).trans ?_
  rw [mfderiv_eq_fderiv]
  rfl

/-- **The twisted derivative of a one-form on the chart.** -/
theorem twistedExtDeriv_chart_one (hβ : ∀ i, 0 < β i)
    {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W} (hη : Manifold.IsSmoothForm (𝓡 3) η)
    {p : ℝ × ℂ} (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ)) (u v : ℝ × ℂ) :
    twistedExtDeriv Φ η (B.chart p) ![chartVector B p u, chartVector B p v] =
      chartDeriv B Φ (chartValue B η v) p u - chartDeriv B Φ (chartValue B η u) p v := by
  rw [twistedExtDeriv_apply_vec2]
  have h1 := Manifold.extDeriv_pullback_apply (eventually_contMDiffAt_chart (B := B) hβ hp)
    ((hη.contDiffWithinAt (B.chart p)).differentiableWithinAt (by simp))
  have hd : DifferentiableAt ℝ (fun q => (show (ℝ × ℂ) [⋀^Fin 1]→L[ℝ] W from
      Manifold.pullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart η q)) p :=
    (contDiffAt_pullback_chart hβ hη hp).differentiableAt (by simp)
  have h2 : Manifold.extDeriv 𝓘(ℝ, ℝ × ℂ) (Manifold.pullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart η) p
      ![u, v] = Manifold.extDeriv (𝓡 3) η (B.chart p) ![chartVector B p u, chartVector B p v] := by
    rw [h1, Manifold.pullback_apply]
    refine congrArg (Manifold.extDeriv (𝓡 3) η (B.chart p)) (funext fun k => ?_)
    fin_cases k <;> rfl
  have h3 := Manifold.extDeriv_oneForm_apply hd u v
  rw [← h2]
  refine (congrArg (· + _) h3).trans ?_
  have hv : ∀ w : ℝ × ℂ, (fun q => (show (ℝ × ℂ) [⋀^Fin 1]→L[ℝ] W from
      Manifold.pullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart η q) ![w]) = chartValue B η w :=
    fun w => funext fun q => pullback_chart_one η q w
  simp only [hv, chartDeriv, chartValue]
  abel

end Gauge.SeifertFlow

end
