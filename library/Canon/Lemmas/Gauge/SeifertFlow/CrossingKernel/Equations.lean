/-
The kernel of the horizontal part of Seifert blocks on the chart.
-/
import Canon.Lemmas.Gauge.SeifertFlow.CrossingKernel.Reading

/-!
# The invariant kernel on the chart

On the chart the Lie derivative of a one-form or a function is the twisted derivative of its
readings along the fibre. An invariant pair `(a, b)` is killed by the horizontal part exactly if,
with `f` the value of `a` on the fibre, `h` the function of `b` and `u`, `v` the values of `a` on
the horizontal lifts of `1` and `I`, the derivative of `h` is that of `f` turned and `(u, v)` is
closed and coclosed.

* `Gauge.SeifertFlow.chartLift`: the values on horizontal lifts.
* `Gauge.SeifertFlow.lie_chart`, `Gauge.SeifertFlow.lieZero_chart`: the Lie derivatives.
* `Gauge.SeifertFlow.horizontalPart_chart_eq_zero_iff`: the equations.
-/

open Set Function Filter Topology Manifold3.SeifertBlocks
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.SeifertFlow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : Manifold3.SeifertBlocks o α β a b) {W : Type*} [NormedAddCommGroup W]

section

variable [NormedSpace ℝ W]

/-- A one-form on the horizontal lift of a constant vector of the base. -/
def chartLift (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W) (w : ℂ) (p : ℝ × ℂ) : W :=
  chartValue B η ((0 : ℝ), w) p - connectionForm α β p.2 w • chartValue B η ((1 : ℝ), 0) p

variable {B} {Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}

/-- The reading of a one-form is linear in the vector. -/
theorem exists_chartValue_eq (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W) (p : ℝ × ℂ) :
    ∃ L : ℝ × ℂ →L[ℝ] W, ∀ v, chartValue B η v p = L v :=
  ⟨(ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℂ) W (0 : Fin 1)).symm
      (Manifold.pullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart η p), fun v =>
    (pullback_chart_one η p v).symm.trans (congrArg _ (funext fun k => by fin_cases k; rfl))⟩

/-- The twisted derivative is linear in the vector. -/
theorem exists_chartDeriv_eq (s : ℝ × ℂ → W) (p : ℝ × ℂ) :
    ∃ L : ℝ × ℂ →L[ℝ] W, ∀ v, chartDeriv B Φ s p v = L v := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ × ℂ →L[ℝ] (W →L[ℝ] W), ∀ v, chartValue B Φ v p = L v :=
    ⟨(ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℂ) (W →L[ℝ] W) (0 : Fin 1)).symm
        (Manifold.pullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart Φ p), fun v =>
      (pullback_chart_one Φ p v).symm.trans (congrArg _ (funext fun k => by fin_cases k; rfl))⟩
  refine ⟨fderiv ℝ s p + (ContinuousLinearMap.apply ℝ W (s p)).comp L, fun v => ?_⟩
  change fderiv ℝ s p v + chartValue B Φ v p (s p) = _
  rw [hL]
  rfl

/-- The twisted derivative of a sum with a variable coefficient. -/
theorem chartDeriv_add_smul {s t : ℝ × ℂ → W} {r : ℝ × ℂ → ℝ} {p : ℝ × ℂ}
    (hs : DifferentiableAt ℝ s p) (ht : DifferentiableAt ℝ t p) (hr : DifferentiableAt ℝ r p)
    (v : ℝ × ℂ) : chartDeriv B Φ (fun q => s q + r q • t q) p v =
      chartDeriv B Φ s p v + (fderiv ℝ r p v • t p + r p • chartDeriv B Φ t p v) := by
  simp only [chartDeriv, fderiv_fun_add hs (hr.fun_smul ht), fderiv_fun_smul hr ht, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul, smul_add]
  abel

/-- The horizontal lift is the value on the lifted constant vector, up to the change of the
connection. -/
theorem chartValue_lift_eq (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W) (w : ℂ) (c : ℝ)
    (q : ℝ × ℂ) : chartValue B η (-c, w) q =
      chartLift B η w q + (connectionForm α β q.2 w - c) • chartValue B η ((1 : ℝ), 0) q := by
  obtain ⟨L, hL⟩ := exists_chartValue_eq (B := B) η q
  rw [chartLift, hL, hL, hL,
    show ((-c, w) : ℝ × ℂ) = ((0 : ℝ), w) + (-c) • ((1 : ℝ), (0 : ℂ)) by ext <;> simp, map_add,
    map_smul, neg_smul, sub_smul]
  abel

/-- The twisted derivative commutes with constants. -/
theorem chartDeriv_const_smul (t : ℝ) {s : ℝ × ℂ → W} {p : ℝ × ℂ} (hs : DifferentiableAt ℝ s p)
    (u : ℝ × ℂ) : chartDeriv B Φ (t • s) p u = t • chartDeriv B Φ s p u := by
  simp only [chartDeriv, fderiv_const_smul hs, smul_apply, Pi.smul_apply, map_smul, smul_add]

/-- On a lifted vector the derivative of a section that is constant along the fibre is that on the
vector of the base. -/
theorem chartDeriv_horizontal {s : ℝ × ℂ → W} {p : ℝ × ℂ}
    (hs : chartDeriv B Φ s p ((1 : ℝ), 0) = 0) (t : ℝ) (w : ℂ) :
    chartDeriv B Φ s p (t, w) = chartDeriv B Φ s p ((0 : ℝ), w) := by
  obtain ⟨L, hL⟩ := exists_chartDeriv_eq (B := B) (Φ := Φ) s p
  rw [hL] at hs
  rw [hL, hL, show ((t, w) : ℝ × ℂ) = ((0 : ℝ), w) + t • ((1 : ℝ), (0 : ℂ)) by ext <;> simp,
    map_add, map_smul, hs, smul_zero, add_zero]

/-- The horizontal lifts of a smooth form are differentiable. -/
theorem differentiableAt_chartLift (hβ : ∀ i, 0 < β i)
    {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W} (hη : Manifold.IsSmoothForm (𝓡 3) η)
    (w : ℂ) {p : ℝ × ℂ} (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ)) :
    DifferentiableAt ℝ (chartLift B η w) p := by
  obtain ⟨h0, h1⟩ : p.2 ≠ 0 ∧ p.2 ≠ 1 := by simpa using hp
  exact ((contDiffAt_chartValue hβ hη _ hp).differentiableAt (by simp)).sub
    (((((contDiffAt_connectionForm h0 h1).comp p contDiffAt_snd).differentiableAt
      (by simp)).clm_apply (differentiableAt_const w)).fun_smul
        ((contDiffAt_chartValue hβ hη _ hp).differentiableAt (by simp)))

/-- The derivative of the value on a lifted constant vector. -/
theorem chartDeriv_chartValue_lift (hβ : ∀ i, 0 < β i)
    {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W} (hη : Manifold.IsSmoothForm (𝓡 3) η)
    (w : ℂ) {p : ℝ × ℂ} (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ)) (u : ℝ × ℂ) :
    chartDeriv B Φ (chartValue B η (-(connectionForm α β p.2 w), w)) p u =
      chartDeriv B Φ (chartLift B η w) p u +
        fderiv ℝ (connectionForm α β) p.2 u.2 w • chartValue B η ((1 : ℝ), 0) p := by
  obtain ⟨h0, h1⟩ : p.2 ≠ 0 ∧ p.2 ≠ 1 := by simpa using hp
  have hA : HasFDerivAt (connectionForm α β) (fderiv ℝ (connectionForm α β) p.2) p.2 :=
    ((contDiffAt_connectionForm h0 h1).differentiableAt (by simp)).hasFDerivAt
  have hd : HasFDerivAt (fun q : ℝ × ℂ => connectionForm α β q.2 w) _ p :=
    (((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp p.2 hA).comp p
      (hasFDerivAt_snd (𝕜 := ℝ) (p := p)) :)
  rw [funext (chartValue_lift_eq (B := B) η w (connectionForm α β p.2 w)),
    chartDeriv_add_smul (differentiableAt_chartLift hβ hη w hp)
      ((contDiffAt_chartValue hβ hη _ hp).differentiableAt (by simp))
      (hd.differentiableAt.sub_const _), fderiv_sub_const, hd.fderiv, sub_self, zero_smul,
    add_zero]
  rfl

/-- The twisted derivative of a one-form on multiples of constant vectors. -/
theorem twistedExtDeriv_chart_smul (hβ : ∀ i, 0 < β i)
    {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W} (hη : Manifold.IsSmoothForm (𝓡 3) η)
    {p : ℝ × ℂ} (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ)) (t t' : ℝ) (u u' : ℝ × ℂ) :
    twistedExtDeriv Φ η (B.chart p) ![chartVector B p (t • u), chartVector B p (t' • u')] =
      (t * t') • (chartDeriv B Φ (chartValue B η u') p u -
        chartDeriv B Φ (chartValue B η u) p u') := by
  have hd : ∀ u, DifferentiableAt ℝ (chartValue B η u) p := fun u =>
    (contDiffAt_chartValue hβ hη u hp).differentiableAt (by simp)
  have hv : ∀ (t : ℝ) u, chartValue B η (t • u) = t • chartValue B η u := fun t u =>
    funext fun q => by
      obtain ⟨L, hL⟩ := exists_chartValue_eq (B := B) η q
      rw [Pi.smul_apply, hL, hL, map_smul]
  have hs : ∀ (s : ℝ × ℂ → W) (t : ℝ) u,
      chartDeriv B Φ s p (t • u) = t • chartDeriv B Φ s p u := fun s t u => by
    obtain ⟨L, hL⟩ := exists_chartDeriv_eq (B := B) (Φ := Φ) s p
    rw [hL, hL, map_smul]
  rw [twistedExtDeriv_chart_one hβ hη hp, hv, hv, chartDeriv_const_smul _ (hd _),
    chartDeriv_const_smul _ (hd _), hs, hs, smul_smul, smul_smul, mul_comm t' t, smul_sub]

/-- The twisted derivatives of a form and of a function that are constant along the fibre, on the
frame of the chart. -/
theorem twistedExtDeriv_frame (hβ : ∀ i, 0 < β i)
    {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W}
    (hη : Manifold.IsSmoothForm (𝓡 3) η) {h : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 0]→L[ℝ] W}
    (hh : Manifold.IsSmoothForm (𝓡 3) h) {p : ℝ × ℂ} (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ))
    (hinv : ∀ u, chartDeriv B Φ (chartValue B η u) p ((1 : ℝ), 0) = 0)
    (hh0 : chartDeriv B Φ (chartFunction B h) p ((1 : ℝ), 0) = 0)
    {F : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (B.chart p))}
    (hF0 : F 0 = chartVector B p ((1 : ℝ), 0)) {c : ℝ}
    (hF1 : F 1 = chartVector B p (c • ((-(connectionForm α β p.2 1), 1) : ℝ × ℂ)))
    (hF2 : F 2 = chartVector B p
      (c • ((-(connectionForm α β p.2 Complex.I), Complex.I) : ℝ × ℂ))) :
    twistedExtDeriv Φ η (B.chart p) ![F 1, F 2] - twistedExtDeriv Φ h (B.chart p) ![F 0] =
        (c * c) • (chartDeriv B Φ (chartLift B η Complex.I) p ((0 : ℝ), 1) -
          chartDeriv B Φ (chartLift B η 1) p ((0 : ℝ), Complex.I)) +
        (c * c * (fderiv ℝ (connectionForm α β) p.2 1 Complex.I -
          fderiv ℝ (connectionForm α β) p.2 Complex.I 1)) • η (B.chart p) ![F 0] ∧
      twistedExtDeriv Φ η (B.chart p) ![F 2, F 0] - twistedExtDeriv Φ h (B.chart p) ![F 1] =
        c • (chartDeriv B Φ (chartValue B η ((1 : ℝ), 0)) p ((0 : ℝ), Complex.I) -
          chartDeriv B Φ (chartFunction B h) p ((0 : ℝ), 1)) ∧
      twistedExtDeriv Φ η (B.chart p) ![F 0, F 1] - twistedExtDeriv Φ h (B.chart p) ![F 2] =
        -c • (chartDeriv B Φ (chartValue B η ((1 : ℝ), 0)) p ((0 : ℝ), 1) +
          chartDeriv B Φ (chartFunction B h) p ((0 : ℝ), Complex.I)) := by
  have hF0' : F 0 = chartVector B p ((1 : ℝ) • ((1 : ℝ), (0 : ℂ))) :=
    hF0.trans (congrArg (chartVector B p) (one_smul ℝ _).symm)
  have hlift0 : ∀ w, chartDeriv B Φ (chartLift B η w) p ((1 : ℝ), 0) = 0 := fun w => by
    have h := chartDeriv_chartValue_lift (B := B) (Φ := Φ) hβ hη w hp ((1 : ℝ), 0)
    rw [hinv, map_zero, zero_apply, zero_smul, add_zero] at h
    exact h.symm
  have dOne : ∀ (t : ℝ) (w : ℂ) (r : ℝ),
      twistedExtDeriv Φ h (B.chart p) ![chartVector B p (t • ((r, w) : ℝ × ℂ))] =
        t • chartDeriv B Φ (chartFunction B h) p ((0 : ℝ), w) := fun t w r => by
    obtain ⟨L, hL⟩ := exists_chartDeriv_eq (B := B) (Φ := Φ) (chartFunction B h) p
    rw [twistedExtDeriv_chart_zero hβ hh hp, hL, map_smul, ← hL, chartDeriv_horizontal hh0]
  refine ⟨?_, ?_, ?_⟩
  · rw [show twistedExtDeriv Φ h (B.chart p) ![F 0] = 0 by
        rw [hF0]; exact (twistedExtDeriv_chart_zero hβ hh hp _).trans hh0, sub_zero, hF1, hF2,
      twistedExtDeriv_chart_smul hβ hη hp, chartDeriv_chartValue_lift hβ hη _ hp,
      chartDeriv_chartValue_lift hβ hη _ hp, chartDeriv_horizontal (hlift0 Complex.I),
      chartDeriv_horizontal (hlift0 1), hF0]
    change _ = _ + _ • chartValue B η ((1 : ℝ), 0) p
    module
  · rw [hF2, hF0', hF1, twistedExtDeriv_chart_smul hβ hη hp, dOne, hinv, sub_zero, mul_one,
      chartDeriv_horizontal (hinv _), smul_sub]
  · rw [hF2, hF0', hF1, twistedExtDeriv_chart_smul hβ hη hp, dOne, hinv, zero_sub, one_mul,
      chartDeriv_horizontal (hinv _)]
    module

/-- The derivative of the turned form on the frame of the chart. -/
theorem twistedExtDeriv_rotate_frame (hβ : ∀ i, 0 < β i)
    {η γ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W}
    (hη : Manifold.IsSmoothForm (𝓡 3) η) (hγ : Manifold.IsSmoothForm (𝓡 3) γ) {p : ℝ × ℂ}
    (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ))
    (hinv : ∀ u, chartDeriv B Φ (chartValue B η u) p ((1 : ℝ), 0) = 0)
    (hg : ∀ (u : ℝ × ℂ), ∀ q : ℝ × ℂ, q.2 ∈ ({0, 1}ᶜ : Set ℂ) → chartValue B γ u q =
      u.2.re • chartLift B η Complex.I q - u.2.im • chartLift B η 1 q)
    {F : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (B.chart p))} {c : ℝ}
    (hF1 : F 1 = chartVector B p (c • ((-(connectionForm α β p.2 1), 1) : ℝ × ℂ)))
    (hF2 : F 2 = chartVector B p
      (c • ((-(connectionForm α β p.2 Complex.I), Complex.I) : ℝ × ℂ))) :
    -twistedExtDeriv Φ γ (B.chart p) ![F 1, F 2] = (c * c) •
      (chartDeriv B Φ (chartLift B η 1) p ((0 : ℝ), 1) +
        chartDeriv B Φ (chartLift B η Complex.I) p ((0 : ℝ), Complex.I)) := by
  have hlift0 : ∀ w, chartDeriv B Φ (chartLift B η w) p ((1 : ℝ), 0) = 0 := fun w => by
    have h := chartDeriv_chartValue_lift (B := B) (Φ := Φ) hβ hη w hp ((1 : ℝ), 0)
    rw [hinv, map_zero, zero_apply, zero_smul, add_zero] at h
    exact h.symm
  have hdl : ∀ w, DifferentiableAt ℝ (chartLift B η w) p := fun w =>
    differentiableAt_chartLift hβ hη w hp
  have hgd : ∀ u t : ℝ × ℂ, chartDeriv B Φ (chartValue B γ u) p t =
      u.2.re • chartDeriv B Φ (chartLift B η Complex.I) p t +
        (-u.2.im) • chartDeriv B Φ (chartLift B η 1) p t := fun u t => by
    have hev : chartValue B γ u =ᶠ[𝓝 p]
        fun q => u.2.re • chartLift B η Complex.I q + (-u.2.im) • chartLift B η 1 q :=
      eventually_of_mem (((toFinite ({0, 1} : Set ℂ)).isClosed.isOpen_compl.preimage
        continuous_snd).mem_nhds hp) fun q hq =>
          (hg u q hq).trans (by simp only [sub_eq_add_neg, neg_smul])
    have h := chartDeriv_add_smul (B := B) (Φ := Φ) ((hdl Complex.I).const_smul u.2.re) (hdl 1)
      (differentiableAt_const (-u.2.im)) t
    rw [fderiv_fun_const, Pi.zero_apply, zero_apply, zero_smul, zero_add,
      chartDeriv_const_smul _ (hdl Complex.I)] at h
    rw [← h]
    simp only [chartDeriv, hev.fderiv_eq, hev.eq_of_nhds, Pi.smul_apply]
  have hg0 : ∀ u : ℝ × ℂ, chartDeriv B Φ (chartValue B γ u) p ((1 : ℝ), 0) = 0 := fun u => by
    rw [hgd, hlift0, hlift0, smul_zero, smul_zero, add_zero]
  rw [hF1, hF2, twistedExtDeriv_chart_smul hβ hγ hp,
    chartDeriv_horizontal (hg0 _) (-(connectionForm α β p.2 1)),
    chartDeriv_horizontal (hg0 _) (-(connectionForm α β p.2 Complex.I)), hgd, hgd]
  simp
  module

/-- The equations of the values of the horizontal part on the frame of the chart. -/
theorem forall_equations_iff_of_frame (hβ : ∀ i, 0 < β i)
    {η γ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W}
    (hη : Manifold.IsSmoothForm (𝓡 3) η) {h : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 0]→L[ℝ] W}
    (hh : Manifold.IsSmoothForm (𝓡 3) h) (hγ : Manifold.IsSmoothForm (𝓡 3) γ) {p : ℝ × ℂ}
    (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ))
    (hinv : ∀ u, chartDeriv B Φ (chartValue B η u) p ((1 : ℝ), 0) = 0)
    (hh0 : chartDeriv B Φ (chartFunction B h) p ((1 : ℝ), 0) = 0)
    (hg : ∀ (u : ℝ × ℂ), ∀ q : ℝ × ℂ, q.2 ∈ ({0, 1}ᶜ : Set ℂ) → chartValue B γ u q =
      u.2.re • chartLift B η Complex.I q - u.2.im • chartLift B η 1 q)
    {F : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (B.chart p))} {c : ℝ}
    (hc : c = (baseDensity β p.2)⁻¹) (hF0 : F 0 = chartVector B p ((1 : ℝ), 0))
    (hF1 : F 1 = chartVector B p (-(c * connectionForm α β p.2 1), (c : ℂ)))
    (hF2 : F 2 = chartVector B p
      (-(c * connectionForm α β p.2 Complex.I), (c : ℂ) * Complex.I))
    (ω₁ : TangentSpace (𝓡 3) (B.chart p) [⋀^Fin 1]→L[ℝ] W)
    (ω₃ : TangentSpace (𝓡 3) (B.chart p) [⋀^Fin 3]→L[ℝ] W)
    (key : ∀ i, ω₁ ![F i] = twistedExtDeriv Φ η (B.chart p) ![F (i + 1), F (i + 2)] -
      B.contactCurvature (B.chart p) • (if i = 0 then η (B.chart p) ![F 0] else 0) -
        twistedExtDeriv Φ h (B.chart p) ![F i])
    (key₃ : ω₃ ![F 0, F 1, F 2] = -twistedExtDeriv Φ γ (B.chart p) ![F 1, F 2]) :
    ω₁ = 0 ∧ ω₃ = 0 ↔
      (∀ u : ℂ, chartDeriv B Φ (chartFunction B h) p ((0 : ℝ), u) =
        chartDeriv B Φ (chartValue B η ((1 : ℝ), 0)) p ((0 : ℝ), Complex.I * u)) ∧
      chartDeriv B Φ (chartLift B η Complex.I) p ((0 : ℝ), 1) =
        chartDeriv B Φ (chartLift B η 1) p ((0 : ℝ), Complex.I) ∧
      chartDeriv B Φ (chartLift B η 1) p ((0 : ℝ), 1) +
        chartDeriv B Φ (chartLift B η Complex.I) p ((0 : ℝ), Complex.I) = 0 := by
  obtain ⟨h0, h1⟩ : p.2 ≠ 0 ∧ p.2 ≠ 1 := by simpa using hp
  have hc0 : c ≠ 0 := hc ▸ inv_ne_zero (baseDensity_pos hβ h0 h1).ne'
  have hF1' : F 1 = chartVector B p (c • ((-(connectionForm α β p.2 1), 1) : ℝ × ℂ)) :=
    hF1.trans (congrArg (chartVector B p) (by simp [Prod.smul_mk]))
  have hF2' : F 2 = chartVector B p
      (c • ((-(connectionForm α β p.2 Complex.I), Complex.I) : ℝ × ℂ)) :=
    hF2.trans (congrArg (chartVector B p) (by simp [Prod.smul_mk, Complex.real_smul]))
  obtain ⟨t1, t2, t3⟩ := twistedExtDeriv_frame hβ hη hh hp hinv hh0 hF0 hF1' hF2'
  have hκ : B.contactCurvature (B.chart p) = c * c *
      (fderiv ℝ (connectionForm α β) p.2 1 Complex.I -
        fderiv ℝ (connectionForm α β) p.2 Complex.I 1) := by
    rw [B.contactCurvature_chart hβ hp, baseCurvature, hc]
    ring
  have v1 : ω₁ ![F 0] = (c * c) •
      (chartDeriv B Φ (chartLift B η Complex.I) p ((0 : ℝ), 1) -
        chartDeriv B Φ (chartLift B η 1) p ((0 : ℝ), Complex.I)) := by
    rw [key, if_pos rfl, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
      sub_right_comm, t1, hκ, add_sub_cancel_right]
  have v2 : ω₁ ![F 1] = c • (chartDeriv B Φ (chartValue B η ((1 : ℝ), 0)) p ((0 : ℝ), Complex.I) -
      chartDeriv B Φ (chartFunction B h) p ((0 : ℝ), 1)) :=
    (key 1).trans (by rw [if_neg (by decide), smul_zero, sub_zero]; exact t2)
  have v3 : ω₁ ![F 2] = -c • (chartDeriv B Φ (chartValue B η ((1 : ℝ), 0)) p ((0 : ℝ), 1) +
      chartDeriv B Φ (chartFunction B h) p ((0 : ℝ), Complex.I)) :=
    (key 2).trans (by rw [if_neg (by decide), smul_zero, sub_zero]; exact t3)
  have v4 := key₃.trans (twistedExtDeriv_rotate_frame hβ hη hγ hp hinv hg hF1' hF2')
  obtain ⟨Lh, hLh⟩ := exists_chartDeriv_eq (B := B) (Φ := Φ) (chartFunction B h) p
  obtain ⟨Lf, hLf⟩ := exists_chartDeriv_eq (B := B) (Φ := Φ) (chartValue B η ((1 : ℝ), 0)) p
  rw [hLf, hLh] at v2 v3
  have hz1 : ω₁ = 0 ↔ ∀ i, ω₁ ![F i] = 0 :=
    ⟨fun h i => by rw [h]; rfl, fun h => FibreData.ext_one F fun i => (h i).trans rfl⟩
  have hz3 : ω₃ = 0 ↔ ω₃ ![F 0, F 1, F 2] = 0 :=
    ⟨fun h => by rw [h]; rfl, fun h => FibreData.ext_three F (h.trans rfl)⟩
  rw [hz1, hz3, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
  simp only [Fin.forall_fin_zero, and_true, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, v1, v2, v3,
    v4, smul_eq_zero, mul_eq_zero, hc0, neg_eq_zero, or_self, false_or, sub_eq_zero, hLh, hLf]
  refine ⟨fun ⟨⟨ea, eb, ec⟩, ed⟩ => ⟨fun u => ?_, ea, ed⟩, fun ⟨e, ea, ed⟩ => ⟨⟨ea, ?_, ?_⟩, ed⟩⟩
  · rw [show ((0 : ℝ), u) = u.re • ((0 : ℝ), (1 : ℂ)) + u.im • ((0 : ℝ), Complex.I) by
        ext <;> simp,
      show ((0 : ℝ), Complex.I * u) = u.re • ((0 : ℝ), Complex.I) +
          (-u.im) • ((0 : ℝ), (1 : ℂ)) from
        Prod.ext (by simp) (Complex.ext (by simp) (by simp)),
      map_add, map_add, map_smul, map_smul, map_smul, map_smul, ← eb,
      eq_neg_of_add_eq_zero_right ec]
    simp
  · simpa using (e 1).symm
  · rw [e Complex.I, Complex.I_mul_I, show ((0 : ℝ), (-1 : ℂ)) = -((0 : ℝ), (1 : ℂ)) by simp,
      map_neg, add_neg_cancel]

end

variable [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {B} (hβ : ∀ i, 0 < β i)
  {Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
  (hF : ∀ (x : M) (v : TangentSpace (𝓡 3) x),
    twistedCurvature Φ x ((B.fibreData hβ).field x) v = 0)
  (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ)

/-- The contraction with the generator on the chart. -/
theorem chartFunction_contract (η : valuedForms (𝓡 3) M W 1) {q : ℝ × ℂ}
    (hq : q.2 ∈ ({0, 1}ᶜ : Set ℂ)) :
    chartFunction B (((B.fibreData hβ).circleCalculus hF hΦ).contract 0 η).1 q =
      chartValue B η.1 ((1 : ℝ), 0) q := by
  change η.1 (B.chart q) ![B.circleField (B.chart q)] = _
  rw [B.circleField_chart hβ hq]
  rfl

/-- **The Lie derivative of a one-form on the chart.** -/
theorem lie_chart (η : valuedForms (𝓡 3) M W 1) {p : ℝ × ℂ} (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ))
    (v : ℝ × ℂ) :
    chartValue B (((B.fibreData hβ).circleCalculus hF hΦ).lie 0 η).1 v p =
      chartDeriv B Φ (chartValue B η.1 v) p ((1 : ℝ), 0) := by
  set C := (B.fibreData hβ).circleCalculus hF hΦ
  have h1 : twistedExtDeriv Φ η.1 (B.chart p) ![B.circleField (B.chart p), chartVector B p v] =
      chartDeriv B Φ (chartValue B η.1 v) p ((1 : ℝ), 0) -
        chartDeriv B Φ (chartValue B η.1 ((1 : ℝ), 0)) p v := by
    rw [B.circleField_chart hβ hp]
    exact twistedExtDeriv_chart_one hβ η.2 hp _ _
  have hev : chartFunction B (C.contract 0 η).1 =ᶠ[𝓝 p] chartValue B η.1 ((1 : ℝ), 0) :=
    eventually_of_mem (((toFinite ({0, 1} : Set ℂ)).isClosed.isOpen_compl.preimage
      continuous_snd).mem_nhds hp) fun q hq => chartFunction_contract hβ hF hΦ η hq
  have h2 := twistedExtDeriv_chart_zero (B := B) (Φ := Φ) hβ (C.contract 0 η).2 hp v
  change twistedExtDeriv Φ η.1 (B.chart p) ![B.circleField (B.chart p), chartVector B p v] +
    twistedExtDeriv Φ (C.contract 0 η).1 (B.chart p) ![chartVector B p v] = _
  rw [h1, h2]
  simp only [chartDeriv, hev.fderiv_eq, hev.eq_of_nhds]
  abel

/-- **The Lie derivative of a function on the chart.** -/
theorem lieZero_chart (h : valuedForms (𝓡 3) M W 0) {p : ℝ × ℂ}
    (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ)) :
    chartFunction B (((B.fibreData hβ).circleCalculus hF hΦ).lieZero h).1 p =
      chartDeriv B Φ (chartFunction B h.1) p ((1 : ℝ), 0) := by
  rw [← twistedExtDeriv_chart_zero hβ h.2 hp]
  change twistedExtDeriv Φ h.1 (B.chart p) ![B.circleField (B.chart p)] = _
  rw [B.circleField_chart hβ hp]

/-- The contraction of the star of a one-form on the chart. -/
theorem chartValue_contract_star (η : valuedForms (𝓡 3) M W 1) (v : ℝ × ℂ) {q : ℝ × ℂ}
    (hq : q.2 ∈ ({0, 1}ᶜ : Set ℂ)) :
    chartValue B (((B.fibreData hβ).circleCalculus hF hΦ).contract 1
        (((B.fibreData hβ).circleCalculus hF hΦ).star 1 2 η)).1 v q =
      v.2.re • chartLift B η.1 Complex.I q - v.2.im • chartLift B η.1 1 q := by
  obtain ⟨F, hF', ho, hF0, c, hc, hF1, hF2⟩ := B.exists_frame_chart hβ hq
  obtain ⟨h0, h1⟩ : q.2 ≠ 0 ∧ q.2 ≠ 1 := by simpa using hq
  have hc0 : c ≠ 0 := hc ▸ inv_ne_zero (baseDensity_pos hβ h0 h1).ne'
  set C := (B.fibreData hβ).circleCalculus hF hΦ
  obtain ⟨L, hL⟩ := exists_chartValue_eq (B := B) (C.contract 1 (C.star 1 2 η)).1 q
  obtain ⟨L', hL'⟩ := exists_chartValue_eq (B := B) η.1 q
  have hlift : ∀ w : ℂ, L' (-(connectionForm α β q.2 w), w) = chartLift B η.1 w q := fun w => by
    rw [← hL', chartValue_lift_eq, sub_self, zero_smul, add_zero]
  have hval : ∀ u : ℝ × ℂ, L u = Manifold.hodgeStar (B.contactMetric hβ one_ne_zero) o 2 η.1
      (B.chart q) ![F 0, chartVector B q u] := fun u => by
    rw [← hL, hF0, ← B.circleField_chart hβ hq]
    rfl
  have hS := Manifold.hodgeStar_one_form_apply_orthonormal_basis (B.contactMetric hβ one_ne_zero) o
    finrank_euclideanSpace_fin F hF' ho η.1
  have e1 : L (c • ((-(connectionForm α β q.2 1), 1) : ℝ × ℂ)) =
      L' (c • ((-(connectionForm α β q.2 Complex.I), Complex.I) : ℝ × ℂ)) := by
    have h := hS 2
    rw [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, hF1, hF2] at h
    rw [hval, ← hL']
    simpa [Complex.real_smul, neg_mul, chartValue] using h
  have e2 : L (c • ((-(connectionForm α β q.2 Complex.I), Complex.I) : ℝ × ℂ)) =
      -L' (c • ((-(connectionForm α β q.2 1), 1) : ℝ × ℂ)) := by
    have h := hS 1
    rw [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, hF1, hF2] at h
    rw [hval, ← hL', FibreData.swap_two]
    simpa [Complex.real_smul, neg_mul, chartValue] using congrArg Neg.neg h
  rw [map_smul, map_smul, hlift] at e1
  rw [map_smul, map_smul, hlift, ← smul_neg] at e2
  have e0 : L ((1 : ℝ), (0 : ℂ)) = 0 := by
    rw [hval, hF0]
    exact ContinuousAlternatingMap.map_eq_zero_of_eq _ _
      (show ![chartVector B q ((1 : ℝ), 0), chartVector B q ((1 : ℝ), 0)] 0 = ![_, _] 1 from rfl)
      (by decide)
  rw [hL, show v = (v.1 + connectionForm α β q.2 v.2) • ((1 : ℝ), (0 : ℂ)) +
      (v.2.re • ((-(connectionForm α β q.2 1), 1) : ℝ × ℂ) +
        v.2.im • ((-(connectionForm α β q.2 Complex.I), Complex.I) : ℝ × ℂ)) by
    refine Prod.ext ?_ ?_
    · have : v.2 = v.2.re • (1 : ℂ) + v.2.im • Complex.I := by simp
      conv_rhs => rw [this, map_add, map_smul, map_smul]
      simp
      ring
    · simp, map_add, map_add, map_smul, map_smul, map_smul, e0, smul_zero, zero_add,
    smul_right_injective W hc0 e1, smul_right_injective W hc0 e2]
  simp [sub_eq_add_neg]

/-- The horizontal derivative of a one-form killed by the Lie derivative, on a frame. -/
theorem horizontal_frame (η : valuedForms (𝓡 3) M W 1) {x : M}
    (h0 : ((B.fibreData hβ).circleCalculus hF hΦ).lie 0 η = 0)
    {F : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x)}
    (hF' : ∀ i j, (B.contactMetric hβ one_ne_zero).inner x (F i) (F j) = if i = j then 1 else 0)
    (ho : (F.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hF0 : F 0 = (B.fibreData hβ).field x) (i : Fin 3) :
    (((B.fibreData hβ).circleCalculus hF hΦ).horizontal 0 η).1 x ![F (i + 1), F (i + 2)] =
      twistedExtDeriv Φ η.1 x ![F (i + 1), F (i + 2)] -
        B.contactCurvature x • if i = 0 then η.1 x ![F 0] else 0 := by
  simp only [CircleCalculus.horizontal, LinearMap.sub_apply, LinearMap.comp_apply, h0, map_zero,
    sub_zero, Submodule.coe_sub]
  refine (ContinuousAlternatingMap.sub_apply _ _ _).trans (congrArg₂ (· - ·) rfl ?_)
  change B.contactCurvature x • (Manifold.hodgeStar (B.contactMetric hβ one_ne_zero) o 2
    ((B.fibreData hβ).wedgeForm 0 ((B.fibreData hβ).contractForm 0 η.1)) x
      ![F (i + 1), F (i + 2)]) = _
  rw [Manifold.hodgeStar_one_form_apply_orthonormal_basis
      (B.contactMetric hβ one_ne_zero) o finrank_euclideanSpace_fin F hF' ho,
    FibreData.wedgeForm_zero_frame hF' hF0, FibreData.contractForm_apply, ← hF0]

/-- The one-form of the horizontal part on a frame. -/
theorem horizontalPart_one_frame (v : valuedForms (𝓡 3) M W 1 × valuedForms (𝓡 3) M W 3) {x : M}
    (h0 : ((B.fibreData hβ).circleCalculus hF hΦ).lieZero
      (((B.fibreData hβ).circleCalculus hF hΦ).star 3 0 v.2) = 0)
    {F : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x)}
    (hF' : ∀ i j, (B.contactMetric hβ one_ne_zero).inner x (F i) (F j) = if i = j then 1 else 0)
    (ho : (F.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (i : Fin 3) :
    (((B.fibreData hβ).circleCalculus hF hΦ).horizontalPart v).1.1 x ![F i] =
      (((B.fibreData hβ).circleCalculus hF hΦ).horizontal 0 v.1).1 x ![F (i + 1), F (i + 2)] -
        twistedExtDeriv Φ (((B.fibreData hβ).circleCalculus hF hΦ).star 3 0 v.2).1 x ![F i] := by
  simp only [CircleCalculus.horizontalPart, CircleCalculus.horizontalZero, LinearMap.prod_apply,
    Function.prod_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, Submodule.coe_sub, h0, map_zero, sub_zero]
  refine (ContinuousAlternatingMap.sub_apply _ _ _).trans (congrArg₂ (· - ·) ?_ rfl)
  exact Manifold.hodgeStar_two_form_apply_orthonormal_basis (B.contactMetric hβ one_ne_zero) o
    finrank_euclideanSpace_fin F hF' ho _ i

/-- The three-form of the horizontal part on a frame. -/
theorem horizontalPart_three_frame (v : valuedForms (𝓡 3) M W 1 × valuedForms (𝓡 3) M W 3) {x : M}
    {F : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x)}
    (hF' : ∀ i j, (B.contactMetric hβ one_ne_zero).inner x (F i) (F j) = if i = j then 1 else 0)
    (hF0 : F 0 = (B.fibreData hβ).field x) :
    (((B.fibreData hβ).circleCalculus hF hΦ).horizontalPart v).2.1 x ![F 0, F 1, F 2] =
      -twistedExtDeriv Φ (((B.fibreData hβ).circleCalculus hF hΦ).contract 1
        (((B.fibreData hβ).circleCalculus hF hΦ).star 1 2 v.1)).1 x ![F 1, F 2] := by
  rw [hF0]
  refine (congrArg (fun (ζ : valuedForms (𝓡 3) M W 2) => ζ.1 x ![F 1, F 2])
    (((B.fibreData hβ).circleCalculus hF hΦ).contract_horizontal 0
      (((B.fibreData hβ).circleCalculus hF hΦ).star 1 2 v.1))).trans
        ((ContinuousAlternatingMap.neg_apply _ _).trans (congrArg Neg.neg ?_))
  simp only [CircleCalculus.horizontal, LinearMap.sub_apply, LinearMap.comp_apply,
    CircleCalculus.contract_contract, map_zero, sub_zero, Submodule.coe_sub]
  refine (ContinuousAlternatingMap.sub_apply _ _ _).trans (sub_eq_self.mpr ?_)
  exact (FibreData.wedgeForm_one_frame hF' hF0 _ 1 2).trans (by simp)

/-- **The equations of the invariant kernel.** The horizontal part of an invariant pair vanishes
at a point of the chart exactly if the derivative of `h` is that of `f` turned and the horizontal
components are closed and coclosed there. -/
theorem horizontalPart_chart_eq_zero_iff
    (hC : ((B.fibreData hβ).circleCalculus hF hΦ).IsStarInvariant)
    {v : valuedForms (𝓡 3) M W 1 × valuedForms (𝓡 3) M W 3}
    (hv : ((B.fibreData hβ).circleCalculus hF hΦ).liePair v = 0) {p : ℝ × ℂ}
    (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ)) :
    (((B.fibreData hβ).circleCalculus hF hΦ).horizontalPart v).1.1 (B.chart p) = 0 ∧
        (((B.fibreData hβ).circleCalculus hF hΦ).horizontalPart v).2.1 (B.chart p) = 0 ↔
      (∀ η : ℂ, chartDeriv B Φ (chartFunction B
          (((B.fibreData hβ).circleCalculus hF hΦ).star 3 0 v.2).1) p ((0 : ℝ), η) =
        chartDeriv B Φ (chartValue B v.1.1 ((1 : ℝ), 0)) p ((0 : ℝ), Complex.I * η)) ∧
      chartDeriv B Φ (chartLift B v.1.1 Complex.I) p ((0 : ℝ), 1) =
        chartDeriv B Φ (chartLift B v.1.1 1) p ((0 : ℝ), Complex.I) ∧
      chartDeriv B Φ (chartLift B v.1.1 1) p ((0 : ℝ), 1) +
        chartDeriv B Φ (chartLift B v.1.1 Complex.I) p ((0 : ℝ), Complex.I) = 0 := by
  obtain ⟨F, hF', ho, hF0, c, hc, hF1, hF2⟩ := B.exists_frame_chart hβ hp
  have hF0' : F 0 = (B.fibreData hβ).field (B.chart p) :=
    hF0.trans (B.circleField_chart hβ hp).symm
  have hL0 : ((B.fibreData hβ).circleCalculus hF hΦ).lie 0 v.1 = 0 := congrArg Prod.fst hv
  have hLh : ((B.fibreData hβ).circleCalculus hF hΦ).lieZero
      (((B.fibreData hβ).circleCalculus hF hΦ).star 3 0 v.2) = 0 := by
    rw [hC.lieZero_star, show ((B.fibreData hβ).circleCalculus hF hΦ).lie 2 v.2 = 0 from
      congrArg Prod.snd hv, map_zero]
  exact forall_equations_iff_of_frame hβ v.1.2
    (((B.fibreData hβ).circleCalculus hF hΦ).star 3 0 v.2).2
    (((B.fibreData hβ).circleCalculus hF hΦ).contract 1
      (((B.fibreData hβ).circleCalculus hF hΦ).star 1 2 v.1)).2 hp
    (fun u => (lie_chart hβ hF hΦ v.1 hp u).symm.trans (by rw [hL0]; rfl))
    ((lieZero_chart hβ hF hΦ _ hp).symm.trans (by rw [hLh]; rfl))
    (fun u q hq => chartValue_contract_star hβ hF hΦ v.1 u hq) hc hF0 hF1 hF2 _ _
    (fun i => (horizontalPart_one_frame hβ hF hΦ v hLh hF' ho i).trans
      (congrArg (· - _) (horizontal_frame hβ hF hΦ v.1 hL0 hF' ho hF0' i)))
    (horizontalPart_three_frame hβ hF hΦ v hF' hF0')

end Gauge.SeifertFlow

end
