/-
The pullback of a connection form along a map, and its curvature.
-/
import Canon.Lemmas.Disproofs.HitchinConnection.ChartForm
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# Pullbacks of a connection form

## Main results

* `FurtherTheory.Faithful.fderiv_pullForm_sub_of_map`: the curvature of the pullback of a connection
  form along a map from a vector space.
* `FurtherTheory.Faithful.exists_hasFDerivAt_pullForm_sub`: the pullbacks of two connection forms
  along maps that pull their curvatures back to the same form differ by the differential of a
  function.
-/

open Set Filter Module QuantumRep.SUn Disproofs
open scoped Manifold Topology ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {F P V W : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace P] [ChartedSpace F P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {θ : Π p : P, TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ}

/-- The pullback of a one-form at a point depends only on the map near the point. -/
theorem form_mfderiv_congr {H N : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ V H}
    [TopologicalSpace N] [ChartedSpace H N] {g g' : N → P} {x : N} (h : g =ᶠ[𝓝 x] g')
    (v : TangentSpace J x) :
    θ (g x) (mfderiv J 𝓘(ℝ, F) g x v) = θ (g' x) (mfderiv J 𝓘(ℝ, F) g' x v) := by
  rw [h.mfderiv_eq, h.self_of_nhds]

/-- The pullback of a one-form to a vector space depends only on the map near the point. -/
theorem pullForm_congr {s s' : V → P} {y : V} (h : s =ᶠ[𝓝 y] s') :
    pullForm θ s y = pullForm θ s' y :=
  ContinuousLinearMap.ext fun v => form_mfderiv_congr (J := 𝓘(ℝ, V)) h v

/-- The pullback of a one-form along a composition. -/
theorem pullForm_comp {s : W → P} {f : V → W} {y : V}
    (hs : MDifferentiableAt 𝓘(ℝ, W) 𝓘(ℝ, F) s (f y)) (hf : DifferentiableAt ℝ f y) :
    pullForm θ (s ∘ f) y = (pullForm θ s (f y)).comp (fderiv ℝ f y) := by
  rw [pullForm, (hs.hasMFDerivAt.comp y hf.hasFDerivAt.hasMFDerivAt).mfderiv]
  rfl

/-- The pullback of a field of bilinear forms along a map. -/
def pullTwoForm (Ω : Π p : P, TangentSpace 𝓘(ℝ, F) p → TangentSpace 𝓘(ℝ, F) p → ℝ) (s : V → P)
    (y v w : V) : ℝ :=
  Ω (s y) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, F) s y v) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, F) s y w)

section TwoForm

variable {Ω : Π p : P, TangentSpace 𝓘(ℝ, F) p → TangentSpace 𝓘(ℝ, F) p → ℝ}

/-- The pullback of bilinear forms at a point depends only on the map near the point. -/
theorem pullTwoForm_congr {s s' : V → P} {y : V} (h : s =ᶠ[𝓝 y] s') :
    pullTwoForm Ω s y = pullTwoForm Ω s' y := by
  have h1 := h.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, F))
  have h2 := h.self_of_nhds
  funext v w
  rw [pullTwoForm, pullTwoForm, h1, h2]

/-- The pullback of bilinear forms along a composition. -/
theorem pullTwoForm_comp {s : W → P} {f : V → W} {y : V}
    (hs : MDifferentiableAt 𝓘(ℝ, W) 𝓘(ℝ, F) s (f y)) (hf : DifferentiableAt ℝ f y) (v w : V) :
    pullTwoForm Ω (s ∘ f) y v w = pullTwoForm Ω s (f y) (fderiv ℝ f y v) (fderiv ℝ f y w) := by
  rw [pullTwoForm, (hs.hasMFDerivAt.comp y hf.hasFDerivAt.hasMFDerivAt).mfderiv]
  rfl

end TwoForm

variable [IsManifold 𝓘(ℝ, F) ∞ P]

/-- A smooth map read in the chart at its value at a point. -/
theorem eventually_chart {s : V → P} {y : V}
    (hs : ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, F) ∞ s z) :
    ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ (fun z => chartAt F (s y) (s z)) z ∧
      MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) (chartAt F (s y)).symm (chartAt F (s y) (s z)) ∧
        s =ᶠ[𝓝 z] (chartAt F (s y)).symm ∘ fun z => chartAt F (s y) (s z) := by
  set e := chartAt F (s y)
  have h0 : ∀ᶠ z in 𝓝 y, s z ∈ e.source :=
    hs.self_of_nhds.continuousAt (e.open_source.mem_nhds (mem_chart_source F _))
  filter_upwards [hs, h0.eventually_nhds] with z hz hze
  refine ⟨contMDiffAt_iff_contDiffAt.1 ((contMDiffOn_chart.contMDiffAt
    (e.open_source.mem_nhds hze.self_of_nhds)).comp z hz), ?_, ?_⟩
  · exact ((contMDiffOn_chart_symm (n := ∞)).contMDiffAt
      (e.open_target.mem_nhds (e.map_source hze.self_of_nhds))).mdifferentiableAt (by simp)
  · filter_upwards [hze] with w hw
    exact (e.left_inv hw).symm

variable [FiniteDimensional ℝ F] [T2Space P]
  (hθ : ∀ X : Π p : P, TangentSpace 𝓘(ℝ, F) p,
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F).tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle 𝓘(ℝ, F) P)) →
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ fun p => θ p (X p))
include hθ

/-- A smooth one-form read in the chart at a point. -/
theorem contDiffAt_pullForm_chart (p : P) :
    ContDiffAt ℝ ∞ (pullForm θ (chartAt F p).symm) (chartAt F p p) :=
  (contDiffOn_pullForm hθ contMDiffOn_chart contMDiffOn_chart_symm).contDiffAt
    ((chartAt F p).open_target.mem_nhds ((chartAt F p).map_source (mem_chart_source F p)))

/-- The pullback of a smooth one-form along a smooth map is smooth. -/
theorem contDiffAt_pullForm {s : V → P} {y : V}
    (hs : ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, F) ∞ s z) : ContDiffAt ℝ ∞ (pullForm θ s) y := by
  have h := eventually_chart hs
  refine ContDiffAt.congr_of_eventuallyEq (ContDiffAt.clm_comp
    ((contDiffAt_pullForm_chart hθ (s y)).comp y h.self_of_nhds.1)
    (h.self_of_nhds.1.fderiv_right (m := ∞) (by simp))) ?_
  filter_upwards [h] with z hz
  exact (pullForm_congr hz.2.2).trans (pullForm_comp hz.2.1 (hz.1.differentiableAt (by simp)))

/-- **The curvature of a pullback.** -/
theorem fderiv_pullForm_sub_of_map
    {Ω : Π p : P, TangentSpace 𝓘(ℝ, F) p → TangentSpace 𝓘(ℝ, F) p → ℝ}
    (hΩ : HasCurvatureForm 𝓘(ℝ, F) θ Ω) {s : V → P} {y : V}
    (hs : ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, F) ∞ s z) (v w : V) :
    fderiv ℝ (pullForm θ s) y v w - fderiv ℝ (pullForm θ s) y w v =
      -(2 * Real.pi) * pullTwoForm Ω s y v w := by
  have h := eventually_chart hs
  obtain ⟨h1, h2, h3⟩ := h.self_of_nhds
  set e := chartAt F (s y)
  set f := fun z => e (s z)
  have h4 : DifferentiableAt ℝ f y := h1.differentiableAt (by simp)
  have h5 := ((((contDiffAt_pullForm_chart hθ (s y)).differentiableAt (by simp)).hasFDerivAt.comp y
    h4.hasFDerivAt).clm_comp
      ((h1.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt).fderiv
  have h6 : pullForm θ s =ᶠ[𝓝 y] fun z => ((pullForm θ e.symm ∘ f) z).comp (fderiv ℝ f z) := by
    filter_upwards [h] with z hz
    exact (pullForm_congr hz.2.2).trans (pullForm_comp hz.2.1 (hz.1.differentiableAt (by simp)))
  have h7 : ∀ v w, fderiv ℝ (pullForm θ s) y v w =
      pullForm θ e.symm (f y) (fderiv ℝ (fderiv ℝ f) y v w) +
        fderiv ℝ (pullForm θ e.symm) (f y) (fderiv ℝ f y v) (fderiv ℝ f y w) := fun v w => by
    rw [h6.fderiv_eq, h5]
    rfl
  have h8 : IsSymmSndFDerivAt ℝ f y := h1.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)
  rw [pullTwoForm_congr h3, pullTwoForm_comp (f := f) h2 h4, h7, h7, h8 v w,
    add_sub_add_left_eq_sub]
  exact fderiv_pullForm_sub hθ (contMDiffOn_chart (n := ∞)) (contMDiffOn_chart_symm (n := ∞)) hΩ
    (e.map_source (mem_chart_source F (s y))) _ _

/-- The pullbacks of two connection forms along maps that pull their curvatures back to the same
form differ by the differential of a smooth function. -/
theorem exists_hasFDerivAt_pullForm_sub {P' : Type*} [TopologicalSpace P'] [ChartedSpace F P']
    [IsManifold 𝓘(ℝ, F) ∞ P'] [T2Space P'] {θ' : Π p : P', TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ}
    (hθ' : ∀ X : Π p : P', TangentSpace 𝓘(ℝ, F) p,
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F).tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle 𝓘(ℝ, F) P')) →
        ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ fun p => θ' p (X p))
    {Ω : Π p : P, TangentSpace 𝓘(ℝ, F) p → TangentSpace 𝓘(ℝ, F) p → ℝ}
    {Ω' : Π p : P', TangentSpace 𝓘(ℝ, F) p → TangentSpace 𝓘(ℝ, F) p → ℝ}
    (hΩ : HasCurvatureForm 𝓘(ℝ, F) θ Ω) (hΩ' : HasCurvatureForm 𝓘(ℝ, F) θ' Ω')
    {s : V → P} {s' : V → P'} {y : V}
    (hs : ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, F) ∞ s z)
    (hs' : ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, F) ∞ s' z)
    (h : ∀ᶠ z in 𝓝 y, pullTwoForm Ω s z = pullTwoForm Ω' s' z) :
    ∃ f : V → ℝ, ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ f z ∧
      HasFDerivAt f (pullForm θ s z - pullForm θ' s' z) z := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hs.eventually_nhds.and (hs'.eventually_nhds.and h))
  set β : V → V →L[ℝ] ℝ := fun z => pullForm θ s z - pullForm θ' s' z with hβ
  have h1 : ∀ z ∈ Metric.ball y r, ContDiffAt ℝ ∞ β z := fun z hz =>
    (contDiffAt_pullForm hθ (hball z hz).1).sub (contDiffAt_pullForm hθ' (hball z hz).2.1)
  obtain ⟨f, hf⟩ := (convex_ball y r).exists_forall_hasFDerivAt_of_fderiv_symmetric
    Metric.isOpen_ball (fun z hz => ((h1 z hz).differentiableAt (by simp)).differentiableWithinAt)
    fun z hz v w => by
      have h2 := fderiv_pullForm_sub_of_map hθ hΩ (hball z hz).1 v w
      have h3 := fderiv_pullForm_sub_of_map hθ' hΩ' (hball z hz).2.1 v w
      rw [(hball z hz).2.2] at h2
      rw [hβ, fderiv_fun_sub ((contDiffAt_pullForm hθ (hball z hz).1).differentiableAt (by simp))
        ((contDiffAt_pullForm hθ' (hball z hz).2.1).differentiableAt (by simp))]
      simp only [sub_apply]
      linarith
  refine ⟨f, ?_⟩
  filter_upwards [Metric.ball_mem_nhds y hr] with z hz
  refine ⟨?_, hf z hz⟩
  refine ContDiffOn.contDiffAt (s := Metric.ball y r) ?_ (Metric.isOpen_ball.mem_nhds hz)
  rw [contDiffOn_infty_iff_fderiv_of_isOpen Metric.isOpen_ball]
  refine ⟨fun z hz => (hf z hz).differentiableAt.differentiableWithinAt, fun z hz => ?_⟩
  exact ((h1 z hz).contDiffWithinAt).congr (fun w hw => (hf w hw).fderiv) (hf z hz).fderiv

end FurtherTheory.Faithful
