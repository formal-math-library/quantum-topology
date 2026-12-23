/-
Two-forms on pairs of points given in the coordinates of one chart.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Interface
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# Forms on pairs in the coordinates of one chart

A family of alternating maps on the coordinates of two points in one chart gives the two-form on
pairs with that reading.  A form with smooth reading in one chart is smooth read in every chart at
the corresponding points.  Its pull-back to polar coordinates is smooth across depth zero in both
directions, and on the face it vanishes once one vector is vertical.

## Main definitions

* `Gauge.AxelrodSinger.chartPairForm`: the form with a given reading.

## Main results

* `Gauge.AxelrodSinger.formInChartB_chartPairForm`: its reading.
* `Gauge.AxelrodSinger.contDiffOn_formInChartB_of_chart`: smoothness in every chart from one.
* `Gauge.AxelrodSinger.pullback_chartPair_eq`, `contDiffOn_pullback_chartPair`,
  `pullback_chartPair_face`: the polar coordinates.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

section General

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- A form is the pull-back by a chart of its reading, on the domain of the chart. -/
theorem pullback_extChartAt_formInChartB (c : N)
    (η : (x : N) → TangentSpace J x [⋀^Fin k]→L[ℝ] V) {y : N}
    (hy : y ∈ (extChartAt J c).source) :
    Manifold.pullback J 𝓘(ℝ, F) (extChartAt J c) (Manifold.formInChartB J c η) y = η y := by
  have hy' : y ∈ (chartAt H c).source := by rwa [← extChartAt_source (I := J)]
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (Manifold.pullback_apply _ _ y v).trans ?_
  refine (Manifold.formInChart_apply c η (extChartAt J c y) _).trans ?_
  rw [(extChartAt J c).left_inv hy, Manifold.mfderiv_extChartAt_eq_tangentCoordChange hy']
  refine congrArg (η y) (funext fun i => ?_)
  exact (tangentCoordChange_comp (I := J) ⟨⟨mem_extChartAt_source (I := J) y, hy⟩,
    mem_extChartAt_source (I := J) y⟩).trans
      (tangentCoordChange_self (I := J) (mem_extChartAt_source (I := J) y))

/-- **A form with smooth reading in one chart is smooth read in every chart** at the points whose
coordinates in the first one lie in the open set of smoothness. -/
theorem contDiffOn_formInChartB_of_chart (c : N)
    {η : (x : N) → TangentSpace J x [⋀^Fin k]→L[ℝ] V} {O : Set F} (hO : IsOpen O)
    (h : ContDiffOn ℝ ∞ (Manifold.formInChartB J c η) O) (p₀ : N) {S : Set N}
    (hS : ∀ y ∈ S, y ∈ (extChartAt J c).source ∧ extChartAt J c y ∈ O) :
    ContDiffOn ℝ ∞ (Manifold.formInChartB J p₀ η)
      ((extChartAt J p₀).target ∩ (extChartAt J p₀).symm ⁻¹' S) := by
  rintro w ⟨hw, hwS⟩
  set y : N := (extChartAt J p₀).symm w
  obtain ⟨hy, hyO⟩ := hS y hwS
  have hev : ∀ᶠ x in 𝓝 y, ContMDiffAt J 𝓘(ℝ, F) ∞ (extChartAt J c) x := by
    filter_upwards [(isOpen_extChartAt_source (I := J) c).mem_nhds hy] with x hx
    exact contMDiffAt_extChartAt' (n := ∞) (by rwa [← extChartAt_source (I := J)])
  have heq := Manifold.formInChart_eventuallyEq_of_eventuallyEq (η := η)
    (η' := Manifold.pullback J 𝓘(ℝ, F) (extChartAt J c) (Manifold.formInChartB J c η)) y
    (mem_extChartAt_target y) (by
      rw [extChartAt_to_inv]
      filter_upwards [(isOpen_extChartAt_source (I := J) c).mem_nhds hy] with x hx
      exact (pullback_extChartAt_formInChartB c η hx).symm)
  have h1 : ContDiffWithinAt ℝ ∞ (Manifold.formInChartB J y η) (range J) (extChartAt J y y) := by
    refine ContDiffWithinAt.congr_of_eventuallyEq ?_ heq
      (heq.self_of_nhdsWithin (mem_range_self _))
    refine Manifold.contDiffWithinAt_formInChart_pullback hev ?_
    erw [Manifold.formInChart_modelSpace (I := 𝓘(ℝ, F))]
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id,
      extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
    exact ((h (extChartAt J c y) hyO).contDiffAt (hO.mem_nhds hyO)).contDiffWithinAt
  exact (Manifold.contDiffWithinAt_formInChart p₀ hw h1).mono fun z hz =>
    extChartAt_target_subset_range p₀ hz.1

end General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The two-form on pairs of points with the reading `Ω` in the chart at `(x₀, x₀)`, on the
domain of that chart. -/
def chartPairForm (x₀ : M)
    (Ω : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] V) :
    (z : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) z [⋀^Fin 2]→L[ℝ] V :=
  Manifold.pullback ((𝓡 3).prod (𝓡 3))
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    (extChartAt ((𝓡 3).prod (𝓡 3)) (x₀, x₀)) Ω

/-- The form given by `Ω` reads as `Ω` in its chart. -/
theorem formInChartB_chartPairForm (x₀ : M)
    (Ω : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] V)
    {w : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (h1 : w.1 ∈ (extChartAt (𝓡 3) x₀).target) (h2 : w.2 ∈ (extChartAt (𝓡 3) x₀).target) :
    Manifold.formInChartB ((𝓡 3).prod (𝓡 3)) (x₀, x₀) (chartPairForm x₀ Ω) w = Ω w := by
  set e := extChartAt ((𝓡 3).prod (𝓡 3)) (x₀, x₀) with he
  have hw : w ∈ e.target := by
    rw [he, extChartAt_prod]
    exact ⟨h1, h2⟩
  have hy : e.symm w ∈ e.source := e.map_target hw
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (Manifold.formInChart_apply (x₀, x₀) _ w v).trans ?_
  refine (Manifold.pullback_apply _ _ (e.symm w) _).trans ?_
  rw [e.right_inv hw, Manifold.mfderiv_extChartAt_eq_tangentCoordChange
    (by rwa [← extChartAt_source (I := (𝓡 3).prod (𝓡 3))])]
  refine congrArg (Ω w) (funext fun i => ?_)
  exact (tangentCoordChange_comp (I := (𝓡 3).prod (𝓡 3))
    ⟨⟨hy, mem_extChartAt_source (I := (𝓡 3).prod (𝓡 3)) _⟩, hy⟩).trans
      (tangentCoordChange_self (I := (𝓡 3).prod (𝓡 3)) hy)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The polar map of the model space is smooth. -/
theorem contDiff_polarMap :
    ContDiff ℝ ∞ (Manifold.polarMap : PolarSpace → _) := by
  unfold Manifold.polarMap
  fun_prop

variable {η : (z : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) z [⋀^Fin 2]→L[ℝ] V} {x₀ : M}

/-- **The pull-back to polar coordinates is that of the reading by the polar map**, the depth of
either sign. -/
theorem pullback_chartPair_eq {q : PolarSpace}
    (h1 : q.1 ∈ (extChartAt (𝓡 3) x₀).target)
    (h2 : (Manifold.polarMap q).2 ∈ (extChartAt (𝓡 3) x₀).target) :
    Manifold.pullback 𝓘(ℝ, PolarSpace) ((𝓡 3).prod (𝓡 3)) (chartPair x₀) η q =
      (Manifold.formInChartB ((𝓡 3).prod (𝓡 3)) (x₀, x₀) η
        (Manifold.polarMap q)).compContinuousLinearMap (fderiv ℝ Manifold.polarMap q) := by
  set e := extChartAt ((𝓡 3).prod (𝓡 3)) (x₀, x₀) with he
  have hw : Manifold.polarMap q ∈ e.target := by
    rw [he, extChartAt_prod]
    exact ⟨h1, h2⟩
  have hc : chartPair x₀ = e.symm ∘ Manifold.polarMap := by
    funext p
    rw [he, extChartAt_prod]
    rfl
  have hp : e.symm (Manifold.polarMap q) ∈ (chartAt (ModelProd (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) (x₀, x₀)).source := by
    rw [← extChartAt_source (I := (𝓡 3).prod (𝓡 3))]
    exact e.map_target hw
  have hd := mdifferentiableWithinAt_extChartAt_symm (I := (𝓡 3).prod (𝓡 3)) hw
  have hE := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange
    (I := (𝓡 3).prod (𝓡 3)) hp
  rw [← he, e.right_inv hw, ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hE
  rw [ModelWithCorners.range_eq_univ, mdifferentiableWithinAt_univ] at hd
  have hder : mfderiv 𝓘(ℝ, PolarSpace) ((𝓡 3).prod (𝓡 3)) (chartPair x₀) q =
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ((𝓡 3).prod (𝓡 3))
        e.symm (Manifold.polarMap q)).comp (fderiv ℝ Manifold.polarMap q) := by
    rw [hc, mfderiv_comp q hd
      (contDiff_polarMap.differentiable (by simp) q).mdifferentiableAt, mfderiv_eq_fderiv]
    rfl
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (Manifold.pullback_apply _ _ q v).trans ?_
  rw [hder, hE, hc]
  exact (Manifold.formInChart_apply (x₀, x₀) η (Manifold.polarMap q) _).symm

/-- **A form with smooth reading pulls back smoothly**, across depth zero. -/
theorem contDiffOn_pullback_chartPair
    {O : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))}
    (h : ContDiffOn ℝ ∞ (Manifold.formInChartB ((𝓡 3).prod (𝓡 3)) (x₀, x₀) η) O) :
    ContDiffOn ℝ ∞ (fun q : PolarSpace => show PolarSpace [⋀^Fin 2]→L[ℝ] V from
        Manifold.pullback 𝓘(ℝ, PolarSpace) ((𝓡 3).prod (𝓡 3)) (chartPair x₀) η q)
      {q | q.1 ∈ (extChartAt (𝓡 3) x₀).target ∧
        (Manifold.polarMap q).2 ∈ (extChartAt (𝓡 3) x₀).target ∧ Manifold.polarMap q ∈ O} :=
  (Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
    ((h.comp contDiff_polarMap.contDiffOn fun _ hq => hq.2.2).prodMk
      (contDiff_polarMap.fderiv_right (m := ∞) (by simp)).contDiffOn)).congr
        fun _ hq => pullback_chartPair_eq hq.1 hq.2.1

/-- **On the face the pull-back vanishes as soon as one vector is vertical.** -/
theorem pullback_chartPair_face {q : PolarSpace} (h1 : q.1 ∈ (extChartAt (𝓡 3) x₀).target)
    (h0 : q.2.1 = 0) {a b : PolarSpace} (hbr : b.2.1 = 0) (hb : b.1 = 0) :
    Manifold.pullback 𝓘(ℝ, PolarSpace) ((𝓡 3).prod (𝓡 3)) (chartPair x₀) η q ![a, b] = 0 := by
  rw [pullback_chartPair_eq h1 (by simpa [Manifold.polarMap, h0] using h1)]
  refine (ContinuousAlternatingMap.compContinuousLinearMap_apply _ _ _).trans
    (ContinuousAlternatingMap.map_coord_zero _ (1 : Fin 2) ?_)
  have hd : fderiv ℝ Manifold.polarMap q b = (b.1, b.1 + (q.2.1 • b.2.2 + b.2.1 • q.2.2)) := by
    have := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).fst.smul (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).snd))
    rw [show fderiv ℝ Manifold.polarMap q = _ from this.fderiv]
    rfl
  show fderiv ℝ Manifold.polarMap q b = 0
  rw [hd]
  simp [h0, hbr, hb]

end Gauge.AxelrodSinger

end
