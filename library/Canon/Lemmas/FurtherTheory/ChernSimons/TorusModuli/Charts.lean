/-
Manifold structures carried over from the flat torus.
-/
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Manifold.DifferentialForm.Basic

/-!
# Spaces homeomorphic to the flat torus

A homeomorphism with the flat two-torus carries its charts over.  In these charts it is smooth
both ways with the identity as derivative, and forms with constant coefficients are smooth and
closed.

## Main definitions

* `FurtherTheory.ChernSimons.TorusModuli.charts`: the charts.
* `FurtherTheory.ChernSimons.TorusModuli.constForm`: the forms with constant coefficients.
-/

open Set Filter
open scoped Manifold ContDiff Topology
open Manifold (FlatTorus)

noncomputable section

namespace FurtherTheory.ChernSimons.TorusModuli

variable {M : Type} [TopologicalSpace M] (e : M ≃ₜ FlatTorus 2)

/-- The charts of the torus read through a homeomorphism. -/
@[implicit_reducible]
def charts : ChartedSpace (EuclideanSpace ℝ (Fin 2)) M where
  atlas := (fun c => e.toOpenPartialHomeomorph.trans c) ''
    atlas (EuclideanSpace ℝ (Fin 2)) (FlatTorus 2)
  chartAt x := e.toOpenPartialHomeomorph.trans (chartAt _ (e x))
  mem_chart_source x := ⟨trivial, mem_chart_source (EuclideanSpace ℝ (Fin 2)) (e x)⟩
  chart_mem_atlas x := ⟨_, chart_mem_atlas _ (e x), rfl⟩

/-- They form a smooth atlas. -/
theorem isManifold_charts : @IsManifold ℝ _ _ _ _ _ _ (𝓡 2) ∞ M _ (charts e) := by
  let _ := charts e
  refine @IsManifold.mk ℝ _ _ _ _ _ _ (𝓡 2) ∞ M _ _ ⟨?_⟩
  rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
  have h : (e.toOpenPartialHomeomorph.trans c).symm.trans (e.toOpenPartialHomeomorph.trans c') =
      c.symm.trans c' := by
    refine OpenPartialHomeomorph.ext _ _ (fun x => ?_) (fun x => ?_) ?_
    · simp
    · simp
    · ext x
      simp
  rw [h]
  exact HasGroupoid.compatible hc hc'

/-- The charts are those of the torus at the image. -/
theorem extChartAt_charts (x : M) :
    letI := charts e
    ⇑(extChartAt (𝓡 2) x) = extChartAt (𝓡 2) (e x) ∘ e ∧
      ⇑(extChartAt (𝓡 2) x).symm = e.symm ∘ (extChartAt (𝓡 2) (e x)).symm ∧
      (extChartAt (𝓡 2) x).source = e ⁻¹' (extChartAt (𝓡 2) (e x)).source ∧
      (extChartAt (𝓡 2) x).target = (extChartAt (𝓡 2) (e x)).target := by
  let _ := charts e
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [extChartAt_source, extChartAt_source]
    show (e.toOpenPartialHomeomorph.trans (chartAt _ (e x))).source = _
    simp
  · ext z
    show z ∈ ((e.toOpenPartialHomeomorph.trans (chartAt _ (e x))).extend (𝓡 2)).target ↔ _
    simp

/-- The inverse of the homeomorphism has the identity as derivative. -/
theorem hasMFDerivAt_charts_symm (y : FlatTorus 2) :
    letI := charts e
    HasMFDerivAt (𝓡 2) (𝓡 2) e.symm y (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
  let _ := charts e
  refine ⟨e.symm.continuous.continuousAt, ?_⟩
  obtain ⟨h1, -, -, -⟩ := extChartAt_charts e (e.symm y)
  refine (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_extChartAt_target (I := 𝓡 2) y).mem_nhds
      (mem_extChartAt_target y))] with z hz
    simp only [writtenInExtChartAt, Function.comp_apply, h1, Homeomorph.apply_symm_apply]
    exact (extChartAt (𝓡 2) y).right_inv hz
  · simp only [writtenInExtChartAt, Function.comp_apply, h1, Homeomorph.apply_symm_apply]
    exact congrArg _ ((extChartAt (𝓡 2) y).left_inv (mem_extChartAt_source _))

/-- The inverse is smooth. -/
theorem contMDiff_charts_symm :
    letI := charts e
    ContMDiff (𝓡 2) (𝓡 2) ∞ e.symm := by
  let _ := charts e
  intro y
  refine contMDiffAt_iff.2 ⟨e.symm.continuous.continuousAt, ?_⟩
  obtain ⟨h1, -, -, -⟩ := extChartAt_charts e (e.symm y)
  refine contDiffWithinAt_id.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_extChartAt_target (I := 𝓡 2) y).mem_nhds
      (mem_extChartAt_target y))] with z hz
    simp only [Function.comp_apply, h1, Homeomorph.apply_symm_apply]
    exact (extChartAt (𝓡 2) y).right_inv hz
  · simp only [Function.comp_apply, h1, Homeomorph.apply_symm_apply]
    exact congrArg _ ((extChartAt (𝓡 2) y).left_inv (mem_extChartAt_source _))

/-- The homeomorphism is smooth. -/
theorem contMDiff_charts :
    letI := charts e
    ContMDiff (𝓡 2) (𝓡 2) ∞ e := by
  let _ := charts e
  intro x
  refine contMDiffAt_iff.2 ⟨e.continuous.continuousAt, ?_⟩
  obtain ⟨h1, h2, -, -⟩ := extChartAt_charts e x
  refine contDiffWithinAt_id.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_extChartAt_target (I := 𝓡 2) (e x)).mem_nhds
      (show extChartAt (𝓡 2) x x ∈ _ by rw [h1]; exact mem_extChartAt_target (e x)))] with z hz
    simp only [Function.comp_apply, h2, Homeomorph.apply_symm_apply]
    exact (extChartAt (𝓡 2) (e x)).right_inv hz
  · simp only [Function.comp_apply, h1, h2, Homeomorph.apply_symm_apply]
    exact congrArg _ ((extChartAt (𝓡 2) (e x)).left_inv (mem_extChartAt_source _))

/-- The form with constant coefficients. -/
def constForm {k : ℕ} (η : EuclideanSpace ℝ (Fin 2) [⋀^Fin k]→L[ℝ] ℝ) (x : M) :
    letI := charts e
    TangentSpace (𝓡 2) x [⋀^Fin k]→L[ℝ] ℝ :=
  η

/-- In every chart a form with constant coefficients is constant. -/
theorem formInChartB_constForm {k : ℕ} (η : EuclideanSpace ℝ (Fin 2) [⋀^Fin k]→L[ℝ] ℝ) (x₀ : M)
    {z : EuclideanSpace ℝ (Fin 2)} :
    letI := charts e
    haveI := isManifold_charts e
    z ∈ (extChartAt (𝓡 2) x₀).target →
      Manifold.formInChartB (𝓡 2) x₀ (constForm e η) z = η := by
  let _ := charts e
  have := isManifold_charts e
  intro hz
  set q := (extChartAt (𝓡 2) x₀).symm z with hq
  have hs : q ∈ (extChartAt (𝓡 2) x₀).source := (extChartAt (𝓡 2) x₀).map_target hz
  have ht : tangentCoordChange (𝓡 2) x₀ q q =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    obtain ⟨h1, h2, h3, -⟩ := extChartAt_charts e x₀
    obtain ⟨k1, -, -, -⟩ := extChartAt_charts e q
    rw [h3] at hs
    refine Eq.trans ?_ (FlatTorus.tangentCoordChange_eq_id (x := e x₀) (y := e q) (z := e q) hs
      (mem_extChartAt_source _))
    rw [tangentCoordChange_def, tangentCoordChange_def, h1, h2, k1]
    congr 1
    funext w
    simp
  show η.compContinuousLinearMap (tangentCoordChange (𝓡 2) x₀ q q) = η
  rw [ht]
  ext v
  rfl

/-- A form with constant coefficients is smooth. -/
theorem isSmoothForm_constForm {k : ℕ} (η : EuclideanSpace ℝ (Fin 2) [⋀^Fin k]→L[ℝ] ℝ) :
    letI := charts e
    haveI := isManifold_charts e
    Manifold.IsSmoothForm (𝓡 2) (constForm e η) :=
  letI := charts e
  haveI := isManifold_charts e
  fun x₀ => contDiffOn_const.congr fun _ hz => formInChartB_constForm e η x₀ hz

/-- A form with constant coefficients is closed. -/
theorem extDeriv_constForm {k : ℕ} (η : EuclideanSpace ℝ (Fin 2) [⋀^Fin k]→L[ℝ] ℝ) :
    letI := charts e
    haveI := isManifold_charts e
    Manifold.extDeriv (𝓡 2) (constForm e η) = 0 := by
  let _ := charts e
  have := isManifold_charts e
  funext x
  have hev : Manifold.formInChartB (𝓡 2) x (constForm e η) =ᶠ[𝓝 (extChartAt (𝓡 2) x x)]
      fun _ => η :=
    Filter.eventually_of_mem (extChartAt_target_mem_nhds x) fun z hz =>
      formInChartB_constForm e η x hz
  show extDerivWithin (Manifold.formInChartB (𝓡 2) x (constForm e η)) (range (𝓡 2))
    (extChartAt (𝓡 2) x x) = 0
  rw [modelWithCornersSelf_coe, range_id, extDerivWithin_univ, hev.extDeriv_eq]
  ext v
  simp [_root_.extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

end FurtherTheory.ChernSimons.TorusModuli
