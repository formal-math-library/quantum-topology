/-
Holomorphic disks for the complex structure of a complex manifold, read in charts.
-/
import Canon.HeegaardFloer.Holomorphic.Moduli
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Conformal

/-!
# Holomorphic disks for a complex structure

For multiplication by `i` on the tangent spaces of a complex manifold a disk is holomorphic
exactly when it is, in the charts of the manifold, complex differentiable in the open disk.

## Main results

* `HeegaardFloer.StandardDisk.differentiableAt_chartAt_comp`: a holomorphic disk is complex
  differentiable in every chart; `differentiableAt_chartAt_comp_of_eq` is the same at the points
  where a path of almost complex structures is the complex structure.
* `HeegaardFloer.StandardDisk.isHolomorphicDisk_of_differentiableAt`: a disk that is complex
  differentiable in the charts is holomorphic.
-/

open Metric Complex Filter

open scoped Manifold ContDiff Topology

noncomputable section

namespace HeegaardFloer

namespace StandardDisk

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

/-- Multiplication by `i` on every tangent space, the same for all parameters. -/
abbrev smulI : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
  fun _ _ => ((I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ : E →L[ℝ] E)

/-- The derivative of a map of the plane into a manifold is that of its expression in the chart
at the image. -/
theorem hasFDerivAt_chartAt_comp {u : ℂ → X} {z : ℂ}
    (h : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z) {L : ℂ →L[ℝ] E}
    (hL : L = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z) :
    HasFDerivAt (fun w => chartAt E (u z) (u w)) L z := by
  subst hL
  have := h.hasMFDerivAt.2
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
    modelWithCornersSelf_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe_symm, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
    OpenPartialHomeomorph.refl_symm, Function.comp_id, Function.id_comp, Set.range_id] at this
  exact hasFDerivWithinAt_univ.1 this

/-- A disk that is holomorphic for a path of endomorphisms is complex differentiable in every
chart at a point of the open disk at whose image the path is multiplication by `i`. -/
theorem differentiableAt_chartAt_comp_of_eq [IsManifold 𝓘(ℂ, E) ω X]
    {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {u : C(closedBall (0 : ℂ) 1, X)} (h : IsHolomorphicDisk 𝓘(ℝ, E) J u) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1)
    (hJ : ∀ v : E, J (stripCoordinate z) (diskExtension u z) v = Complex.I • v) {c : X}
    (hc : diskExtension u z ∈ (chartAt E c).source) :
    DifferentiableAt ℂ (fun w => chartAt E c (diskExtension u w)) z := by
  have hnhds : ball (0 : ℂ) 1 ∈ 𝓝 z := isOpen_ball.mem_nhds hz
  have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) z :=
    ((h.1 z hz).contMDiffAt hnhds).mdifferentiableAt (by simp)
  set L : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) z with hL
  have hd : HasFDerivAt _ L z := hasFDerivAt_chartAt_comp hmd hL
  have hCR : L Complex.I = Complex.I • L 1 := (h.2 z hz).trans (hJ _)
  have hg : DifferentiableAt ℂ (fun w => chartAt E (diskExtension u z) (diskExtension u w)) z :=
    differentiableAt_complex_iff_differentiableAt_real.2
      ⟨hd.differentiableAt, by rw [hd.fderiv]; exact hCR⟩
  have hcomp := (ComplexStructurePath.differentiableAt_chartAt_comp_symm hc).comp z hg
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hmd.continuousAt.eventually
    ((chartAt E (diskExtension u z)).open_source.mem_nhds (mem_chart_source E _))] with w hw
  simp only [Function.comp_apply, (chartAt E (diskExtension u z)).left_inv hw]

/-- A disk that is holomorphic for the complex structure is complex differentiable in every
chart at every point of the open disk that it sends into the chart. -/
theorem differentiableAt_chartAt_comp [IsManifold 𝓘(ℂ, E) ω X]
    {u : C(closedBall (0 : ℂ) 1, X)} (h : IsHolomorphicDisk 𝓘(ℝ, E) smulI u) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) {c : X} (hc : diskExtension u z ∈ (chartAt E c).source) :
    DifferentiableAt ℂ (fun w => chartAt E c (diskExtension u w)) z :=
  differentiableAt_chartAt_comp_of_eq h hz (fun _ => rfl) hc

/-- A disk that is complex differentiable, near every point of the open disk, in the chart at
the image of the point is holomorphic for the complex structure. -/
theorem isHolomorphicDisk_of_differentiableAt [CompleteSpace E]
    {u : C(closedBall (0 : ℂ) 1, X)} [IsManifold 𝓘(ℝ, E) ∞ X]
    (h : ∀ z ∈ ball (0 : ℂ) 1, ∀ᶠ w in 𝓝 z,
      DifferentiableAt ℂ (fun w => chartAt E (diskExtension u z) (diskExtension u w)) w) :
    IsHolomorphicDisk 𝓘(ℝ, E) smulI u := by
  have hcont : ∀ z ∈ ball (0 : ℂ) 1, ContinuousAt (diskExtension u) z := fun z hz => by
    have hc : ContinuousOn (diskExtension u) (closedBall 0 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact u.continuous.congr fun w => by
        simp [Set.domRestrict_apply, diskExtension, w.2]
    exact hc.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
  have hsm : ∀ z ∈ ball (0 : ℂ) 1, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension u) z := by
    intro z hz
    rw [contMDiffAt_iff_target]
    refine ⟨hcont z hz, ContDiffAt.contMDiffAt ?_⟩
    obtain ⟨s, hs, hso, hzs⟩ := _root_.eventually_nhds_iff.1 (h z hz)
    have ha : AnalyticAt ℂ (fun w => chartAt E (diskExtension u z) (diskExtension u w)) z :=
      (show DifferentiableOn ℂ _ s from fun w hw => (hs w hw).differentiableWithinAt).analyticAt
        (hso.mem_nhds hzs)
    simpa [extChartAt, Function.comp_def] using
      (ha.contDiffAt (n := (⊤ : ℕ∞))).restrict_scalars ℝ
  refine ⟨fun z hz => (hsm z hz).contMDiffWithinAt, fun z hz => ?_⟩
  set L : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) z with hL
  have hd : HasFDerivAt _ L z :=
    hasFDerivAt_chartAt_comp ((hsm z hz).mdifferentiableAt (by simp)) hL
  have hc := differentiableAt_complex_iff_differentiableAt_real.1 (h z hz).self_of_nhds
  rw [hd.fderiv] at hc
  exact hc.2

end StandardDisk

end HeegaardFloer
