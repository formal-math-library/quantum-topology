/-
Closed two-forms on a cylinder over a closed three-manifold.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.Analysis.ParametricInterval
import Canon.Lemmas.FurtherProofs.PropertyP.Index.CylinderFrame
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The integral in time of a function on a cylinder

* `FurtherProofs.PropertyP.contMDiff_integral_time`: the integral in time of a smooth function on
  a cylinder is smooth.
-/

open Set MeasureTheory Manifold
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear
  NormedShortcuts.real NormedShortcuts.complex NormedShortcuts.realComplex

noncomputable section

namespace FurtherProofs.PropertyP

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N]
  {g g' : ℝ × N → ℍ[ℝ]}

/-- The integral in time of a smooth function on a cylinder is smooth. -/
theorem contMDiff_integral_time (hg : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ g) :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × N => ∫ s in (0 : ℝ)..p.1, g (s, p.2) := by
  rintro ⟨t₀, y₀⟩
  set φ := extChartAt I y₀
  have hT : IsOpen φ.target := isOpen_extChartAt_target_of_boundaryless y₀
  -- the integral over `[0, 1]` of the function on the scaled interval, in a chart
  set L : ULift.{u} ℍ[ℝ] ≃L[ℝ] ℍ[ℝ] := ContinuousLinearEquiv.ulift
  have hmap : ContMDiffOn 𝓘(ℝ, (ℝ × E) × ℝ) (𝓘(ℝ).prod I) ∞
      (fun q : (ℝ × E) × ℝ => (q.1.1 * q.2, φ.symm q.1.2)) ((univ ×ˢ φ.target) ×ˢ univ) :=
    ((contDiff_fst.fst.mul contDiff_snd).contMDiff.contMDiffOn).prodMk
      ((contMDiffOn_extChartAt_symm y₀).comp contDiff_fst.snd.contMDiff.contMDiffOn
        fun q hq => hq.1.2)
  have hint : ContDiffOn ℝ ∞ (fun p : ℝ × E =>
      L (∫ s in (0 : ℝ)..1, L.symm (p.1 • g (p.1 * s, φ.symm p.2)))) (univ ×ˢ φ.target) :=
    L.contDiff.comp_contDiffOn (ParametricInterval.contDiffOn_integral (isOpen_univ.prod hT)
      (f := fun q : (ℝ × E) × ℝ => L.symm (q.1.1 • g (q.1.1 * q.2, φ.symm q.1.2)))
      (L.symm.contDiff.comp_contDiffOn (contDiff_fst.fst.contDiffOn.smul
        (contMDiffOn_iff_contDiffOn.1 (hg.comp_contMDiffOn hmap)))))
  have hchart : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, ℝ × E) ∞ (fun p : ℝ × N => (p.1, φ p.2))
      (univ ×ˢ (chartAt H y₀).source) :=
    contMDiff_fst.contMDiffOn.prodMk_space ((contMDiffOn_extChartAt (x := y₀)).comp
      contMDiff_snd.contMDiffOn fun p hp => hp.2)
  have hsrc : ∀ y ∈ (chartAt H y₀).source, y ∈ φ.source := fun y hy => by
    rwa [extChartAt_source]
  refine ((hint.contMDiffOn.comp hchart fun p hp =>
    ⟨trivial, φ.map_source (hsrc _ hp.2)⟩).congr fun p hp => ?_).contMDiffAt
      ((isOpen_univ.prod (chartAt H y₀).open_source).mem_nhds ⟨trivial, mem_chart_source _ y₀⟩)
  simp only [Function.comp_apply, φ.left_inv (hsrc _ hp.2)]
  have hc : Continuous fun s => L.symm (p.1 • g (p.1 * s, p.2)) := by
    have := hg.continuous
    fun_prop
  refine Eq.trans ?_ ((L : ULift.{u} ℍ[ℝ] →L[ℝ] ℍ[ℝ]).intervalIntegral_comp_comm
    (hc.intervalIntegrable 0 1))
  refine Eq.trans ?_ (intervalIntegral.integral_congr fun s _ => (L.apply_symm_apply _).symm)
  rw [intervalIntegral.integral_smul,
    intervalIntegral.smul_integral_comp_mul_left (f := fun s => g (s, p.2)), mul_zero, mul_one]

end FurtherProofs.PropertyP
