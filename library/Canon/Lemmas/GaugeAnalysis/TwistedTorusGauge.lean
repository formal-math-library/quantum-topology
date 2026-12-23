/-
Gauge directions at the non-degenerate connection of the twisted torus.
-/
import Canon.Lemmas.GaugeAnalysis.TwistedTorus
import Canon.Lemmas.GaugeAnalysis.WebElliptic.Covariance
import Canon.Lemmas.GaugeAnalysis.WebHessianLinearisation

/-!
# Gauge directions at a non-degenerate connection

At the flat connection of the twisted torus, which is non-degenerate, the derivative of the section
`cos (π x₁) J` is a non-zero 1-form of the adjoint bundle in the kernel of the second row of the
extended Hessian: without the row of the gauge fixing the operator has a kernel.  A constant
section is in the kernel of both rows but is no section of the twisted adjoint bundle.

## Main results

* `GaugeAnalysis.TwistedTorus.exists_gauge_direction`: the gauge direction.
* `GaugeAnalysis.TwistedTorus.constant_kernel`: the constant section.
-/

open scoped Manifold ContDiff Topology
open Set InstantonWeb InstantonWeb.FlatModel InstantonFloer.Admissible.TorusModel

noncomputable section

namespace GaugeAnalysis.TwistedTorus

/-- The section `cos (π x₁) J` on the charts of the torus. -/
def waveSection : FrameZeroForm atlas :=
  fun i => (atlas.domain i).indicator fun x => Real.cos (Real.pi * x 1) • generator

/-- The section is one of the adjoint bundle of the twisted bundle. -/
theorem isZeroForm_waveSection : bundle.IsZeroForm waveSection := by
  classical
  have hproj : ContDiff ℝ ∞ fun x : Coord 3 => Real.pi * x 1 := by fun_prop
  have hwave : ContDiff ℝ ∞ fun x : Coord 3 => Real.cos (Real.pi * x 1) • generator :=
    (Real.contDiff_cos.comp hproj).smul contDiff_const
  refine ⟨fun i => hwave.contDiffOn.congr fun x hx => indicator_of_mem hx _,
    fun i x hx => indicator_of_notMem hx _, fun i x => ?_, fun i j U ψ hl r hr hf => ?_⟩
  · by_cases hx : x ∈ atlas.domain i
    · simp only [waveSection, indicator_of_mem hx, star_smul_end3, star_generator]
      exact smul_neg _ _
    · simp [waveSection, indicator_of_notMem hx, star_zero_end3]
  · obtain ⟨k, hk⟩ := int_sub (i := i) (j := j) (hl.2.2.2.2 r hr).symm 1
    obtain ⟨m, hm⟩ := int_sub (i := i) (j := j) (hl.2.2.2.2 r hr).symm 0
    simp only [waveSection, indicator_of_mem (hl.2.1 hr), indicator_of_mem (hl.2.2.1 hr)]
    have hj : (ψ r) 1 = r 1 + (k : ℝ) := by
      rw [← hk]
      simp
    have hc : Real.cos (Real.pi * (ψ r) 1) = (-1 : ℝ) ^ k * Real.cos (Real.pi * r 1) := by
      rw [hj, mul_add, mul_comm Real.pi (k : ℝ), Real.cos_add_int_mul_pi]
    show (Real.cos (Real.pi * (ψ r) 1) • generator) * twist (ψ r - r) =
      twist (ψ r - r) * (Real.cos (Real.pi * r 1) • generator)
    rw [hc]
    refine ContinuousLinearMap.ext fun v => PiLp.ext fun p => ?_
    fin_cases p <;>
      simp [twist, diag, signs, generator, ofMatrix_apply, Matrix.diagonal_apply,
        Fin.sum_univ_three, hk, hm, parity_intCast] <;>
      rcases Int.even_or_odd k with hev | hod <;> rcases Int.even_or_odd m with hev' | hod' <;>
      simp_all [Even.neg_one_zpow, Odd.neg_one_zpow]

/-- **A gauge direction**: a non-zero pair in the kernel of the second row of the extended
Hessian at a non-degenerate critical point. -/
theorem exists_gauge_direction {U w : Set Torus} (L : SpinLift bundle (U \ (∅ ∪ w))) :
    ∃ u : FramePair atlas, bundle.IsZeroForm u.1 ∧ bundle.IsOneForm u.2 ∧
      (∀ i, ∀ x ∈ atlas.domain i,
        (extendedHessian metric ([] : Perturbation atlas U w) L 0 u).2 i x = 0) ∧ u ≠ 0 := by
  classical
  have hz : bundle.IsZeroForm (0 : FrameZeroForm atlas) :=
    ⟨fun _ => contDiffOn_const, fun _ _ _ => rfl, fun _ _ => by simp [star_zero_end3],
      fun _ _ _ _ _ _ _ _ => by simp⟩
  refine ⟨(0, fun i => (atlas.domain i).indicator (covDeriv 0 waveSection i)), hz,
    isOneForm_covDeriv isConnection_zero isZeroForm_waveSection, fun i x hx => ?_, fun h => ?_⟩
  · have hn := (atlas.isOpen_domain i).mem_nhds hx
    rw [← extendedHessian_covDeriv_of_flat metric L (B := 0) (γ := waveSection) (i := i) (x := x)
      (fun μ => differentiableAt_const _)
      ((isZeroForm_waveSection.1 i).contDiffAt hn) (fun μ ν => curvature_zero i x μ ν)]
    funext μ
    have e : ∀ κ η,
        pderiv κ (fun y => (atlas.domain i).indicator (covDeriv 0 waveSection i) y η) x =
        pderiv κ (fun y => covDeriv 0 waveSection i y η) x := fun κ η =>
      pderiv_congr (Filter.mem_of_superset hn fun y hy => by simp [indicator_of_mem hy])
    simp [extendedHessian, starTwo, covCurl, e, indicator_of_mem hx, Perturbation.gradientDeriv,
      gradient_nil_eq]
  · let z : Coord 3 := EuclideanSpace.single 1 (1 / 2)
    have hm : z ∈ atlas.domain z := self_mem_domain z
    have e := congrFun (congrFun (congrFun (congrArg Prod.snd h) z) z) 1
    simp only [indicator_of_mem hm] at e
    have hd : HasFDerivAt (fun x : Coord 3 => Real.cos (Real.pi * x 1) • generator)
        (((-Real.sin (Real.pi * z 1)) • (Real.pi • PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1)).smulRight
          generator) z :=
      ((((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1).hasFDerivAt).const_mul Real.pi).cos).smul_const _
    have he : waveSection z =ᶠ[𝓝 z] fun x => Real.cos (Real.pi * x 1) • generator :=
      Filter.mem_of_superset ((atlas.isOpen_domain z).mem_nhds hm) fun y hy => indicator_of_mem hy _
    have h0 : (0 : FrameOneForm atlas) z z 1 = (0 : End3) := rfl
    simp only [covDeriv, pderiv, he.fderiv_eq, hd.fderiv, h0, mul_zero, zero_mul,
      Prod.snd_zero] at e
    have e' := congrArg (fun a : End3 => a (EuclideanSpace.single 1 1) 2) e
    have hz1 : z 1 = 1 / 2 := by simp [z]
    simp [generator, ofMatrix_apply, hz1, Real.pi_ne_zero] at e'
    rw [← div_eq_mul_inv, Real.sin_pi_div_two] at e'
    exact one_ne_zero e'

/-- A constant section is annihilated by both rows, so only the law of the adjoint bundle keeps it
out of the kernel. -/
theorem constant_kernel {U w : Set Torus} (L : SpinLift bundle (U \ (∅ ∪ w))) :
    extendedHessian metric ([] : Perturbation atlas U w) L 0 ((fun _ _ => generator), 0) = 0 ∧
      ((fun _ _ => generator), 0) ≠ (0 : FramePair atlas) := by
  refine ⟨Prod.ext (funext fun j => funext fun y => ?_)
    (funext fun j => funext fun y => funext fun μ => ?_), fun h => ?_⟩
  · have hr : ∀ κ, raised metric (0 : FrameOneForm atlas) j κ = fun _ => 0 :=
      fun κ => funext fun v => by
      have h0 : ∀ ν, (0 : FrameOneForm atlas) j v ν = (0 : End3) := fun _ => rfl
      simp only [raised, h0, smul_zero_end, Finset.sum_const_zero]
    simp [extendedHessian, covAdjoint, hr, pderiv]
  · simp [extendedHessian, starTwo, covCurl, covDeriv, pderiv, Perturbation.gradientDeriv,
      gradient_nil_eq]
  · have e : generator = (0 : End3) := congrFun (congrFun (congrArg Prod.fst h) (0 : Coord 3)) 0
    have e' := congrArg (fun a : End3 => a (EuclideanSpace.single 1 1) 2) e
    simp [generator, ofMatrix_apply] at e'

end GaugeAnalysis.TwistedTorus

end
