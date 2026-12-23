/-
Gauge transformations of paths of monopole fields that depend on the time.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Classes
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Slab
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.CriticalPoints
import Canon.Lemmas.FurtherProofs.MonopoleKnot.SliceEnergy
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.PathSize

/-!
# Gauge transformations of paths

A path of fields is moved by gauge transformations `exp (i θ / 2) g` that depend on the time.

## Main results

* `FurtherProofs.MonopoleKnot.isSmoothFamily_turnPath`: smooth paths go to smooth paths.
* `FurtherProofs.MonopoleKnot.gaugeVelocity_turnPath`: the velocity is gauge invariant.
* `FurtherProofs.MonopoleKnot.sliceDensity_gaugeField`: so is the energy.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {θ : ℝ → Y → ℝ} (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2)
  {g : Y → ℂ} (hg : g ∈ gaugeGroup Y)
  {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)

include hθ hg in
omit [IsManifold (𝓡 3) ∞ Y] in
/-- The gauge transformations at the times are gauge transformations. -/
theorem phaseTurn_mem_gaugeGroup (t : ℝ) : phaseTurn θ g t ∈ gaugeGroup Y := by
  have h := mul_mem_gaugeGroup (exp_mem_gaugeGroup (IsSmoothFunctionFamily.contMDiff hθ t) (1 / 2))
    hg
  convert h using 3 with y
  rw [phaseTurn, one_div_mul_eq_div]

include hu hu0 hz in
/-- A smooth family of gauge transformations carries smooth paths to smooth paths. -/
theorem isSmoothFamily_gaugeField {G : ℝ → Y → ℂ}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Y => G p.1 p.2)
    (hG1 : ∀ t y, ‖G t y‖ = 1) : IsSmoothFamily fun t => gaugeField he u (G t) (z t) := by
  refine ⟨contMDiff_pi_space.2 fun k => ?_, ?_⟩
  · refine ((contMDiff_pi_space.1 hz.1 k).sub (contMDiff_const (c := (2 : ℝ)).mul
      (Complex.imCLM.contMDiff.comp (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ)
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp hG)
          (contMDiff_frameDeriv_family he k hG))))).congr fun p => ?_
    simp only [gaugeField, Complex.inv_eq_conj (hG1 _ _)]
    rfl
  · refine (((Complex.reCLM.contMDiff.comp hG).smul hz.2).sub
      ((Complex.imCLM.contMDiff.comp hG).smul (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
        hz.2 (contMDiff_family_of_point (imQCLM.contMDiff.comp
          (contMDiff_direction he u hu hu0)))))).congr fun p => ?_
    simp [gaugeField, spinorSMul, mul_sub, Quaternion.mul_coe_eq_smul, imQCLM_apply]

include hθ hg hu hu0 hz in
/-- Gauge transformations that depend smoothly on the time carry smooth paths to smooth paths. -/
theorem isSmoothFamily_turnPath : IsSmoothFamily (turnPath he u θ g z) := by
  refine isSmoothFamily_gaugeField he hu hu0 hz (G := phaseTurn θ g) ?_ fun t =>
    (phaseTurn_mem_gaugeGroup hθ hg t).2
  exact contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ) ((show ContDiff ℝ ∞ fun t : ℝ =>
    Complex.exp ((t / 2 : ℝ) * Complex.I) from ((Complex.ofRealCLM.contDiff.comp
      (contDiff_id.div_const 2)).mul contDiff_const).cexp).comp_contMDiff hθ)
        (contMDiff_family_of_point hg.1)

include hθ hg hu0 in
/-- The moved path in terms of the path moved by a gauge transformation of `Y`. -/
theorem turnPath_eq_orbitPath (t : ℝ) :
    turnPath he u θ g z t = orbitPath he u (gaugeField he u g (z t)) (θ t) (1 / 2) := by
  rw [← gaugeField_exp (IsSmoothFunctionFamily.contMDiff hθ t), gaugeField_gaugeField hu0
    (exp_mem_gaugeGroup (IsSmoothFunctionFamily.contMDiff hθ t) _) hg, turnPath]
  congr 1
  funext y
  rw [phaseTurn, one_div_mul_eq_div, mul_comm]

include hθ hg hu0 hz in
/-- **The velocity is gauge invariant.** -/
theorem gaugeVelocity_turnPath (t : ℝ) : gaugeVelocity he u (phaseTime θ) (turnPath he u θ g z) t =
    turnField he u (phaseTurn θ g t) (timeDeriv 1 z t) := by
  have hθ' : IsSmoothFunctionFamily θ := hθ
  set ν : Y → ℝ := fun y => deriv (fun s => θ s y) t with hν
  have hνs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ν := hθ'.deriv.contMDiff t
  have hdiff : ∀ {F : ℝ → Y → ℝ}, IsSmoothFunctionFamily F → ∀ y,
      HasDerivAt (fun s => F s y) (deriv (fun s => F s y) t) t := fun hF y =>
    (hF.differentiableAt y t).hasDerivAt
  have hdk : ∀ k y, HasDerivAt (fun s => frameDeriv e k (θ s) y) (frameDeriv e k ν y) t :=
    fun k y => deriv_frameDeriv hθ' k t y ▸ hdiff (hθ'.frameDeriv he k) y
  have hc : (fun y => phaseTime θ t y / 2) = (-(1 / 2) : ℝ) • ν := funext fun y => by
    simp only [phaseTime, hν, Pi.smul_apply, smul_eq_mul]
    ring
  have hck : ∀ k y, frameDeriv e k (fun y => phaseTime θ t y / 2) y =
      -(1 / 2) * frameDeriv e k ν y := fun k y => by
    rw [hc, frameDeriv_const_smul k _ (hνs.mdifferentiableAt (by simp)), smul_eq_mul]
  have hpath : turnPath he u θ g z =
      fun s => orbitPath he u (gaugeField he u g (z s)) (θ s) (1 / 2) := funext fun s =>
    turnPath_eq_orbitPath he hu0 hθ hg s
  rw [gaugeVelocity, timeDeriv_one]
  refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
  · have h2 : HasDerivAt (fun s => (turnPath he u θ g z s).1 y)
        (fun k => (timeDeriv 1 z t).1 y k - 2 * (1 / 2 * frameDeriv e k ν y)) t := by
      rw [hpath]
      exact hasDerivAt_pi.2 fun k => ((hasDerivAt_pi.1 (hasDerivAt_timeDeriv hz t y).1 k).sub_const
        (2 * ((g y)⁻¹ * frameDeriv e k g y).im)).sub (((hdk k y).const_mul (1 / 2)).const_mul 2)
    simp only [Prod.fst_add, Pi.add_apply, h2.deriv, orbitDirection, hck, turnField]
    ring
  · have hn := direction_sq_add_sq_add_sq he u (hu0 y)
    have h1 : HasDerivAt (fun s => 1 / 2 * θ s y) (1 / 2 * ν y) t := (hdiff hθ y).const_mul _
    have h3 : HasDerivAt (fun s => (gaugeField he u g (z s)).2 y)
        (spinorSMul (direction he u y) (g y) ((timeDeriv 1 z t).2 y)) t :=
      (hasDerivAt_timeDeriv hz t y).2.mul_const _
    have h4 : HasDerivAt (fun s => (turnPath he u θ g z s).2 y)
        (Real.cos (1 / 2 * θ t y) • spinorSMul (direction he u y) (g y) ((timeDeriv 1 z t).2 y) +
          (-Real.sin (1 / 2 * θ t y) * (1 / 2 * ν y)) • (gaugeField he u g (z t)).2 y +
          (Real.sin (1 / 2 * θ t y) • spinorSMul (direction he u y) Complex.I
              (spinorSMul (direction he u y) (g y) ((timeDeriv 1 z t).2 y)) +
            (Real.cos (1 / 2 * θ t y) * (1 / 2 * ν y)) •
              spinorSMul (direction he u y) Complex.I ((gaugeField he u g (z t)).2 y))) t := by
      rw [hpath]
      exact (h1.cos.smul h3).add (h1.sin.smul ((h3.mul_const _)))
    have h5 : phaseTurn θ g t y = g y * Complex.exp ((1 / 2 * θ t y : ℝ) * Complex.I) := by
      rw [phaseTurn, one_div_mul_eq_div, mul_comm]
    have h6 : spinorSMul (direction he u y) Complex.I (spinorSMul (direction he u y) Complex.I
        ((gaugeField he u g (z t)).2 y)) = -(gaugeField he u g (z t)).2 y := by
      rw [spinorSMul_spinorSMul hn, Complex.I_mul_I]
      simp [spinorSMul]
    have h7 : (turnPath he u θ g z t).2 y =
        Real.cos (1 / 2 * θ t y) • (gaugeField he u g (z t)).2 y +
          Real.sin (1 / 2 * θ t y) • spinorSMul (direction he u y) Complex.I
            ((gaugeField he u g (z t)).2 y) := by
      rw [hpath]
      rfl
    simp only [Prod.snd_add, Pi.add_apply, h4.deriv, orbitDirection, turnField, h7, spinorSMul_add,
      spinorSMul_smul, h6, h5, ← spinorSMul_spinorSMul hn, spinorSMul_exp]
    rw [show phaseTime θ t y / 2 = -(1 / 2) * ν y from congrFun hc y]
    module

include hu hu0 hg in
/-- The density of the energy of a slice is gauge invariant. -/
theorem sliceDensity_gaugeField {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) (y : Y) :
    sliceDensity he u (gaugeField he u g x) y = sliceDensity he u x y := by
  have hdir := contMDiff_direction he u hu hu0
  have hn := direction_sq_add_sq_add_sq he u (hu0 y)
  have h1 : ∀ i, ‖spinorDeriv he u y ((gaugeField he u g x).1 y) ((gaugeField he u g x).2 y)
      (fun j => frameDeriv e j (gaugeField he u g x).2 y) i‖ =
        ‖spinorDeriv he u y (x.1 y) (x.2 y) (fun j => frameDeriv e j x.2 y) i‖ := fun i =>
    (congrArg norm (nabla_gaugeField hu0 hdir hg hx i y)).trans (norm_spinorSMul hn (hg.2 y) _)
  have h2 : ‖(gaugeField he u g x).2 y‖ = ‖x.2 y‖ := norm_spinorSMul hn (hg.2 y) _
  have h3 : ∀ k, starCurvature he u (gaugeField he u g x).1 y k = starCurvature he u x.1 y k :=
    fun k => by
      have h := congrFun (congrFun (congrArg Prod.fst (gradient_gaugeField_of_equivariant hu0 hdir
        hg hx (q := fun _ => 0) (Prod.ext rfl (funext fun y => by simp [turnField, spinorSMul]))))
          y) k
      have hz : (g y).re ^ 2 + (g y).im ^ 2 = 1 := by
        have h := Complex.sq_norm (g y)
        rw [hg.2 y, Complex.normSq_apply] at h
        linear_combination -h
      simp only [gradient, turnField, quadratic_spinorSMul_unit hn hz,
        show (gaugeField he u g x).2 y = spinorSMul (direction he u y) (g y) (x.2 y) from rfl] at h
      linarith
  simp only [sliceDensity, h1, h2, h3]

end FurtherProofs.MonopoleKnot
