/-
The perturbed gradient and its derivative along the orbits of the gauge group.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Functional
import Canon.Lemmas.SeibergWitten.GaugeGroup.Exponential
import Canon.Lemmas.SeibergWitten.GaugeOrthogonality

/-!
# The gradient along gauge orbits

For a tame perturbation the gradient of the perturbed functional is orthogonal to the orbits of the
gauge group, and its derivative along an orbit is given by equivariance.  At a monopole the
derivative of the gradient vanishes on the directions of the orbit.

## Main results

* `FurtherProofs.MonopoleKnot.IsGradientOf.chernSimonsDirac_add`: the perturbed functional.
* `FurtherProofs.MonopoleKnot.fieldInner_gradient_orbitDirection`: the gradient is orthogonal to
  gauge orbits.
* `FurtherProofs.MonopoleKnot.fieldDerivative_gradient_orbitDirection`: the derivative of the
  gradient along an orbit.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- The exponential of a smooth function is a gauge transformation. -/
theorem exp_mem_gaugeGroup {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (s : ℝ) : (fun y => Complex.exp ((s * f y : ℝ) * Complex.I)) ∈ gaugeGroup Y :=
  ⟨(show ContDiff ℝ ∞ fun t : ℝ => Complex.exp ((s * t : ℝ) * Complex.I) from
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
      contDiff_const).cexp).comp_contMDiff hf, fun y => norm_expI (s * f y)⟩

/-- The path from the pair `x` along its gauge orbit in the direction of `f`. -/
def orbitPath (x : MonopoleFloer.Field Y) (f : Y → ℝ) (s : ℝ) : MonopoleFloer.Field Y :=
  (fun y k => x.1 y k - 2 * (s * frameDeriv e k f y), fun y => Real.cos (s * f y) • x.2 y +
    Real.sin (s * f y) • spinorSMul (direction he u y) Complex.I (x.2 y))

variable {he u} {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)

include hf in
/-- Orbit directions are smooth. -/
theorem isSmoothField_orbitDirection (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) : IsSmoothField (orbitDirection he u x f) :=
  ⟨contMDiff_pi_space.2 fun k => contMDiff_const.mul
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) hf),
      hf.smul (contMDiff_spinorSMul hn contMDiff_const hx.2)⟩

/-- Multiplication of a spinor by `exp (i t)`. -/
theorem spinorSMul_exp (n : Fin 3 → ℝ) (t : ℝ) (ψ : ℍ[ℝ]) :
    spinorSMul n (Complex.exp (t * Complex.I)) ψ =
      Real.cos t • ψ + Real.sin t • spinorSMul n Complex.I ψ := by
  simp only [spinorSMul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.I_re,
    Complex.I_im, one_smul, mul_sub, Quaternion.mul_coe_eq_smul, mul_smul_comm, zero_smul]
  module

include hf in
/-- The path along the orbit consists of gauge transforms. -/
theorem gaugeField_exp (x : MonopoleFloer.Field Y) (s : ℝ) :
    gaugeField he u (fun y => Complex.exp ((s * f y : ℝ) * Complex.I)) x =
      orbitPath he u x f s := by
  refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => spinorSMul_exp _ _ _)
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f y := hf.mdifferentiableAt (by simp)
  have h1 : frameDeriv e k (fun z => s * f z) y = s * frameDeriv e k f y :=
    frameDeriv_clm_apply e k (s • ContinuousLinearMap.id ℝ ℝ) hd
  have h2 : frameDeriv e k (fun z => Complex.exp ((s * f z : ℝ) * Complex.I)) y =
      frameDeriv e k (fun z => s * f z) y •
        (Complex.I * Complex.exp ((s * f y : ℝ) * Complex.I)) :=
    frameDeriv_expI ((s • ContinuousLinearMap.id ℝ ℝ).mdifferentiableAt.comp y hd) k
  simp only [gaugeField, orbitPath, h2, h1]
  rw [mul_smul_comm, mul_left_comm, inv_mul_cancel₀ (Complex.exp_ne_zero _)]
  simp

include hf in
/-- The path along the orbit is smooth. -/
theorem isSmoothFamily_orbitPath (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) : IsSmoothFamily (orbitPath he u x f) := by
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => p.1 := contMDiff_fst
  have hsf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => p.1 * f p.2 :=
    hs.mul (hf.comp contMDiff_snd)
  have hI : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun y => spinorSMul (direction he u y) Complex.I (x.2 y) :=
    contMDiff_spinorSMul hn contMDiff_const hx.2
  refine ⟨contMDiff_pi_space.2 fun k => ?_, ((Real.contDiff_cos.contMDiff.comp hsf).smul
    (hx.2.comp contMDiff_snd)).add ((Real.contDiff_sin.contMDiff.comp hsf).smul
      (hI.comp contMDiff_snd))⟩
  exact ((contMDiff_pi_space.1 hx.1 k).comp contMDiff_snd).sub (contMDiff_const.mul (hs.mul
    ((contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) hf).comp contMDiff_snd)))

/-- The velocity of the path along the orbit. -/
theorem timeDeriv_orbitPath (x : MonopoleFloer.Field Y) :
    timeDeriv 1 (orbitPath he u x f) 0 = orbitDirection he u x f := by
  rw [timeDeriv_one]
  refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
  · refine HasDerivAt.deriv (hasDerivAt_pi.2 fun k => ?_)
    have h := (((hasDerivAt_id (0 : ℝ)).mul_const (frameDeriv e k f y)).const_mul 2).const_sub
      (x.1 y k)
    simpa [orbitPath, orbitDirection] using h
  · have h0 : HasDerivAt (fun s : ℝ => s * f y) (f y) 0 := hasDerivAt_mul_const (f y)
    have h := (h0.cos.smul_const (x.2 y)).add
      (h0.sin.smul_const (spinorSMul (direction he u y) Complex.I (x.2 y)))
    exact h.deriv.trans (by simp [orbitDirection])

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 in
/-- **The perturbed functional** has the perturbed gradient as its gradient. -/
theorem IsGradientOf.chernSimonsDirac_add {L : MonopoleFloer.Field Y → ℝ}
    (hL : IsGradientOf e L q) (hq : IsSmoothMap q) :
    IsGradientOf e (fun x => chernSimonsDirac he u x + L x) (gradient he u q) := by
  intro x h hx hh
  refine ((isGradientOf_chernSimonsDirac he u hu hu0 x h hx hh).add (hL x h hx hh)).congr_deriv ?_
  rw [gradient_eq_add he u q, fieldInner_add_left he
    (isSmoothField_gradient he (contMDiff_direction he u hu hu0) hx) (isSmoothField_apply hq hx) hh]

include hu hu0 hq in
/-- There is a functional with the perturbed gradient. -/
theorem exists_isGradientOf_gradient : ∃ L, IsGradientOf e L (gradient he u q) :=
  let ⟨_, _, hL⟩ := hq.exists_gradient
  ⟨_, IsGradientOf.chernSimonsDirac_add hu hu0 hL hq.smooth⟩

include hu hu0 hf in
/-- Without a perturbation the gradient is orthogonal to gauge orbits. -/
theorem fieldInner_gradient_zero_orbitDirection {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
    fieldInner e (gradient he u (fun _ => 0) x) (orbitDirection he u x f) = 0 := by
  have hdir := contMDiff_direction he u hu hu0
  have hk := direction_dotProduct_frameDeriv_of_unit hdir fun y => by
    simpa only [dotProduct, Fin.sum_univ_three, ← sq] using
      direction_sq_add_sq_add_sq he u (hu0 y)
  have hpair : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) 1 (fun y => ((2 : ℝ) • x.2 y, x.1 y)) :=
    ((((2 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hx.2).prodMk_space hx.1).of_le
      (by simp)
  have key := integral_configurationPairing_seibergWittenAt_gaugeDirectionField (η := 0) he hdir
    (fun y => direction_sq_add_sq_add_sq he u (hu0 y)) hk (fun k => by simp) hpair hf
  have h0 : 4 * fieldInner e (gradient he u (fun _ => 0) x) (orbitDirection he u x f) = 0 := by
    rw [fieldInner, ← integral_const_mul]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) (key.trans (by simp))
    refine Eq.trans ?_ (congrArg (fun v => configurationPairing v (gaugeDirectionField he u
      (fun y => ((2 : ℝ) • x.2 y, x.1 y)) f y)) (seibergWittenAt_doubledJet he u hx y)).symm
    simp only [configurationPairing, gaugeDirectionField, orbitDirection, Quaternion.inner_def,
      dotProduct, Fin.sum_univ_three, spinorSMul]
    simp
    ring
  linarith

include hu hu0 hq hf in
/-- **The gradient is orthogonal to gauge orbits.** -/
theorem fieldInner_gradient_orbitDirection {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
    fieldInner e (gradient he u q x) (orbitDirection he u x f) = 0 := by
  have hdir := contMDiff_direction he u hu hu0
  obtain ⟨L, hL, hLq⟩ := hq.exists_gradient
  have hz := isSmoothFamily_orbitPath hf hdir hx
  have h1 := IsGradientOf.hasDerivAt_comp he hLq hq.smooth hz 0
  have h0 : orbitPath he u x f 0 = x := by simp [orbitPath]
  have h2 : (fun s => L (orbitPath he u x f s)) = fun _ => L x := funext fun s => by
    rw [← gaugeField_exp hf]
    exact hL _ (exp_mem_gaugeGroup hf s) x hx
  rw [h2, timeDeriv_orbitPath, h0] at h1
  rw [gradient_eq_add he u q, fieldInner_add_left he (isSmoothField_gradient he hdir hx)
    (isSmoothField_apply hq.smooth hx) (isSmoothField_orbitDirection hf hdir hx),
    fieldInner_gradient_zero_orbitDirection hf hu hu0 hx,
    h1.unique (hasDerivAt_const _ _), add_zero]

include hu hu0 hq hf in
/-- **The derivative of the gradient along a gauge orbit.** -/
theorem fieldDerivative_gradient_orbitDirection {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
    fieldDerivative (gradient he u q) ![orbitDirection he u x f] x =
      (0, fun y => f y • spinorSMul (direction he u y) Complex.I ((gradient he u q x).2 y)) := by
  have hdir := contMDiff_direction he u hu hu0
  have hz := isSmoothFamily_orbitPath hf hdir hx
  have key := (isSmoothMap_gradient hdir hq.smooth).hasDerivAt_comp hz 0
  have h0 : orbitPath he u x f 0 = x := by simp [orbitPath]
  have h1 : ∀ s, gradient he u q (orbitPath he u x f s) = ((gradient he u q x).1, fun y =>
      Real.cos (s * f y) • (gradient he u q x).2 y + Real.sin (s * f y) •
        spinorSMul (direction he u y) Complex.I ((gradient he u q x).2 y)) := fun s => by
    rw [← gaugeField_exp hf, gradient_gaugeField hq hu0 hdir (exp_mem_gaugeGroup hf s) hx]
    exact Prod.ext rfl (funext fun y => spinorSMul_exp _ _ _)
  simp only [timeDeriv_orbitPath, h0, h1] at key
  refine Prod.ext (funext fun y => (key y).1.unique (hasDerivAt_const _ _)) (funext fun y => ?_)
  have h2 : HasDerivAt (fun s : ℝ => s * f y) (f y) 0 := hasDerivAt_mul_const (f y)
  refine (key y).2.unique (((h2.cos.smul_const _).add (h2.sin.smul_const _)).congr_deriv ?_)
  simp

end FurtherProofs.MonopoleKnot
