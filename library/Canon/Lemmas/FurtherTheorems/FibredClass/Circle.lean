/-
The angular form of a map to the circle, its periods and its values.
-/
import Canon.Lemmas.CircleFibration.AngularSpeed
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Topology.CircleClass
import Canon.Lemmas.FurtherTheorems.FibredClass.Exact

/-!
# The angular form of a map to the circle

## Main results

* `FurtherTheorems.FibredClass.integral_angularForm`: the integral along a loop is the winding number.
* `FurtherTheorems.FibredClass.angularForm_eq_angularSpeed`: the form is the angular speed over `2 π`.
* `FurtherTheorems.FibredClass.speed_angularForm_of_turning`: the value on the velocity of a curve along
  which the map turns.
-/

open Set Filter Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherTheorems.FibredClass

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {g : C(M, Circle)} {c : ℝ → M}

/-- The angular form is the angular speed divided by a full turn. -/
theorem angularForm_eq_angularSpeed (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ)) (x : M)
    (v : E) : Manifold.angularForm I (fun y => (g y : ℂ)) x ![v] =
      (2 * π)⁻¹ * Circle.angularSpeed I g x v := by
  have h := ((hg x).mdifferentiableAt (by simp)).hasMFDerivAt
  have hre := (Complex.reCLM.hasFDerivAt.hasMFDerivAt.comp x h).mfderiv
  have him := (Complex.imCLM.hasFDerivAt.hasMFDerivAt.comp x h).mfderiv
  have h1 : Circle.realDifferential I (fun y => (g y : ℂ).re) x v =
      (show ℂ from mfderiv I 𝓘(ℝ, ℂ) (fun y => (g y : ℂ)) x v).re := congrArg (fun L => L v) hre
  have h2 : Circle.realDifferential I (fun y => (g y : ℂ).im) x v =
      (show ℂ from mfderiv I 𝓘(ℝ, ℂ) (fun y => (g y : ℂ)) x v).im := congrArg (fun L => L v) him
  rw [Circle.angularSpeed, h1, h2]
  have key : ∀ z w : ℂ, (starRingEnd ℂ z * w).im = z.re * w.im - z.im * w.re := fun z w => by
    simp [Complex.mul_im]
    ring
  exact congrArg ((2 * π)⁻¹ * ·) (key _ _)

/-- The angular form of a smooth map to `ℂ` is smooth. -/
theorem isSmoothForm_angularForm [IsManifold I ∞ M] {F : M → ℂ} (hF : ContMDiff I 𝓘(ℝ, ℂ) ∞ F) :
    Manifold.IsSmoothForm I (Manifold.angularForm I F) := by
  let θ : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ := fun z => ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)
    ((2 * π)⁻¹ • (Complex.imCLM ∘L ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ z)))
  have hθ : ContDiff ℝ ∞ θ := by
    have h : ContDiff ℝ ∞ fun z : ℂ => ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ z) :=
      (ContinuousLinearMap.mul ℝ ℂ).contDiff.comp Complex.conjCLE.contDiff
    exact (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℝ)
      (0 : Fin 1)).contDiff.comp ((contDiff_const.clm_comp h).const_smul (2 * π)⁻¹)
  exact ((Manifold.isSmoothForm_self_iff θ).2 hθ).pullback hF

/-- The value of the angular form of a map to `ℂ` on the velocity of a curve. -/
theorem speed_angularForm {F : M → ℂ} (hF : ContMDiff I 𝓘(ℝ, ℂ) ∞ F) (hc : ContMDiff 𝓘(ℝ) I ∞ c)
    (t : ℝ) : speed (Manifold.angularForm I F) c t =
      (2 * π)⁻¹ * (starRingEnd ℂ (F (c t)) * deriv (F ∘ c) t).im := by
  have h1 := ((hF (c t)).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
    ((hc t).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := ((hF.comp hc).contDiff.differentiable (by simp) t).hasDerivAt.hasFDerivAt.hasMFDerivAt
  have h3 := congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) (hasMFDerivAt_unique h1 h2)
  refine congrArg (fun z : ℂ => (2 * π)⁻¹ * (starRingEnd ℂ (F (c t)) * z).im) (h3.trans ?_)
  exact one_smul ℝ _

/-- The value of the angular form of a map to `ℂ` on the velocity of a curve along which the map
turns about the origin at speed `a`. -/
theorem speed_angularForm_of_turning {F : M → ℂ} (hF : ContMDiff I 𝓘(ℝ, ℂ) ∞ F)
    (hc : ContMDiff 𝓘(ℝ) I ∞ c) {z : ℂ} {a : ℝ}
    (h : ∀ t, F (c t) = z * Complex.exp (a * t * Complex.I)) (t : ℝ) :
    speed (Manifold.angularForm I F) c t = (2 * π)⁻¹ * (‖z‖ ^ 2 * a) := by
  have hd : HasDerivAt (F ∘ c) (F (c t) * (a * Complex.I)) t := by
    rw [show F ∘ c = fun t : ℝ => z * Complex.exp (a * t * Complex.I) from funext h, h, mul_assoc]
    have h2 : HasDerivAt (fun t : ℝ => (a * t * Complex.I : ℂ)) (a * Complex.I) t := by
      simpa using (((hasDerivAt_id t).ofReal_comp).const_mul (a : ℂ)).mul_const Complex.I
    exact (h2.cexp).const_mul z
  rw [speed_angularForm hF hc, hd.deriv, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, Complex.im_ofReal_mul, h, norm_mul, ← Complex.ofReal_mul,
    Complex.norm_exp_ofReal_mul_I]
  simp

/-- The angular form has a local primitive near each point, an angle of the map in full turns. -/
theorem exists_angle (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ)) (x : M) :
    ∃ f, IsLocalPrimitive I (Manifold.angularForm I fun y => (g y : ℂ)) f x ∧
      ∀ y, g y = Circle.exp (2 * π * f y) := by
  obtain ⟨f, V, hV, hx, hf, hexp, hd⟩ :=
    CircleLattice.exists_angle hg (fun y => Circle.norm_coe _) x
  refine ⟨f, eventually_of_mem (hV.mem_nhds hx) fun y hy => ⟨hf y hy, fun v => (hd y hy v).symm⟩,
    fun y => Circle.ext ((hexp y).trans ?_)⟩
  rw [CircleLattice.turn, Circle.coe_exp]
  push_cast
  rfl

/-- The integral of the angular form along a loop is the winding number. -/
theorem integral_angularForm (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ))
    (hc : ContMDiff 𝓘(ℝ) I ∞ c) {x₀ : M} {γ : Path x₀ x₀} (hγ : ∀ t : unitInterval, γ t = c t) :
    ∫ t in (0 : ℝ)..1, speed (Manifold.angularForm I fun y => (g y : ℂ)) c t =
      (Circle.fundamentalGroupEquiv (g x₀) (FundamentalGroup.map g x₀
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))).toAdd := by
  have hη := fun x => (exists_angle hg x).imp fun f hf => hf.1
  set T : ℝ → ℝ := fun t =>
    ∫ u in (0 : ℝ)..t, speed (Manifold.angularForm I fun y => (g y : ℂ)) c u with hT
  have hTc : Continuous T := intervalIntegral.continuous_primitive
    (fun a b => (continuous_speed hη hc).intervalIntegrable a b) 0
  have hloc : IsLocallyConstant fun t => g (c t) * (Circle.exp (2 * π * T t))⁻¹ := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
    obtain ⟨f, hf, hgf⟩ := exists_angle hg (c t)
    filter_upwards [hf.eventually_integral_eq hη hc] with s hs
    have hs' : T s = T t + (f (c s) - f (c t)) := hs
    rw [hs', hgf, hgf (c t), ← Circle.exp_neg, ← Circle.exp_neg, ← Circle.exp_add,
      ← Circle.exp_add]
    congr 1
    ring
  have hturn : ∀ t, g (c t) = g (c 0) * Circle.exp (2 * π * T t) := fun t => by
    have h := hloc.apply_eq_of_preconnectedSpace t 0
    rw [show T 0 = 0 from intervalIntegral.integral_same, mul_zero, Circle.exp_zero, inv_one,
      mul_one] at h
    exact mul_inv_eq_iff_eq_mul.1 h
  have h := (Circle.fundamentalGroupEquiv_apply_eq_iff (γ.map g.continuous)
    ⟨fun t : unitInterval => Complex.arg (g (c 0)) + 2 * π * T t, by fun_prop⟩ (fun t => by
      show Circle.exp (Complex.arg (g (c 0)) + 2 * π * T t) = g (γ t)
      rw [Circle.exp_add, Circle.exp_arg, hγ, hturn t]) _).1 rfl
  have h1 : Complex.arg (g (c 0)) + 2 * π * T 1 = Complex.arg (g (c 0)) + 2 * π * T 0 +
    (Circle.fundamentalGroupEquiv (g x₀) (FundamentalGroup.map g x₀
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))).toAdd * (2 * π) := h
  rw [show T 0 = 0 from intervalIntegral.integral_same, mul_zero, add_zero, add_right_inj,
    mul_comm, mul_left_inj' Real.two_pi_pos.ne'] at h1
  exact h1

end FurtherTheorems.FibredClass
