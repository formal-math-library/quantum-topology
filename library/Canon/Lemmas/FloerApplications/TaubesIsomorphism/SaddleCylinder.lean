/-
The cylinder over the axis of the saddle tube and the calculus of the symplectisation along it.
-/
import Canon.EmbeddedContact.Index
import Canon.Lemmas.EmbeddedContact.SaddleStructure
import Canon.Lemmas.Manifold3.ReebVector
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The cylinder over the axis of the saddle tube

With `R = (s x, -s y, 1)` the Reeb field of the saddle form `α` and `J` the structure of the
saddle tube, `(a, v) ↦ (-α v, a R + J v)` is a smooth field of endomorphisms of the symplectisation.
Over the axis the metric `ds² + α ⊗ α + dα (·, J ·)` is Euclidean, the cylinder over the axis spans
the height and the axis, and the derivatives of the field across the axis are the linearised Reeb
flow turned by `J`.

## Main definitions and results

* `FarFloer.Taubes.SaddleCylinder.cylinder`: the cylinder.
* `FarFloer.Taubes.SaddleCylinder.planeSection f`: a section of the plane of the tube along it.
* `FarFloer.Taubes.SaddleCylinder.fderiv_chart`: the derivatives of a field read in a chart.
* `FarFloer.Taubes.SaddleCylinder.planeDeriv`: the derivative of a section of the plane.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold3 EmbeddedContact EmbeddedContact.StandardTube

noncomputable section

namespace FarFloer.Taubes.SaddleCylinder

open RadialForm (Space3)

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace

/-- The saddle form. -/
abbrev form (s : ℝ) := SaddleTube.saddleForm s

/-- Its structure. -/
abbrev str (s : ℝ) := SaddleStructure.structureMap s

open Classical in
/-- The cylinder over the axis, covered once. -/
def cylinder : Parametrisation SolidTube where
  Domain := OnePoint ℂ
  chartedSpace := Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  punctures := {((0 : ℂ) : OnePoint ℂ), OnePoint.infty}
  map := cylinderMap 1

/-- The family of that one cylinder. -/
abbrev cyl : Unit → Parametrisation SolidTube := fun _ => cylinder

/-- The point `1` of the cylinder. -/
abbrev one : cylinder.Domain := ((1 : ℂ) : OnePoint ℂ)

open Classical in
/-- The points off the punctures are the non-zero numbers. -/
theorem mem_interior_iff {x : OnePoint ℂ} :
    x ∈ cylinder.interior ↔ ∃ w : ℂ, w ≠ 0 ∧ (w : OnePoint ℂ) = x := by
  show x ∈ ((({((0 : ℂ) : OnePoint ℂ), OnePoint.infty} : Finset (OnePoint ℂ)) :
    Set (OnePoint ℂ))ᶜ) ↔ _
  induction x using OnePoint.rec with
  | infty => simp
  | coe w => simp

/-- A point of the cylinder lies over the axis. -/
theorem map_axis (x : cylinder.Domain) : ∃ c, (cylinder.map x).2 = SaddleTube.axis c := by
  induction x using OnePoint.rec with
  | infty => exact ⟨0, rfl⟩
  | coe w => exact ⟨_, rfl⟩

/-- The height of the cylinder. -/
theorem height (w : ℂ) :
    ((cyl ()).map (w : OnePoint ℂ)).1 = Real.log ‖w‖ / (2 * Real.pi) := by
  show ((1 : ℕ) : ℝ) / (2 * Real.pi) * Real.log ‖w‖ = _
  push_cast
  ring

/-- The differentials of the height and of the point of the cylinder. -/
theorem deriv_apply {w : ℂ} (hw : w ≠ 0) (h : ℂ) :
    cylinder.heightDeriv (w : OnePoint ℂ) h = 1 / (2 * Real.pi) * (h / w).re ∧
      cylinder.projDeriv (w : OnePoint ℂ) h =
        (1 / (2 * Real.pi) * (h / w).im) • basisVec 2 := by
  have e1 : cylinder.heightDeriv (w : OnePoint ℂ) = heightLinear 1 w :=
    (hasMFDerivAt_cylinderMap_fst 1 hw).mfderiv
  have e2 : cylinder.projDeriv (w : OnePoint ℂ) = projLinear 1 w :=
    (hasMFDerivAt_cylinderMap_snd 1 hw).mfderiv
  rw [e1, e2, heightLinear_apply, projLinear_apply]
  norm_num

/-- A choice of Reeb vector of a contact form is the Reeb vector. -/
theorem epsilon_isReebVector {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hα : IsContactForm o α) {x : M}
    {v : Space3} (hv : IsReebVector α x v) :
    Classical.epsilon (fun w : Space3 => IsReebVector α x w) = v :=
  (Reeb.existsUnique_isReebVector hα x).unique
    (Classical.epsilon_spec (p := fun w : Space3 => IsReebVector α x w) ⟨v, hv⟩) hv

/-- A one-form on one vector is its associated linear form. -/
theorem toCovector_apply (a : Space3 [⋀^Fin 1]→L[ℝ] ℝ) (v : Space3) :
    a.toContinuousLinearMap 0 0 v = a (fun _ => v) := by
  show a (Function.update (0 : Fin 1 → Space3) 0 v) = _
  refine congrArg (fun w : Fin 1 → Space3 => a w) ?_
  funext i
  fin_cases i
  simp

/-- A two-form with its first vector fixed is a linear form. -/
theorem toContraction_apply (η : Space3 [⋀^Fin 2]→L[ℝ] ℝ) (u v : Space3) :
    η.toContinuousLinearMap ![u, 0] 1 v = η ![u, v] := by
  show η (Function.update (![u, 0] : Fin 2 → Space3) 1 v) = _
  refine congrArg (fun w : Fin 2 → Space3 => η w) ?_
  funext i
  fin_cases i
  · exact Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1) _ _
  · exact Function.update_self (1 : Fin 2) _ _

/-- Over the axis the form, the structure and the metric in coordinates. -/
theorem pairing_axis (s c : ℝ) (u v : Space3) :
    Manifold.extDeriv (𝓡 3) (form s) (SaddleTube.axis c)
        ![u, str s (SaddleTube.axis c) v] = u 0 * v 0 + u 1 * v 1 ∧
      (str s (SaddleTube.axis c) v : Space3) = !₂[-(v 1), v 0, 0] ∧
      form s (SaddleTube.axis c) (fun _ => v) = v 2 := by
  refine ⟨?_, ?_, (SaddleTube.saddleForm_apply s _ v).trans (by simp [SaddleTube.axis])⟩
  · erw [SaddleTube.extDeriv_saddleForm, SaddleStructure.structureMap_apply]
    simp [SaddleTube.axis]
  · refine (SaddleStructure.structureMap_apply s _ v).trans ?_
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [SaddleTube.axis]

/-- Removing from a vector its components along two orthogonal vectors of the plane of the height
and the axis leaves its part in the plane of the tube. -/
theorem remove_tangent {w : ℂ} (hw : w ≠ 0) (a : ℝ) (v : Space3) :
    let K := 1 / (2 * Real.pi)
    let p := K * (1 / w).re
    let q := K * (1 / w).im
    let p' := K * (Complex.I / w).re
    let q' := K * (Complex.I / w).im
    a - ((p * p + q * q)⁻¹ * (p * a + q * v 2) * p +
        (p' * p' + q' * q')⁻¹ * (p' * a + q' * v 2) * p') = 0 ∧
      v 2 - ((p * p + q * q)⁻¹ * (p * a + q * v 2) * q +
        (p' * p' + q' * q')⁻¹ * (p' * a + q' * v 2) * q') = 0 := by
  intro K p q p' q'
  have hre : p' = -q := by simp [p', q, div_eq_mul_inv]
  have him : q' = p := by simp [q', p, div_eq_mul_inv]
  have hk : K ≠ 0 := by positivity
  have hz : (1 / w) ≠ 0 := one_div_ne_zero hw
  have hN : p * p + q * q ≠ 0 := by
    have e : p * p + q * q = K * K * Complex.normSq (1 / w) := by
      rw [Complex.normSq_apply]; ring
    rw [e]
    exact mul_ne_zero (mul_ne_zero hk hk) (Complex.normSq_eq_zero.not.2 hz)
  rw [hre, him, show -q * -q + p * p = p * p + q * q by ring]
  constructor
  · linear_combination (-a) * inv_mul_cancel₀ hN
  · linear_combination (-v 2) * inv_mul_cancel₀ hN

/-- The structure upstairs in the coordinates of three-space. -/
def upStructure (s : ℝ) (y : Space3) : ℝ × Space3 →L[ℝ] ℝ × Space3 :=
  (-((-(y 1 / 2)) • (EuclideanSpace.proj (0 : Fin 3) : Space3 →L[ℝ] ℝ) +
      (y 0 / 2) • (EuclideanSpace.proj (1 : Fin 3) : Space3 →L[ℝ] ℝ) +
      (1 + s * (y 0 * y 1)) • (EuclideanSpace.proj (2 : Fin 3) : Space3 →L[ℝ] ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ Space3)).prod
    ((ContinuousLinearMap.fst ℝ ℝ Space3).smulRight (!₂[s * y 0, -(s * y 1), 1] : Space3) +
      (SaddleStructure.structureUpstairs s y).comp (ContinuousLinearMap.snd ℝ ℝ Space3))

/-- The field is differentiable. -/
theorem differentiable_upStructure (s : ℝ) : Differentiable ℝ (upStructure s) := by
  have hS := (SaddleStructure.contDiff_structureUpstairs s).differentiable (by simp)
  have hR : Differentiable ℝ fun y : Space3 => (!₂[s * y 0, -(s * y 1), 1] : Space3) := by
    rw [differentiable_euclidean]
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hc : ∀ L : (Space3 →L[ℝ] ℝ), Differentiable ℝ fun _ : Space3 => L := fun L => differentiable_const L
  have hA : Differentiable ℝ fun y : Space3 =>
      ((-(y 1 / 2)) • (EuclideanSpace.proj (0 : Fin 3) : Space3 →L[ℝ] ℝ) +
        (y 0 / 2) • (EuclideanSpace.proj (1 : Fin 3) : Space3 →L[ℝ] ℝ) +
        (1 + s * (y 0 * y 1)) • (EuclideanSpace.proj (2 : Fin 3) : Space3 →L[ℝ] ℝ)) := by
    fun_prop
  exact (ContinuousLinearMap.prodₗᵢ (R := ℝ) (𝕜 := ℝ)).toContinuousLinearEquiv.toContinuousLinearMap.differentiable.comp
    (((hA.clm_comp (differentiable_const _)).neg).prodMk
      ((((ContinuousLinearMap.smulRightL ℝ (ℝ × Space3) Space3)
        (ContinuousLinearMap.fst ℝ ℝ Space3)).differentiable.comp hR).add
          (hS.clm_comp (differentiable_const _))))

/-- The value of the field on a vector. -/
theorem upStructure_apply (s : ℝ) (y : Space3) (a : ℝ) (v : Space3) :
    upStructure s y (a, v) =
      (-(-(y 1 / 2) * v 0 + y 0 / 2 * v 1 + (1 + s * (y 0 * y 1)) * v 2),
        a • (!₂[s * y 0, -(s * y 1), 1] : Space3) +
          ((-(v 1 + s * y 1 * v 2)) • SaddleStructure.fieldUpstairs s y +
            (v 0 - s * y 0 * v 2) • SaddleStructure.turnedUpstairs s y)) := by
  simp [upStructure, SaddleStructure.structureUpstairs_apply]

/-- The derivatives across the axis, on the plane of the height and the axis. -/
theorem fderiv_upStructure (s : ℝ) {y₀ : Space3} (h0 : y₀ 0 = 0) (h1 : y₀ 1 = 0) (a b : ℝ) :
    fderiv ℝ (upStructure s) y₀ (basisVec 0) (a, b • basisVec 2) =
        (0, (!₂[s * a, -(s * b), 0] : Space3)) ∧
      fderiv ℝ (upStructure s) y₀ (basisVec 1) (a, b • basisVec 2) =
        (0, (!₂[-(s * b), -(s * a), 0] : Space3)) := by
  have hd := (differentiable_upStructure s y₀).hasFDerivAt
  have line : ∀ e : Space3, HasDerivAt (fun t : ℝ => upStructure s (y₀ + t • e) (a, b • basisVec 2))
      (fderiv ℝ (upStructure s) y₀ e (a, b • basisVec 2)) 0 := fun e => by
    have hl : HasDerivAt (fun t : ℝ => y₀ + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y₀
    have := (hd.comp_hasDerivAt_of_eq 0 hl (by simp))
    simpa using this.clm_apply (hasDerivAt_const 0 (a, b • basisVec 2))
  have sq : HasDerivAt (fun t : ℝ => t * t) 0 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_id (0 : ℝ))
  have cu : HasDerivAt (fun t : ℝ => t * t * t) 0 0 := by
    simpa using sq.fun_mul (hasDerivAt_id (0 : ℝ))
  constructor
  · refine (line (basisVec 0)).unique ?_
    have e : (fun t : ℝ => upStructure s (y₀ + t • basisVec 0) (a, b • basisVec 2)) = fun t =>
        ((-b, (!₂[0, 0, a] : Space3)) : ℝ × Space3) + (t • ((0, (!₂[s * a, -(s * b), 0] : Space3))) +
          (t * t) • ((0, (!₂[0, 0, s * b / 2] : Space3))) +
          (t * t * t) • ((0, (!₂[s * s * b / 2, 0, 0] : Space3)))) := by
      funext t
      rw [upStructure_apply]
      refine Prod.ext ?_ (PiLp.ext fun i => ?_)
      · simp [h0, h1, basisVec]
      · fin_cases i <;>
          simp [h0, h1, basisVec, SaddleStructure.fieldUpstairs, SaddleStructure.turnedUpstairs] <;>
          ring
    rw [e]
    refine HasDerivAt.const_add _ ?_
    exact (((((hasDerivAt_id (0 : ℝ)).smul_const _).fun_add (sq.smul_const _)).fun_add
      (cu.smul_const _))).congr_deriv (by simp)
  · refine (line (basisVec 1)).unique ?_
    have e : (fun t : ℝ => upStructure s (y₀ + t • basisVec 1) (a, b • basisVec 2)) = fun t =>
        ((-b, (!₂[0, 0, a] : Space3)) : ℝ × Space3) + (t • ((0, (!₂[-(s * b), -(s * a), 0] : Space3))) +
          (t * t) • ((0, (!₂[0, 0, -(s * b) / 2] : Space3))) +
          (t * t * t) • ((0, (!₂[0, s * s * b / 2, 0] : Space3)))) := by
      funext t
      rw [upStructure_apply]
      refine Prod.ext ?_ (PiLp.ext fun i => ?_)
      · simp [h0, h1, basisVec]
      · fin_cases i <;>
          simp [h0, h1, basisVec, SaddleStructure.fieldUpstairs, SaddleStructure.turnedUpstairs] <;>
          ring
    rw [e]
    refine HasDerivAt.const_add _ ?_
    exact (((((hasDerivAt_id (0 : ℝ)).smul_const _).fun_add (sq.smul_const _)).fun_add
      (cu.smul_const _))).congr_deriv (by simp)

/-- A field of endomorphisms of the symplectisation of the tube that is the one upstairs has,
read in the chart at a point of the axis, its derivatives. -/
theorem fderiv_chart (s c a b : ℝ) {F : Space3 → ℝ × Space3 →L[ℝ] ℝ × Space3}
    (G : SolidTube → ℝ × Space3 →L[ℝ] ℝ × Space3)
    (hG : ∀ y, G (SolidTube.proj y) = upStructure s y)
    (hF : ∀ y, F y = ((ContinuousLinearMap.id ℝ ℝ).prodMap (tangentCoordChange (𝓡 3)
        ((extChartAt (𝓡 3) (SaddleTube.axis c)).symm y) (SaddleTube.axis c)
        ((extChartAt (𝓡 3) (SaddleTube.axis c)).symm y))).comp
      ((G ((extChartAt (𝓡 3) (SaddleTube.axis c)).symm y)).comp
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (tangentCoordChange (𝓡 3) (SaddleTube.axis c)
          ((extChartAt (𝓡 3) (SaddleTube.axis c)).symm y)
          ((extChartAt (𝓡 3) (SaddleTube.axis c)).symm y))))) :
    fderiv ℝ F (extChartAt (𝓡 3) (SaddleTube.axis c) (SaddleTube.axis c)) (basisVec 0)
        (a, b • basisVec 2) = (0, (!₂[s * a, -(s * b), 0] : Space3)) ∧
      fderiv ℝ F (extChartAt (𝓡 3) (SaddleTube.axis c) (SaddleTube.axis c)) (basisVec 1)
        (a, b • basisVec 2) = (0, (!₂[-(s * b), -(s * a), 0] : Space3)) := by
  set x := SaddleTube.axis c
  have key : ∀ y : Space3, ∀ q : SolidTube, q = SolidTube.proj y →
      q ∈ (extChartAt (𝓡 3) x).source →
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (tangentCoordChange (𝓡 3) q x q)).comp
        ((G q).comp ((ContinuousLinearMap.id ℝ ℝ).prodMap (tangentCoordChange (𝓡 3) x q q))) =
        upStructure s y := by
    rintro y q rfl h
    rw [SolidTube.tangentCoordChange_eq_id (mem_extChartAt_source _) h,
      SolidTube.tangentCoordChange_eq_id h (mem_extChartAt_source _), hG y]
    rfl
  have hev : F =ᶠ[𝓝 (extChartAt (𝓡 3) x x)] upStructure s := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓡 3) x] with y hy
    exact (hF y).trans (key y _ (SolidTube.extChartAt_symm_apply x y)
      ((extChartAt (𝓡 3) x).map_target hy))
  have hp : SolidTube.proj (extChartAt (𝓡 3) x x) = x :=
    (SolidTube.extChartAt_symm_apply x _).symm.trans
      ((extChartAt (𝓡 3) x).left_inv (mem_extChartAt_source x))
  rw [hev.fderiv_eq]
  exact fderiv_upStructure s (congrArg (fun q : SolidTube => q.1.1) hp)
    (congrArg (fun q : SolidTube => q.1.2) hp) a b

/-- A section of the plane of the tube along the cylinder. -/
def planeSection (f : ℂ → ℂ) : (k : Unit) → (cyl k).Domain → ℝ × Space3 := fun _ x =>
  OnePoint.rec (0, 0) (fun w => (0, (!₂[(f w).re, (f w).im, 0] : Space3))) x

/-- A function that is `1` far down the cylinder and `0` up it. -/
def bump (w : ℂ) : ℂ := (Real.smoothTransition (-(Real.log ‖w‖)) : ℝ)

/-- Turning a vector of the plane of the tube multiplies its coordinate by the imaginary unit. -/
theorem turn_eq (z : ℂ) : (!₂[-z.im, z.re, 0] : Space3) =
    !₂[(Complex.I * z).re, (Complex.I * z).im, 0] := by
  ext i
  fin_cases i <;> simp

/-- The derivative of a section of the plane, read in the charts. -/
theorem planeDeriv {f : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {w : ℂ} (hw : w ≠ 0) (hf : HasFDerivAt f L w)
    (h : ℂ) :
    (show ℂ →L[ℝ] ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z => (planeSection f () z).1)
        (show cylinder.Domain from (w : OnePoint ℂ))) h = 0 ∧
      EmbeddedContact.sectionDeriv (fun z => (cylinder.map z).2)
        (fun z => (planeSection f () z).2) (show cylinder.Domain from (w : OnePoint ℂ)) h =
        (!₂[(L h).re, (L h).im, 0] : Space3) := by
  refine ⟨?_, ?_⟩
  · have e : (fun z' : cylinder.Domain => (planeSection f () z').1) = fun _ => (0 : ℝ) := by
      funext x
      induction x using OnePoint.rec <;> rfl
    show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) _ (w : OnePoint ℂ) h = (0 : ℝ)
    rw [e]
    exact congrArg (fun L : ℂ →L[ℝ] ℝ => L h) mfderiv_const
  · let P : ℂ →L[ℝ] Space3 := Complex.reCLM.smulRight (basisVec 0) +
      Complex.imCLM.smulRight (basisVec 1)
    have hP : ∀ z : ℂ, (!₂[z.re, z.im, 0] : Space3) = P z := fun z => by
      ext i; fin_cases i <;> simp [P, basisVec]
    have hcont : ContinuousAt (fun x : cylinder.Domain => (cylinder.map x).2)
        (w : OnePoint ℂ) := (hasMFDerivAt_cylinderMap_snd 1 hw).continuousAt
    have hd : HasMFDerivAt 𝓘(ℝ, ℂ) (modelWithCornersSelf ℝ Space3)
        (fun z' : cylinder.Domain => tangentCoordChange (𝓡 3) (cylinder.map z').2
          (cylinder.map (w : OnePoint ℂ)).2 (cylinder.map z').2 (planeSection f () z').2)
        (show cylinder.Domain from (w : OnePoint ℂ))
        (show ℂ →L[ℝ] Space3 from P.comp L) := by
      refine hasMFDerivAt_of_coe ?_
      refine ((P.hasFDerivAt.comp w hf).hasMFDerivAt).congr_of_eventuallyEq ?_
      have hc' : ContinuousAt (fun v : ℂ => (cylinder.map (v : OnePoint ℂ)).2) w :=
        hcont.comp OnePoint.continuous_coe.continuousAt
      filter_upwards [hc'.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓡 3) _)] with v hv
      rw [SolidTube.tangentCoordChange_eq_id (mem_extChartAt_source _) hv]
      exact hP (f v)
    show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Space3) _ (w : OnePoint ℂ) h = _
    erw [hd.mfderiv]
    exact (hP (L h)).symm

/-- A smooth function gives a smooth field of the plane along the cylinder. -/
theorem contMDiffAt_plane {f : ℂ → ℂ} {w : ℂ} (hw : w ≠ 0) (hf : ContDiffAt ℝ ∞ f w) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
      (fun v : ℂ => (⟨(cylinder.map (v : OnePoint ℂ)).2, (!₂[(f v).re, (f v).im, 0] : Space3)⟩ :
        TangentBundle (𝓡 3) SolidTube)) w := by
  have hsnd : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun v : ℂ => (cylinder.map (v : OnePoint ℂ)).2) w := by
    have h : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun v => SolidTube.proj (branch 1 w v).2) w :=
      (SolidTube.contMDiff_proj ∞ _).comp w (contDiffAt_branch 1 hw).snd.contMDiffAt
    exact h.congr_of_eventuallyEq ((eventually_map_coe 1 hw).mono fun _ h => congrArg Prod.snd h)
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨hsnd, ?_⟩
  have hP : ContDiffAt ℝ ∞ (fun v => (!₂[(f v).re, (f v).im, 0] : Space3)) w := by
    rw [contDiffAt_euclidean]
    intro i
    fin_cases i
    · exact Complex.reCLM.contDiff.contDiffAt.comp w hf
    · exact Complex.imCLM.contDiff.contDiffAt.comp w hf
    · exact contDiffAt_const
  refine hP.contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hsnd.continuousAt.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := 𝓡 3) _)] with v hv
  show tangentCoordChange (𝓡 3) _ _ _ (!₂[(f v).re, (f v).im, 0] : Space3) = _
  rw [SolidTube.tangentCoordChange_eq_id (mem_extChartAt_source _) hv]
  rfl

end FarFloer.Taubes.SaddleCylinder

end
