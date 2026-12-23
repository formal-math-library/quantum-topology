/-
The product connection of the units of the real numbers is flat.
-/
import Canon.Gauge.FlatConnectionSpace
import Canon.Lemmas.Gauge.ProductUnitsBundle
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Flatness of the product connection of the units of the real numbers

Over a manifold without boundary the form `u⁻¹ du` of the second factor of `M × ℝˣ` reads in a
chart as `t⁻¹ dt`, a closed form, so the connection is flat.

* `PrincipalBundle.productUnitsForm_real_mem_flatConnections`
-/

open MulOpposite Set LieGroup
open scoped Manifold ContDiff Topology

noncomputable section

namespace PrincipalBundle

variable {M : Type} [TopologicalSpace M] {EM HM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [ChartedSpace HM M] [IsManifold IM ∞ M]

omit [IsManifold IM ∞ M] in
/-- The derivative of the unit component of the product. -/
theorem hasMFDerivAt_productUnits_val (p : M × ℝˣ) :
    HasMFDerivAt (IM.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun q : M × ℝˣ => ((q.2 : ℝˣ) : ℝ)) p
      (ContinuousLinearMap.snd ℝ EM ℝ) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Units.val : ℝˣ → ℝ) p.2 :=
    (Units.contMDiff_val (n := ∞)).mdifferentiableAt (by simp)
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (extChartAt 𝓘(ℝ, ℝ) p.2) p.2 = ContinuousLinearMap.id ℝ ℝ :=
    mfderiv_extChartAt_self
  have he : (extChartAt 𝓘(ℝ, ℝ) p.2 : ℝˣ → ℝ) = Units.val := rfl
  rw [he] at h2
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Units.val : ℝˣ → ℝ) p.2 (ContinuousLinearMap.id ℝ ℝ) :=
    h2 ▸ h1.hasMFDerivAt
  exact h3.comp p (hasMFDerivAt_snd (I := IM) (I' := 𝓘(ℝ, ℝ)) p)

/-- In a chart the product connection reads `t⁻¹ dt`. -/
theorem formInChart_productUnitsForm_real_eventuallyEq (p : M × ℝˣ) :
    LieGroup.formInChart 𝓘(ℝ, ℝ) (IM.prod 𝓘(ℝ, ℝ)) (X := M × ℝˣ) (productUnitsForm M ℝ IM) p
      =ᶠ[𝓝[range (IM.prod 𝓘(ℝ, ℝ))] (extChartAt (IM.prod 𝓘(ℝ, ℝ)) p p)]
      fun y => .ofSubsingleton ℝ (EM × ℝ) ℝ (0 : Fin 1)
        ((y.2)⁻¹ • ContinuousLinearMap.snd ℝ EM ℝ) := by
  filter_upwards [extChartAt_target_mem_nhdsWithin p] with y hy
  have hs : (((extChartAt (IM.prod 𝓘(ℝ, ℝ)) p).symm y).2 : ℝ) = y.2 :=
    congrArg Prod.snd ((extChartAt (IM.prod 𝓘(ℝ, ℝ)) p).right_inv hy)
  have h1 := (hasMFDerivAt_productUnits_val IM
    ((extChartAt (IM.prod 𝓘(ℝ, ℝ)) p).symm y)).comp_hasMFDerivWithinAt
      y (mdifferentiableWithinAt_extChartAt_symm hy).hasMFDerivWithinAt
  have h2 : HasMFDerivWithinAt 𝓘(ℝ, EM × ℝ) 𝓘(ℝ, ℝ) Prod.snd (range (IM.prod 𝓘(ℝ, ℝ))) y
      (ContinuousLinearMap.snd ℝ EM ℝ) :=
    ((ContinuousLinearMap.snd ℝ EM ℝ).hasFDerivAt.hasMFDerivAt).hasMFDerivWithinAt
  have h3 := h1.congr_of_eventuallyEq (f₁ := Prod.snd) ?_ ?_
  · have hu : UniqueMDiffWithinAt 𝓘(ℝ, EM × ℝ) (range (IM.prod 𝓘(ℝ, ℝ))) y :=
      uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 ((IM.prod 𝓘(ℝ, ℝ)).uniqueDiffOn y
        (extChartAt_target_subset_range p hy))
    have h4 := hu.eq h3 h2
    refine ContinuousAlternatingMap.ext fun v => ?_
    show ((((extChartAt (IM.prod 𝓘(ℝ, ℝ)) p).symm y).2⁻¹ : ℝˣ) : ℝ) *
      ((mfderivWithin 𝓘(ℝ, EM × ℝ) (IM.prod 𝓘(ℝ, ℝ)) (extChartAt (IM.prod 𝓘(ℝ, ℝ)) p).symm
        (range (IM.prod 𝓘(ℝ, ℝ))) y : EM × ℝ →L[ℝ] EM × ℝ) (v 0)).2 = (y.2)⁻¹ * (v 0).2
    rw [Units.val_inv_eq_inv_val, hs]
    exact congrArg ((y.2)⁻¹ * ·) (congrArg (fun L : EM × ℝ →L[ℝ] ℝ => L (v 0)) h4)
  · filter_upwards [extChartAt_target_mem_nhdsWithin_of_mem hy] with z hz
    exact (congrArg Prod.snd ((extChartAt (IM.prod 𝓘(ℝ, ℝ)) p).right_inv hz)).symm
  · exact (congrArg Prod.snd ((extChartAt (IM.prod 𝓘(ℝ, ℝ)) p).right_inv hy)).symm

/-- The product connection of the units of `ℝ` is flat. -/
theorem productUnitsForm_real_mem_flatConnections [IM.Boundaryless] :
    productUnitsForm M ℝ IM ∈
      (productUnits M ℝ).flatConnections 𝓘(ℝ, ℝ) (IM.prod 𝓘(ℝ, ℝ)) (isSmooth_productUnits M ℝ IM) := by
  refine ⟨isConnection_productUnitsForm IM, fun p v w => ?_⟩
  have hev := formInChart_productUnitsForm_real_eventuallyEq IM p
  unfold LieGroup.curvatureForm
  rw [Units.lie_real_eq_zero, add_zero, hev.extDerivWithin_eq
    (hev.self_of_nhdsWithin (mem_range_self _))]
  show extDerivWithin _ (range (IM.prod 𝓘(ℝ, ℝ))) _ _ = (0 : ℝ)
  rw [show range (IM.prod 𝓘(ℝ, ℝ)) = univ from ModelWithCorners.Boundaryless.range_eq_univ,
    extDerivWithin_univ]
  have hne : ((extChartAt (IM.prod 𝓘(ℝ, ℝ)) p p) : EM × ℝ).2 ≠ 0 := (p : M × ℝˣ).2.ne_zero
  set z : EM × ℝ := extChartAt (IM.prod 𝓘(ℝ, ℝ)) p p
  let F : (EM × ℝ) →L[ℝ] ((EM × ℝ) [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ContinuousLinearMap.smulRight ((-(z.2 ^ 2)⁻¹) • ContinuousLinearMap.snd ℝ EM ℝ)
      (ContinuousAlternatingMap.ofSubsingleton ℝ (EM × ℝ) ℝ (0 : Fin 1)
        (ContinuousLinearMap.snd ℝ EM ℝ)))
  have hd : HasFDerivAt (fun y : EM × ℝ => ContinuousAlternatingMap.ofSubsingleton ℝ (EM × ℝ) ℝ
      (0 : Fin 1) ((y.2)⁻¹ • ContinuousLinearMap.snd ℝ EM ℝ)) F z := by
    have h1 : HasFDerivAt (fun y : EM × ℝ => (y.2)⁻¹)
        ((-(z.2 ^ 2)⁻¹) • ContinuousLinearMap.snd ℝ EM ℝ) z :=
      (hasDerivAt_inv hne).comp_hasFDerivAt z (ContinuousLinearMap.snd ℝ EM ℝ).hasFDerivAt
    refine (h1.smul_const (ContinuousAlternatingMap.ofSubsingleton ℝ (EM × ℝ) ℝ (0 : Fin 1)
        (ContinuousLinearMap.snd ℝ EM ℝ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => ?_)
    ext u
    rfl
  rw [extDeriv, hd.fderiv]
  simp [F, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two,
    Fin.removeNth_apply]
  ring

end PrincipalBundle

end
