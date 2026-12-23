/-
The product of the classes of two maps of a closed oriented surface to the circle.
-/
import Canon.Lemmas.Manifold.CircleLattice.Angle
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge
import Canon.Lemmas.Manifold.Integral.InteriorStokes
import Canon.Lemmas.Manifold.Integral.SupportParametrization

/-!
# The pairing of maps to the circle

Two smooth maps of a closed oriented surface to the unit circle have a product, the integral of the
product of their angular forms.  It is antisymmetric and additive, and vanishes if one of the maps
is null-homotopic.

## Main definitions

* `FurtherProofs.PropertyP.circlePairing`

## Main results

* `FurtherProofs.PropertyP.circlePairing_mul_left`
* `FurtherProofs.PropertyP.circlePairing_exp_left`
-/

noncomputable section

open Set Complex Manifold
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- The product of the angular forms of two maps to the circle. -/
def angularWedge (f b : S → ℂ) : (x : S) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ :=
  wedgeOne (𝓡 2) (ContinuousLinearMap.mul ℝ ℝ) (angularForm (𝓡 2) f) (angularForm (𝓡 2) b)

variable {f g b : S → ℂ} {η : S → ℝ}

/-- The product of the angular forms is antisymmetric. -/
theorem angularWedge_swap (f b : S → ℂ) : angularWedge b f = -angularWedge f b := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hv : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  change wedgeOne (𝓡 2) _ _ _ x _ = -wedgeOne (𝓡 2) _ _ _ x _
  rw [wedgeOne_apply_one, wedgeOne_apply_one]
  simp only [ContinuousLinearMap.mul_apply']
  ring

variable [IsManifold (𝓡 2) ∞ S]

/-- The product of the angular forms is smooth. -/
theorem isSmoothForm_angularWedge (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f) (hf1 : ∀ s, ‖f s‖ = 1)
    (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b) (hb1 : ∀ s, ‖b s‖ = 1) :
    IsSmoothForm (𝓡 2) (angularWedge f b) :=
  IsSmoothForm.wedgeOne _ (CircleLattice.smooth_closed_angularForm hf hf1).1
    (CircleLattice.smooth_closed_angularForm hb hb1).1

variable [T2Space S] [CompactSpace S] (o : Manifold.Orientation (𝓡 2) S)

/-- The product of the classes of two maps of a closed oriented surface to the circle. -/
def circlePairing (f b : S → ℂ) : ℝ :=
  Manifold.integral (𝓡 2) o (angularWedge f b)

section

variable (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f) (hf1 : ∀ s, ‖f s‖ = 1)
  (hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ g) (hg1 : ∀ s, ‖g s‖ = 1)
  (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b) (hb1 : ∀ s, ‖b s‖ = 1)

include hf hf1 hb hb1

/-- The pairing is antisymmetric. -/
theorem circlePairing_swap : circlePairing o b f = -circlePairing o f b := by
  have h {α β : (x : S) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ} (hα : IsSmoothForm (𝓡 2) α)
      (hβ : IsSmoothForm (𝓡 2) β) := integral_add_of_continuousInCharts (𝓡 2) o
    hα.continuousInCharts hβ.continuousInCharts finrank_euclideanSpace_fin.symm
  have h0 := h (isSmoothForm_zero (I := 𝓡 2) (M := S)) isSmoothForm_zero
  simp only [Pi.zero_apply, add_zero] at h0
  refine eq_neg_of_add_eq_zero_left ((h (isSmoothForm_angularWedge hb hb1 hf hf1)
    (isSmoothForm_angularWedge hf hf1 hb hb1)).symm.trans (Eq.trans (congrArg _ (funext fun x => ?_))
      (left_eq_add.1 h0)))
  rw [angularWedge_swap f b]
  exact neg_add_cancel _

include hg hg1

/-- The pairing is additive in the second map. -/
theorem circlePairing_mul_right :
    circlePairing o b (fun s => f s * g s) = circlePairing o b f + circlePairing o b g := by
  refine Eq.trans (congrArg (Manifold.integral (𝓡 2) o) ?_) (integral_add_of_continuousInCharts
    (𝓡 2) o (isSmoothForm_angularWedge hb hb1 hf hf1).continuousInCharts
    (isSmoothForm_angularWedge hb hb1 hg hg1).continuousInCharts finrank_euclideanSpace_fin.symm)
  refine Eq.trans (congrArg (wedgeOne (𝓡 2) _ _) ?_) (wedgeOne_add_right _ _ _ _)
  funext x
  exact angularForm_mul (𝓡 2) (hf.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
    (hf1 x) (hg1 x)

/-- **The pairing is additive.** -/
theorem circlePairing_mul_left :
    circlePairing o (fun s => f s * g s) b = circlePairing o f b + circlePairing o g b := by
  have h : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun s => f s * g s :=
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff (hf.prodMk_space hg)
  rw [circlePairing_swap o hb hb1 h fun s => by rw [norm_mul, hf1, hg1, one_mul],
    circlePairing_swap o hb hb1 hf hf1, circlePairing_swap o hb hb1 hg hg1,
    circlePairing_mul_right o hf hf1 hg hg1 hb hb1, neg_add]

end

/-- **Null-homotopic maps pair to zero.** -/
theorem circlePairing_exp_left (hη : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ η)
    (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b) (hb1 : ∀ s, ‖b s‖ = 1) :
    circlePairing o (fun s => exp (η s * I)) b = 0 := by
  obtain ⟨h1, h2⟩ := CircleLattice.smooth_closed_angularForm hb hb1
  have hη' : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun s => (2 * Real.pi)⁻¹ * η s := contMDiff_const.mul hη
  refine Eq.trans (congrArg (Manifold.integral (𝓡 2) o) ?_)
    (integral_extDeriv_eq_zero o finrank_euclideanSpace_fin.symm (IsSmoothForm.fun_smul hη' h1))
  rw [extDeriv_fun_smul hη' h1, h2]
  have h3 : angularForm (𝓡 2) (fun s => exp (η s * I)) =
      differential (𝓡 2) fun s => (2 * Real.pi)⁻¹ * η s := by
    funext x
    refine ContinuousAlternatingMap.ext fun v => ?_
    have hv : v = ![v 0] := by
      funext i
      fin_cases i
      rfl
    have h4 := angularForm_exp_apply (𝓡 2) (hη'.mdifferentiableAt (x := x) (by simp)) v
    have h5 : (fun s => exp (η s * I)) =
        fun s => exp (2 * Real.pi * ((2 * Real.pi)⁻¹ * η s : ℝ) * I) := funext fun s => by
      push_cast
      field_simp
    rw [h5, h4, hv]
    exact (differential_apply (hη'.mdifferentiableAt (by simp)) _).symm
  have h4 : (fun x => ((2 * Real.pi)⁻¹ * η x) •
      (0 : (x : S) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ) x) = 0 := funext fun x => smul_zero _
  rw [h4, add_zero, ← h3]
  rfl

/-- The pairing does not change when the first map changes by a null-homotopic one. -/
theorem circlePairing_mul_exp_left (hη : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ η)
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f) (hf1 : ∀ s, ‖f s‖ = 1)
    (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b) (hb1 : ∀ s, ‖b s‖ = 1) :
    circlePairing o (fun s => f s * exp (η s * I)) b = circlePairing o f b := by
  have h : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun s => exp (η s * I) :=
    ((ofRealCLM.contDiff.mul contDiff_const).cexp).comp_contMDiff hη
  rw [circlePairing_mul_left o hf hf1 h (fun s => norm_exp_ofReal_mul_I _) hb hb1,
    circlePairing_exp_left o hη hb hb1, add_zero]

end FurtherProofs.PropertyP
