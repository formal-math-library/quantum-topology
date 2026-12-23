/-
Comparison of integrals between coordinate systems.
-/
import Canon.Lemmas.Gauge.CylinderDecay.Pairing

/-!
# Pull-back of integrals along changes of coordinates

Integrals over compact sets of functions that are not negative pull back along changes of
coordinates with bounded constants.

## Main results

* `Gauge.CylinderDecay.Model.exists_setIntegral_comp_le`: pull-back along a change of coordinates.
-/

open scoped RealInnerProductSpace ContDiff Topology
open Filter Set MeasureTheory Function

noncomputable section

namespace Gauge.CylinderDecay

namespace Model

variable {ι : Type*} [Fintype ι] (Y : Model ι)

/-- The Jacobian matrix of a change of coordinates is continuous. -/
theorem continuousOn_jac (γ δ : ι) (i j : Fin 3) :
    ContinuousOn (fun x => jac (Y.τ γ δ) x i j) (Y.O γ δ) :=
  (continuous_apply j).comp_continuousOn
    (contDiffOn_pd (Y.isOpen_O γ δ) (Y.τ_smooth γ δ) i).continuousOn

/-- The Jacobian determinant of a change of coordinates is continuous. -/
theorem continuousOn_det_jac (γ δ : ι) :
    ContinuousOn (fun x => (jac (Y.τ γ δ) x).det) (Y.O γ δ) := by
  simp only [Matrix.det_fin_three]
  have h := Y.continuousOn_jac γ δ
  fun_prop

/-- The integral of a pull-back over a compact set, weighted by the Jacobian determinant, is the
integral over the image. -/
theorem setIntegral_det_comp {γ δ : ι} {K : Set Coord} (hK : IsCompact K) (hKO : K ⊆ Y.O γ δ)
    (f : Coord → ℝ) :
    ∫ x in K, (jac (Y.τ γ δ) x).det * f (Y.τ γ δ x) = ∫ y in Y.τ γ δ '' K, f y := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hK.measurableSet
    (fun x hx => (Y.differentiableAt_τ (hKO hx)).hasFDerivAt.hasFDerivWithinAt)
    (fun a ha b hb hab => by rw [← Y.τ_τ (hKO ha), ← Y.τ_τ (hKO hb), hab])]
  refine setIntegral_congr_fun hK.measurableSet fun x hx => ?_
  simp [det_fderiv_eq, abs_of_pos (Y.det_pos γ δ x (hKO hx))]

/-- **Pull-back along a change of coordinates.**  The integral over a compact set of a pulled back
function that is not negative is at most a multiple of the integral of the function. -/
theorem exists_setIntegral_comp_le {γ δ : ι} {K L : Set Coord} (hK : IsCompact K)
    (hKO : K ⊆ Y.O γ δ) (hL : IsCompact L) (hm : MapsTo (Y.τ γ δ) K L) :
    ∃ C, 0 ≤ C ∧ ∀ f : Coord → ℝ, ContinuousOn f L → (∀ y ∈ L, 0 ≤ f y) →
      ∫ x in K, f (Y.τ γ δ x) ≤ C * ∫ y in L, f y := by
  obtain ⟨c, hc, hle⟩ : ∃ c > 0, ∀ x ∈ K, c ≤ (jac (Y.τ γ δ) x).det :=
    hK.exists_forall_le' ((Y.continuousOn_det_jac γ δ).mono hKO)
      fun x hx => Y.det_pos γ δ x (hKO hx)
  refine ⟨c⁻¹, (inv_pos.2 hc).le, fun f hf h0 => ?_⟩
  have hτ : ContinuousOn (Y.τ γ δ) K := (Y.τ_smooth γ δ).continuousOn.mono hKO
  have hfc : ContinuousOn (fun x => f (Y.τ γ δ x)) K := hf.comp hτ hm
  have h1 : ∫ x in K, c * f (Y.τ γ δ x) ≤
      ∫ x in K, (jac (Y.τ γ δ) x).det * f (Y.τ γ δ x) :=
    setIntegral_mono_on ((continuousOn_const.mul hfc).integrableOn_compact hK)
      ((((Y.continuousOn_det_jac γ δ).mono hKO).mul hfc).integrableOn_compact hK)
      hK.measurableSet fun x hx => mul_le_mul_of_nonneg_right (hle x hx) (h0 _ (hm hx))
  rw [integral_const_mul, Y.setIntegral_det_comp hK hKO f] at h1
  have h2 : ∫ y in Y.τ γ δ '' K, f y ≤ ∫ y in L, f y :=
    setIntegral_mono_set (hf.integrableOn_compact hL)
      (ae_restrict_of_forall_mem hL.measurableSet h0)
      (LE.le.eventuallyLE hm.image_subset)
  rw [inv_mul_eq_div, le_div_iff₀ hc]
  linarith

end Model

end Gauge.CylinderDecay

end
