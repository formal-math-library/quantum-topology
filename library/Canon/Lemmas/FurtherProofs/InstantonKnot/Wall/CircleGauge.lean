/-
Gauge transformations with complex values.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.Splitting

/-!
# Gauge transformations with complex values

The functions with complex values of norm one are gauge transformations of the bundle of quaternion
algebras of a line bundle.  They rotate the fibres of the line bundle.

## Main result

* `FurtherProofs.InstantonKnot.LineBundle.gaugeTransform_coe`: the transforms of connections.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The rotations fix the complex numbers. -/
theorem lineTurn_coe (c : Circle) (z : ℂ) : lineTurn c (z : ℍ[ℝ]) = z := by
  have h : (⟨0, 0⟩ : ℂ) = 0 := rfl
  ext <;> simp [lineTurn_apply, re_ofPair, imI_ofPair, imJ_ofPair, imK_ofPair, h]

/-- Conjugation with a complex number of norm one. -/
theorem inv_mul_mul_eq_lineTurn (c : Circle) (p : ℍ[ℝ]) :
    ((c : ℂ) : ℍ[ℝ])⁻¹ * p * ((c : ℂ) : ℍ[ℝ]) = lineTurn (c⁻¹ ^ 2) p := by
  have h := normSq_circle c
  have h0 : ((c : ℂ) : ℍ[ℝ]) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_coeComplex, Circle.norm_coe]
    exact one_ne_zero
  have h1 : ((c⁻¹ ^ 2 : Circle) : ℂ) = (starRingEnd ℂ) (c : ℂ) ^ 2 := by
    rw [Circle.coe_pow, Circle.coe_inv_eq_conj]
  rw [mul_assoc, inv_mul_eq_iff_eq_mul₀ h0, lineTurn_apply, h1]
  ext <;> simp [re_ofPair, imI_ofPair, imJ_ofPair, imK_ofPair, pow_two]
  · ring
  · ring
  · linear_combination (-((c : ℂ).re * p.imJ + (c : ℂ).im * p.imK)) * h
  · linear_combination ((c : ℂ).im * p.imJ - (c : ℂ).re * p.imK) * h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} (L : LineBundle T) {v : M → Circle}

/-- **Gauge transformations with complex values** of norm one. -/
theorem LineBundle.coe_mem_gaugeGroup (hv : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => (v x : ℂ)) :
    (fun x => ((v x : ℂ) : ℍ[ℝ])) ∈ L.toQuaternionBundle.gaugeGroup :=
  ⟨MetricBundle.isSmooth_iff.2 fun x => L.isParallel_ofComplex.isSmoothAt (hv x), fun x => by
    rw [norm_coeComplex, Circle.norm_coe]⟩

/-- **Transforms of connections** by functions with complex values of norm one. -/
theorem LineBundle.gaugeTransform_coe (hv : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => (v x : ℂ))
    {ρ : Fin n → ℝ} {x : M} (hρ : ∀ i, frameDeriv T.frame i (fun y => (v y : ℂ)) x =
      (ρ i : ℂ) * Complex.I * v x) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (i : Fin n) :
    L.toQuaternionBundle.gaugeTransform (fun y => ((v y : ℂ) : ℍ[ℝ])) A x i =
      lineTurn ((v x)⁻¹ ^ 2) (A x i) + ρ i • ((Complex.I : ℂ) : ℍ[ℝ]) := by
  have h0 : ((v x : ℂ) : ℍ[ℝ]) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_coeComplex, Circle.norm_coe]
    exact one_ne_zero
  have h1 : L.toQuaternionBundle.deriv i (fun y => ((v y : ℂ) : ℍ[ℝ])) x =
      ((frameDeriv T.frame i (fun y => (v y : ℂ)) x : ℂ) : ℍ[ℝ]) :=
    (L.isParallel_ofComplex.deriv ((hv x).mdifferentiableAt (by simp)) i).trans
      (congrArg _ (MetricBundle.deriv_trivial i _ x))
  rw [QuaternionBundle.gaugeTransform_apply, inv_mul_mul_eq_lineTurn, h1, hρ, mul_comm _ (v x : ℂ),
    Quaternion.coeComplex_mul, inv_mul_cancel_left₀ h0, Quaternion.coeComplex_mul,
    Quaternion.coeComplex_coe, Quaternion.coe_mul_eq_smul]

end FurtherProofs.InstantonKnot
