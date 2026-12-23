/-
The gauged structures are the scalings of those at the parameter one.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.Setting
import Canon.Lemmas.FloerAnalysis.TRI.ScaledFrame

/-!
# Scalings in a gauge

A gauge followed by the fibre derivative of the chart family commutes with `i`, so reading in it
commutes with scaling towards `i`: the gauged structures at a point are the scalings of the one at
the parameter one, which is in the domain of scaling and squares to minus one.

## Main results

* `FloerTheory.RectangleSigns.gaugedStructure_scaling`: the scalings.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.RectangleSigns

/-- Conjugation by a complex linear isomorphism keeps the domain of scaling and commutes with
scaling. -/
theorem scaling_inverse_conj {d : ℕ} {A M : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hM : IsUnit M)
    (hMI : M * Scaling.mulI (Fin d → ℂ) = Scaling.mulI (Fin d → ℂ) * M) (hA : A * A = -1)
    (hu : IsUnit (A + Scaling.mulI (Fin d → ℂ)))
    (hs : ∀ σ ∈ Icc (0 : ℝ) 1, IsUnit (1 + σ • Scaling.deviation A)) :
    (Ring.inverse M * A * M) * (Ring.inverse M * A * M) = -1 ∧
      IsUnit (Ring.inverse M * A * M + Scaling.mulI (Fin d → ℂ)) ∧
      ∀ σ ∈ Icc (0 : ℝ) 1,
        IsUnit (1 + σ • Scaling.deviation (Ring.inverse M * A * M)) ∧
          Scaling.scaleToI σ (Ring.inverse M * A * M) =
            Ring.inverse M * Scaling.scaleToI σ A * M := by
  obtain ⟨m, rfl⟩ := hM
  have hi : (↑m⁻¹ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) * Scaling.mulI (Fin d → ℂ) =
      Scaling.mulI (Fin d → ℂ) * ↑m⁻¹ :=
    ((Units.eq_inv_mul_iff_mul_eq m).2
      (by rw [← mul_assoc, hMI, mul_assoc, m.mul_inv, mul_one])).symm
  rw [Ring.inverse_unit]
  have hc : ∀ X : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), (↑m⁻¹ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) * X * ↑m =
      (↑m⁻¹ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) * X * ↑(m⁻¹)⁻¹ := fun X => by rw [inv_inv]
  refine ⟨?_, ?_, fun σ hσ => ⟨?_, ?_⟩⟩
  · calc (↑m⁻¹ * A * ↑m) * (↑m⁻¹ * A * ↑m)
        = ↑m⁻¹ * (A * (↑m * ↑m⁻¹) * A) * ↑m := by noncomm_ring
      _ = -1 := by
        rw [m.mul_inv, mul_one, hA]
        refine ContinuousLinearMap.ext fun v => ?_
        have h := DFunLike.congr_fun m.inv_mul v
        rw [mul_apply_eq_comp, one_apply_eq_self] at h
        simp [h]
  · have e : (↑m⁻¹ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) * A * ↑m + Scaling.mulI (Fin d → ℂ) =
        ↑m⁻¹ * (A + Scaling.mulI (Fin d → ℂ)) * ↑m := by
      rw [mul_add, add_mul, hi, mul_assoc (Scaling.mulI (Fin d → ℂ)), m.inv_mul, mul_one]
    rw [e]
    exact ((m⁻¹).isUnit.mul hu).mul m.isUnit
  · have e : 1 + σ • Scaling.deviation
        ((↑m⁻¹ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) * A * (Units.val m)) =
        (↑m⁻¹ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) * (1 + σ • Scaling.deviation A) * (Units.val m) := by
      rw [hc, Scaling.deviation_conj m⁻¹ hi hu, inv_inv, mul_add, add_mul, mul_one, m.inv_mul]
      exact congrArg (1 + ·) (ContinuousLinearMap.ext fun v => by simp [mul_apply_eq_comp])
    rw [e]
    exact ((m⁻¹).isUnit.mul (hs σ hσ)).mul m.isUnit
  · rw [hc, Scaling.scaleToI_conj m⁻¹ hi σ hu (hs σ hσ), inv_inv]

section Multi

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)
  {J : RectangleFields D.Surface D.d} {H : ℝ}
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d} {f : ℝ × ℝ → Fin D.d → ℂ}
  {G : ℝ × ℝ → RealLinearMaps D.d} {y : ℝ × ℝ} (hy : y ∈ rectangleStrip H)
  (hj : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
    fun _ => J (H, trianglePoint y))
  (hinv : (GLUB.fibreDeriv Φ (y, f y)).IsInvertible) (hu : IsUnit (G y))
  (hi : G y * Gauge.mulI D.d = IndexBridge.chartI Φ (y, f y) * G y)
include hy hj hinv hu hi

/-- **The gauged structures are scalings** of the one at the parameter one, in the domain of
scaling. -/
theorem gaugedStructure_scaling :
    gaugedStructure J H Φ f G (1, y) * gaugedStructure J H Φ f G (1, y) = -1 ∧
      IsUnit (gaugedStructure J H Φ f G (1, y) + Scaling.mulI (Fin D.d → ℂ)) ∧
      ∀ σ ∈ Icc (0 : ℝ) 1,
        IsUnit (1 + σ • Scaling.deviation (gaugedStructure J H Φ f G (1, y))) ∧
          gaugedStructure J H Φ f G (σ, y) =
            Scaling.scaleToI σ (gaugedStructure J H Φ f G (1, y)) := by
  obtain ⟨k, k', hkk⟩ := MultiAnalyticData.exists_families_ne D
  set A := Scaling.modelMap (J (H, trianglePoint y) (Φ (y, f y)))
  set M := GLUB.fibreDeriv Φ (y, f y) * G y with hMdef
  have hM : IsUnit M := (IndexBridge.isUnit_of_isInvertible hinv).mul hu
  have hMI : M * Scaling.mulI (Fin D.d → ℂ) = Scaling.mulI (Fin D.d → ℂ) * M := by
    show M * Gauge.mulI D.d = Gauge.mulI D.d * M
    rw [hMdef, mul_assoc, hi, ← mul_assoc, (IndexBridge.fibreDeriv_mul_chartI hinv).1, mul_assoc]
  have hA : A * A = -1 := ContinuousLinearMap.ext fun v =>
    hj.1.1 0 (left_mem_Icc.2 zero_le_one) (Φ (y, f y)) v
  have hus : ∀ σ ∈ Icc (0 : ℝ) 1,
      IsUnit (A + Scaling.mulI (Fin D.d → ℂ)) ∧ IsUnit (1 + σ • Scaling.deviation A) :=
    fun σ hσ => (Δ.pairData k k' hkk).toNearlySymmetricData.isUnit_scaling hj
      (left_mem_Icc.2 zero_le_one) (Φ (y, f y)) hσ
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨e₁, e₂, e₃⟩ := scaling_inverse_conj hM hMI hA (hus 1 h1).1 fun σ hσ => (hus σ hσ).2
  have hK : ∀ σ, gaugedStructure J H Φ f G (σ, y) =
      Ring.inverse M * Scaling.scaleToI σ A * M := fun σ => by
    refine ContinuousLinearMap.ext fun v => (ContinuousLinearMap.isUnit_iff_bijective.1 hM).1 ?_
    rw [gaugedStructure, stripStructure_of_mem hy]
    refine ((fibreFrame_scaledFrame (Q := fun q => G q.1) (j := J (H, trianglePoint y))
      hinv hu hi).2.2 σ v).trans ?_
    exact (DFunLike.congr_fun (Ring.mul_inverse_cancel _ hM) (Scaling.scaleToI σ A (M v))).symm
  have hK1 : gaugedStructure J H Φ f G (1, y) = Ring.inverse M * A * M := by
    rw [hK, Scaling.scaleToI_one hA (hus 1 h1).1]
  rw [hK1]
  exact ⟨e₁, e₂, fun σ hσ => ⟨(e₃ σ hσ).1, (hK σ).trans (e₃ σ hσ).2.symm⟩⟩

end Multi

end FloerTheory.RectangleSigns

end
