/-
The values of the operators of the half plane with marked points.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.SmoothSections

/-!
# The values of the operators

## Main results

* `ScaledHalfPlane.isBoundedField_symbol`: terms that are continuous and bounded at the scale.
* `ScaledHalfPlane.coeFn_operator`: the operator in the scaled jet.
-/

open MeasureTheory Set
open KnotContact (upperHalf)
open FloerAnalysis (GLUA.IsBoundedField GLUA.coeFn_pointwiseOperator)

noncomputable section

namespace ScaledHalfPlane

variable {d : ℕ} {X : Finset ℂ} {w : ℂ → ℝ} {B : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}

theorem symbol_apply (X : Finset ℂ) (B : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) (z : ℂ)
    (j : (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) :
    symbol X B z j = scale X z • B z j.1 + (j.2.1 + Complex.I • j.2.2) :=
  rfl

/-- The operator with a continuous term of order zero that is bounded at the scale is bounded. -/
theorem isBoundedField_symbol (hX : IsMarking X) (hB : ContinuousOn B (upperHalf \ X)) {C : ℝ}
    (hC : ∀ z ∈ upperHalf \ X, scale X z * ‖B z‖ ≤ C) :
    GLUA.IsBoundedField (area X w) (symbol X B) := by
  refine ⟨(aestronglyMeasurable_of_continuousOn (X := X) (continuousOn_clm_apply.2 fun j =>
    ?_)).mono_ac (area_absolutelyContinuous X w), C + 2, (ae_mem_area X w).mono fun z hz => ?_⟩
  · simp only [symbol_apply]
    exact ((continuousOn_scale hX).smul (hB.clm_apply continuousOn_const)).add continuousOn_const
  · have hs := scale_pos hX.1 (z := z) hz.2
    have h0 := (mul_nonneg hs.le (norm_nonneg (B z))).trans (hC z hz)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun j => ?_
    have h1 : ‖scale X z • B z j.1‖ ≤ C * ‖j‖ := by
      rw [norm_smul, Real.norm_of_nonneg hs.le]
      calc scale X z * ‖B z j.1‖ ≤ scale X z * (‖B z‖ * ‖j.1‖) := by
            gcongr
            exact (B z).le_opNorm _
        _ = scale X z * ‖B z‖ * ‖j.1‖ := by ring
        _ ≤ C * ‖j‖ := by gcongr; exacts [hC z hz, norm_fst_le j]
    have h2 : ‖j.2.1‖ ≤ ‖j‖ := (norm_fst_le _).trans (norm_snd_le j)
    have h3 : ‖Complex.I • j.2.2‖ ≤ ‖j‖ := by
      rw [norm_smul, Complex.norm_I, one_mul]
      exact (norm_snd_le _).trans (norm_snd_le j)
    rw [symbol_apply]
    linarith [norm_add_le (scale X z • B z j.1) (j.2.1 + Complex.I • j.2.2),
      norm_add_le j.2.1 (Complex.I • j.2.2)]

/-- The values of an operator with a bounded term. -/
theorem coeFn_operator {F : ℝ → Submodule ℝ (Fin d → ℂ)}
    (hB : GLUA.IsBoundedField (area X w) (symbol X B)) (ξ : sections X w F) :
    operator X w F B ξ =ᵐ[area X w] fun z => symbol X B z (ξ.1 z) := by
  rw [operator, dif_pos hB]
  exact GLUA.coeFn_pointwiseOperator _ hB ξ.1

end ScaledHalfPlane

end
