/-
The operators of Connes for vector functionals.
-/
import Canon.Lemmas.FurtherNotions.KosakiIndex.Formula
import Canon.Lemmas.VonNeumann.Bicommutant

/-!
# The operators of Connes for vector functionals

For the functional `x ↦ ⟪η, x η⟫` on `N` and an operator `w` of the commutant, `θ(w η, w η)` is
`w p w⋆`, where `p` is the projection onto the closure of `N η`.

## Main results

* `FurtherNotions.kosakiIndex.isNormalWeight_vectorWeight`: vector functionals are normal weights.
* `FurtherNotions.kosakiIndex.spatialForm_vectorWeight`: their operators of Connes.
-/

open scoped InnerProductSpace ENNReal NNReal
open Filter Topology VonNeumannAlgebra

noncomputable section

namespace FurtherNotions.kosakiIndex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N : VonNeumannAlgebra H}

/-- **Vector functionals are normal weights.** -/
theorem isNormalWeight_vectorWeight (N : VonNeumannAlgebra H) (η : H) :
    IsNormalWeight N (vectorWeight η) := by
  rw [funext (vectorWeight_eq η)]
  exact isNormalWeight_rowForm N _ η

/-- The projection onto the closure of `N η`. -/
def cyclicProjection (N : VonNeumannAlgebra H) (η : H) : H →L[ℂ] H :=
  (Bicommutant.orbitClosure N.toStarSubalgebra η).starProjection

/-- It is a projection. -/
theorem isStarProjection_cyclicProjection (N : VonNeumannAlgebra H) (η : H) :
    IsStarProjection (cyclicProjection N η) := isStarProjection_starProjection

/-- The projection onto the closure of `N η` is in the commutant. -/
theorem cyclicProjection_mem (N : VonNeumannAlgebra H) (η : H) :
    cyclicProjection N η ∈ N.commutant :=
  mem_commutant_iff.2 (Bicommutant.starProjection_orbitClosure_mem_centralizer _ η)

/-- The projection onto the closure of `N η` fixes `N η`. -/
theorem cyclicProjection_apply {x : H →L[ℂ] H} (hx : x ∈ N) (η : H) :
    cyclicProjection N η (x η) = x η :=
  Submodule.starProjection_eq_self_iff.2 (Bicommutant.apply_mem_orbitClosure _ η hx)

/-- The operator of Connes for a functional and its own vector. -/
private theorem spatialForm_self (η ζ : H) :
    spatialForm N (vectorWeight η) η ζ = ‖cyclicProjection N η ζ‖ₑ ^ 2 := by
  set p := cyclicProjection N η
  have hp : star p = p := (isStarProjection_cyclicProjection N η).isSelfAdjoint
  have hpp : p * p = p := (isStarProjection_cyclicProjection N η).isIdempotentElem
  have hpζ : ∀ y, p y = y → ⟪ζ, y⟫_ℂ = ⟪p ζ, y⟫_ℂ := fun y hy => by
    conv_lhs => rw [← hy, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, hp]
  refine le_antisymm (iSup₂_le fun x hx => iSup_le fun hφ => ?_) ?_
  · rw [vectorWeight_star_mul_self] at hφ
    rw [hpζ _ (cyclicProjection_apply hx η)]
    calc ‖⟪p ζ, x η⟫_ℂ‖ₑ ^ 2 ≤ (‖p ζ‖ₑ * ‖x η‖ₑ) ^ 2 := by gcongr; exact enorm_inner_le _ _
      _ ≤ ‖p ζ‖ₑ ^ 2 := by rw [mul_pow]; exact mul_le_of_le_one_right' hφ
  set S := spatialForm N (vectorWeight η) η ζ with hS
  rcases eq_or_ne S ⊤ with h | h
  · rw [h]; exact le_top
  -- the bound on `N η` extends to the closure
  have h1 : ∀ x ∈ N, ‖⟪ζ, x η⟫_ℂ‖ₑ ^ 2 ≤ S * ‖x η‖ₑ ^ 2 := by
    intro x hx
    rcases eq_or_ne (x η) 0 with h0 | h0
    · simp [h0]
    set c : ℂ := ((‖x η‖⁻¹ : ℝ) : ℂ)
    have hc : ‖c‖ₑ ^ 2 * ‖x η‖ₑ ^ 2 = 1 := by
      rw [← mul_pow, ← enorm_smul, ← ofReal_norm, norm_smul, Complex.norm_real, norm_inv,
        norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0), ENNReal.ofReal_one, one_pow]
    have h2 : ‖c‖ₑ ^ 2 * ‖⟪ζ, x η⟫_ℂ‖ₑ ^ 2 ≤ S := by
      refine le_trans (le_of_eq ?_) (le_iSup₂_of_le (c • x)
        (N.toStarSubalgebra.smul_mem hx c) (le_iSup_of_le ?_ le_rfl))
      · rw [smul_apply, inner_smul_right, enorm_mul, mul_pow]
      · rw [vectorWeight_star_mul_self, smul_apply, enorm_smul, mul_pow, hc]
    calc ‖⟪ζ, x η⟫_ℂ‖ₑ ^ 2 = (‖c‖ₑ ^ 2 * ‖⟪ζ, x η⟫_ℂ‖ₑ ^ 2) * ‖x η‖ₑ ^ 2 := by
          rw [mul_right_comm, hc, one_mul]
      _ ≤ S * ‖x η‖ₑ ^ 2 := by gcongr
  have h2 : ‖⟪ζ, p ζ⟫_ℂ‖ₑ ^ 2 ≤ S * ‖p ζ‖ₑ ^ 2 := by
    have hcl : IsClosed {y : H | ‖⟪ζ, y⟫_ℂ‖ₑ ^ 2 ≤ S * ‖y‖ₑ ^ 2} :=
      isClosed_le ((ENNReal.continuous_pow 2).comp (continuous_const.inner continuous_id).enorm)
        ((ENNReal.continuous_const_mul h).comp ((ENNReal.continuous_pow 2).comp continuous_enorm))
    refine closure_minimal ?_ hcl
      ((Bicommutant.orbitClosure N.toStarSubalgebra η).starProjection_apply_mem ζ)
    rintro _ ⟨x, hx, rfl⟩
    exact h1 x hx
  rcases eq_or_ne (p ζ) 0 with h0 | h0
  · simp [h0]
  rw [hpζ _ (by rw [← mul_apply_eq_comp, hpp]), inner_self_eq_norm_sq_to_K, enorm_pow] at h2
  change (‖((‖p ζ‖ : ℝ) : ℂ)‖ₑ ^ 2) ^ 2 ≤ _ at h2
  rw [← ofReal_norm, Complex.norm_real, norm_norm, ofReal_norm, sq (‖p ζ‖ₑ ^ 2)] at h2
  have h3 : ‖p ζ‖ₑ ^ 2 ≠ 0 := pow_ne_zero 2 (enorm_ne_zero.2 h0)
  exact (ENNReal.mul_le_mul_iff_left h3 (by simp)).1 h2

/-- **The operators of Connes for a vector functional.** -/
theorem spatialForm_vectorWeight (η : H) {w : H →L[ℂ] H} (hw : w ∈ N.commutant) (ζ : H) :
    ENNReal.ofReal ((w * cyclicProjection N η * star w).reApplyInnerSelf ζ) =
      spatialForm N (vectorWeight η) (w η) ζ := by
  have h1 : spatialForm N (vectorWeight η) (w η) ζ =
      spatialForm N (vectorWeight η) η (star w ζ) :=
    iSup_congr fun x => iSup_congr fun hx => iSup_congr fun _ => by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
        ← mul_apply_eq_comp, ← mul_apply_eq_comp, mem_commutant_iff.1 hw x hx]
  have h2 : w * cyclicProjection N η * star w =
      star (cyclicProjection N η * star w) * (cyclicProjection N η * star w) := by
    have hp := isStarProjection_cyclicProjection N η
    conv_lhs => rw [← hp.isIdempotentElem.eq]
    rw [star_mul, star_star, hp.isSelfAdjoint.star_eq]
    simp only [mul_assoc]
  rw [h1, spatialForm_self, h2]
  exact vectorWeight_star_mul_self ζ _

end FurtherNotions.kosakiIndex

end
