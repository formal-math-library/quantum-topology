/-
Small translations with compact support.
-/
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-!
# Small translations with compact support

## Main results

* `FurtherProofs.OoguriVafa.exists_shift`: the map `q ↦ q + χ q • τ` is a diffeomorphism for small
  `τ`, when `χ` is smooth with compact support.
-/

open Function Set Topology
open scoped ContDiff Manifold NNReal

namespace FurtherProofs.OoguriVafa

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A translation with compact support is a diffeomorphism when it is short. -/
theorem exists_shift {χ : V → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ δ > 0, ∀ τ : V, ‖τ‖ < δ → ∃ g : V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V, ∀ q, g q = q + χ q • τ := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨C, hC⟩ := hχ.lipschitzWith_of_hasCompactSupport hc (by simp)
  refine ⟨(C + 1 : ℝ)⁻¹, by positivity, fun τ hτ => ?_⟩
  have h1 : (C : ℝ) * ‖τ‖ < 1 := by
    have h := (mul_lt_mul_iff_right₀ (show (0 : ℝ) < C + 1 by positivity)).2 hτ
    rw [mul_inv_cancel₀ (by positivity)] at h
    nlinarith [norm_nonneg τ]
  let f : V → V := fun q => q + χ q • τ
  have happ : ApproximatesLinearOn f ((ContinuousLinearEquiv.refl ℝ V : V ≃L[ℝ] V) : V →L[ℝ] V)
      univ (C * ‖τ‖₊) := fun u _ v _ => by
    have h := hC.dist_le_mul u v
    rw [Real.dist_eq, dist_eq_norm] at h
    rw [show f u - f v - (ContinuousLinearEquiv.refl ℝ V : V →L[ℝ] V) (u - v) =
      (χ u - χ v) • τ by simp only [f, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.refl_apply, sub_smul]; abel, norm_smul, Real.norm_eq_abs,
      NNReal.coe_mul, coe_nnnorm, mul_right_comm]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg τ)
  have hn : Subsingleton V ∨
      C * ‖τ‖₊ < ‖((ContinuousLinearEquiv.refl ℝ V).symm : V →L[ℝ] V)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial V with h | h
    · exact .inl h
    refine .inr ?_
    rw [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl,
      show ‖ContinuousLinearMap.id ℝ V‖₊ = 1 from NNReal.eq ContinuousLinearMap.norm_id, inv_one,
      ← NNReal.coe_lt_coe]
    exact h1
  have hf : ContDiff ℝ ∞ f := contDiff_id.add (hχ.smul contDiff_const)
  obtain ⟨g, hg⟩ := Manifold.exists_diffeomorph_of_bijective_mfderiv (n := ∞) (by simp) hf.contMDiff
    (happ.toHomeomorph f hn).bijective fun q => by
      have hd : HasFDerivAt f (ContinuousLinearMap.id ℝ V + (fderiv ℝ χ q).smulRight τ) q :=
        (hasFDerivAt_id q).add ((hχ.differentiable (by simp) q).hasFDerivAt.smul_const τ)
      rw [mfderiv_eq_fderiv, hd.fderiv]
      have hi : Injective (ContinuousLinearMap.id ℝ V + (fderiv ℝ χ q).smulRight τ) := by
        refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
        have h2 : v = -(fderiv ℝ χ q v • τ) := eq_neg_of_add_eq_zero_left hv
        have h3 : ‖v‖ ≤ C * ‖τ‖ * ‖v‖ := by
          conv_lhs => rw [h2]
          rw [norm_neg, norm_smul, mul_right_comm]
          exact mul_le_mul_of_nonneg_right (((fderiv ℝ χ q).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hC) (norm_nonneg v)))
            (norm_nonneg τ)
        by_contra h0
        nlinarith [norm_pos_iff.2 h0]
      exact ⟨hi, LinearMap.surjective_of_injective (f := (ContinuousLinearMap.id ℝ V +
        (fderiv ℝ χ q).smulRight τ : V →L[ℝ] V).toLinearMap) hi⟩
  exact ⟨g, fun q => congrFun hg q⟩

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
