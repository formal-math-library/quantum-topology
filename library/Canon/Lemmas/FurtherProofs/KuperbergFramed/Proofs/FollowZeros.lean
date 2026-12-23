import Canon.Lemmas.HandleCalculus.Gamma4.SignFlow
import Canon.Lemmas.FurtherProofs.SmallFacts.Proofs.FieldFlow

/-!
# Following the regular zeros of a family of functions

A family of functions on a Euclidean space, which moves only on a compact set of times and points
and has regular zeros at all times, has its zeros and its two sides carried along by an isotopy.

## Main results

* `FurtherProofs.KuperbergFramed.exists_isotopy_following_zeros`: the isotopy.
-/

open Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Isotopies follow the regular zeros of a family of functions.** -/
theorem exists_isotopy_following_zeros {F : ℝ × E → ℝ} (hF : ContDiff ℝ ∞ F)
    (hc : HasCompactSupport fun q => fderiv ℝ F q (1, 0))
    (hreg : ∀ q, F q = 0 → ∃ v, fderiv ℝ F q (0, v) ≠ 0) :
    ∃ ψ : ℝ → E ≃ₘ[ℝ] E, ContDiff ℝ ∞ (fun q : ℝ × E => ψ q.1 q.2) ∧ (∀ p, ψ 0 p = p) ∧
      (∀ p, (∀ t, fderiv ℝ F (t, p) (1, 0) = 0) → ∀ t, ψ t p = p) ∧
      ∀ t p, SignType.sign (F (t, ψ t p)) = SignType.sign (F (0, p)) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  let d : ℝ × E → ℝ := fun q => fderiv ℝ F q (1, 0)
  have hd : ContDiff ℝ ∞ d := hD.clm_apply contDiff_const
  let N : ℝ × E → E := fun q =>
    (InnerProductSpace.toDual ℝ E).symm ((fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ ℝ E))
  have hN : ContDiff ℝ ∞ N :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hD.clm_comp contDiff_const)
  have hNv (q : ℝ × E) (v : E) : inner ℝ (N q) v = fderiv ℝ F q (0, v) := by
    simp [N, InnerProductSpace.toDual_symm_apply]
  let e : ℝ × E → ℝ := fun q => ‖N q‖ ^ 2 + F q ^ 2
  have he : ContDiff ℝ ∞ e := (hN.norm_sq ℝ).add (hF.pow 2)
  have hpos (q : ℝ × E) : e q ≠ 0 := fun h => by
    obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg ‖N q‖) (sq_nonneg (F q))).1 h
    obtain ⟨v, hv⟩ := hreg q ((pow_eq_zero_iff two_ne_zero).1 h₂)
    exact hv ((hNv q v).symm.trans
      (by rw [norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h₁), inner_zero_left]))
  -- along this field the growth of `F` is proportional to `F`
  let w : ℝ × E → E := fun q => (-d q / e q) • N q
  have hw : ContDiff ℝ ∞ w := (hd.neg.div he hpos).smul hN
  obtain ⟨θ, θi, hθ, hθi, hl, hr, h0, hv, -, hfix, -⟩ :=
    HandleCalculus.Gamma4.exists_isotopy_keeping_sign hw
      (hc.mono fun q hq h => hq (by simp [w, d, show fderiv ℝ F q (1, 0) = 0 from h]))
  refine ⟨fun t => ⟨⟨θ t, θi t, hl t, hr t⟩,
    (hθ.comp (contDiff_const.prodMk contDiff_id)).contMDiff,
    (hθi.comp (contDiff_const.prodMk contDiff_id)).contMDiff⟩, hθ, h0,
    fun p hp => hfix p fun t => by simp [w, d, hp t], fun t p => ?_⟩
  have hcurve (u : ℝ) : HasDerivAt (fun u => (u, θ u p)) (1, w (u, θ u p)) u :=
    (hasDerivAt_id u).prodMk (hv u p)
  have hcont : Continuous fun u => (u, θ u p) :=
    continuous_iff_continuousAt.2 fun u => (hcurve u).continuousAt
  obtain ⟨h₁, h₂⟩ := SmallFacts.sign_eq_of_hasDerivAt_mul (u := fun u => F (u, θ u p))
    (a := fun u => d (u, θ u p) * F (u, θ u p) / e (u, θ u p))
    (((hd.continuous.mul hF.continuous).div he.continuous hpos).comp hcont) (fun u => by
      refine ((hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u
        (hcurve u)).congr_deriv ?_
      have hs (q : ℝ × E) : ((1 : ℝ), w q) = (1, 0) + (-d q / e q) • ((0 : ℝ), N q) := by simp [w]
      have hq := hpos (u, θ u p)
      rw [hs, map_add, map_smul, ← hNv, real_inner_self_eq_norm_sq, smul_eq_mul]
      change d _ + _ = _
      field_simp
      simp only [e]
      ring) t
  simp only [h0] at h₁ h₂
  change SignType.sign (F (t, θ t p)) = _
  rcases lt_trichotomy (F (0, p)) 0 with h | h | h
  · rw [sign_neg h, sign_neg ((not_lt.1 fun h' => h.not_gt (h₁.1 h')).lt_of_ne fun h' =>
      h.ne (h₂.1 h'))]
  · rw [h, h₂.2 h]
  · rw [sign_pos h, sign_pos (h₁.2 h)]

end FurtherProofs.KuperbergFramed

end
