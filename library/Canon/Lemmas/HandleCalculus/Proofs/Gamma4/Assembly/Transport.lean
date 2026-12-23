import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Levels.Open
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Basic

/-!
# Values along paths with the same valid levels

A value at levels which stay valid along a path of balls is carried along it; near a time with
valid levels all values correspond, once values exist and do not depend on the valid levels.

## Main results

* `HandleCalculus.Gamma4.IsValueOn.transport`;
* `HandleCalculus.Gamma4.eventually_markingEquiv_of_isValid`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

variable {A : Finset ℝ} {φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}

/-- **Values are carried** along paths through balls with the same valid levels. -/
theorem IsValueOn.transport (hΦ : IsDiffeoPath Φ)
    (hv : ∀ u ∈ Icc (0 : ℝ) 1, IsValid A (Φ u '' unitBall))
    (h : IsValueOn A (Φ 1 '' unitBall) φ) :
    IsValueOn A (Φ 0 '' unitBall) (φ.trans ((Φ 1).symm.trans (Φ 0))) := by
  obtain ⟨Ψ, hΨ, hΨv, hst, hval, himg, h0⟩ := h
  set s₁ : ℝ → ℝ := fun t => Real.smoothTransition (2 * t)
  set s₂ : ℝ → ℝ := fun t => Real.smoothTransition (2 * t - 1)
  have hs₁ : ContDiff ℝ ∞ s₁ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hs₂ : ContDiff ℝ ∞ s₂ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  set Γ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun t => ((Ψ (s₂ t)).trans (Φ 1).symm).trans (Φ (s₁ t))
  have h1 : EqOn (Ψ 1) (Γ 1) unitBall := fun p _ => by
    have e₁ : s₁ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have e₂ : s₂ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    show Ψ 1 p = Φ (s₁ 1) ((Φ 1).symm (Ψ (s₂ 1) p))
    rw [e₁, e₂, Diffeomorph.apply_symm_apply]
  have himg' : (φ.trans ((Φ 1).symm.trans (Φ 0))) '' unitBall = Φ 0 '' unitBall := by
    rw [image_trans, image_trans, himg, symm_image_image]
  refine ⟨Γ, ((hΨ.reparam hs₂).trans_const _).trans (hΦ.reparam hs₁), fun t _ => ?_, ?_, ?_,
    himg', ?_⟩
  · rcases le_total t (1 / 2) with h2 | h2
    · have e : s₂ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [image_trans, image_trans, e, h0.image_eq, himg, symm_image_image]
      exact hv _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · have e : s₁ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      rw [image_trans, image_trans, e, ← image_trans (Φ 1).symm (Φ 1), Diffeomorph.symm_trans_self,
        Diffeomorph.coe_refl, image_id]
      exact hΨv _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · rw [← h1.image_eq]
    exact hst
  · rw [← h1.image_eq]
    exact hval.congr (.of_eqOn h1)
  · have e₁ : s₁ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have e₂ : s₂ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    show MarkingEquiv (((Ψ (s₂ 0)).trans (Φ 1).symm).trans (Φ (s₁ 0))) _
    rw [e₁, e₂]
    exact ((h0.comp_left (Φ 1).symm).comp_left (Φ 0)).trans (.of_eqOn fun _ _ => rfl)

/-- **Near a time with valid levels all values correspond**, if values exist and do not depend on
the valid levels. -/
theorem eventually_markingEquiv_of_isValid (hΦ : IsDiffeoPath Φ) (hpos : ∀ t, IsPositive (Φ t))
    (hex : ∀ A B, IsBall B → IsValid A B → ∃ φ, IsValueOn A B φ)
    (huniq : ∀ A A' B φ φ', IsBall B → IsValid A B → IsValid A' B → IsValueOn A B φ →
      IsValueOn A' B φ' → MarkingEquiv φ φ')
    {t₀ : ℝ} (h : IsValid A (Φ t₀ '' unitBall)) :
    ∃ ε > 0, ∀ t t' : ℝ, |t - t₀| < ε → |t' - t₀| < ε → ∀ (B B' : Finset ℝ)
      (φ φ' : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)), IsValid B (Φ t '' unitBall) →
      IsValid B' (Φ t' '' unitBall) → IsValueOn B (Φ t '' unitBall) φ →
      IsValueOn B' (Φ t' '' unitBall) φ' →
      MarkingEquiv (φ.trans ((Φ t).symm.trans (Φ t'))) φ' := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_isValid hΦ h)
  refine ⟨ε, hε, fun t t' ht ht' B B' φ φ' hB hB' hφ hφ' => ?_⟩
  obtain ⟨ψ, hψ⟩ := hex A _ ⟨Φ t, hpos t, rfl⟩ (hball ht)
  let P : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun u => Φ (t' + u * (t - t'))
  have hP : IsDiffeoPath P :=
    hΦ.reparam (contDiff_const.add (contDiff_id.mul contDiff_const))
  have hPv : ∀ u ∈ Icc (0 : ℝ) 1, IsValid A (P u '' unitBall) := fun u hu => hball <| by
    have h := (convex_ball t₀ ε).add_smul_sub_mem (show t' ∈ Metric.ball t₀ ε from ht')
      (show t ∈ Metric.ball t₀ ε from ht) hu
    rwa [smul_eq_mul, Metric.mem_ball] at h
  have hP1 : P 1 = Φ t := by simp [P]
  have hP0 : P 0 = Φ t' := by simp [P]
  have hψ' := IsValueOn.transport hP hPv (hP1.symm ▸ hψ)
  rw [hP1, hP0] at hψ'
  exact ((huniq _ _ _ _ _ ⟨Φ t, hpos t, rfl⟩ hB (hball ht) hφ hψ).comp_left _).trans
    (huniq _ _ _ _ _ ⟨Φ t', hpos t', rfl⟩ (hball ht') hB' hψ' hφ')

end HandleCalculus.Gamma4

end
