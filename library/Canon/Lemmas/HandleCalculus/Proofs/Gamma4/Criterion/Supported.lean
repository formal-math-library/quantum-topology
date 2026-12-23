import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Criterion.CompactIsotopy
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Criterion.Coordinates
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeotopy

/-!
# The criterion in space

If every orientation-preserving diffeomorphism of space which keeps the unit ball is equivalent to
the identity as a marking, then every diffeomorphism of space with compact support is the end of a
diffeotopy with compact support.

## Main results

* `HandleCalculus.Gamma4.isSupportedDiffeotopic_of_markingEquiv_refl`.
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace HandleCalculus.Gamma4

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The homothety of space with the given nonzero factor. -/
private def scale {R : ℝ} (hR : R ≠ 0) : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3 :=
  (ContinuousLinearEquiv.smulLeft (Units.mk0 R hR) : E3 ≃L[ℝ] E3).toDiffeomorph

private theorem scale_symm_apply {R : ℝ} (hR : R ≠ 0) (x : E3) :
    (scale hR).symm x = R⁻¹ • x := by
  refine ((scale hR).symm_apply_eq).2 ?_
  exact (smul_inv_smul₀ hR x).symm

/-- **The criterion in space.** -/
theorem isSupportedDiffeotopic_of_markingEquiv_refl
    (H : ∀ k : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsPositive k → k '' unitBall = unitBall →
      MarkingEquiv k (Diffeomorph.refl 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ∞))
    (g : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3) {K : Set E3} (hK : IsCompact K) (hgK : ∀ x ∉ K, g x = x) :
    Canon.IsSupportedDiffeotopic g := by
  obtain ⟨R, hR0, hR⟩ := hK.isBounded.subset_ball_lt 0 0
  set s := scale hR0.ne'
  let g₁ : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3 := s.trans (g.trans s.symm)
  have hK₁ : IsCompact (s.symm '' K) := hK.image s.symm.continuous
  have hK₁b : s.symm '' K ⊆ ball (0 : E3) 1 := image_subset_iff.2 fun x hx => by
    rw [mem_preimage, mem_ball_zero_iff, scale_symm_apply, norm_smul, norm_inv,
      Real.norm_of_nonneg hR0.le, inv_mul_lt_one₀ hR0]
    exact mem_ball_zero_iff.1 (hR hx)
  have hg₁ : ∀ x ∉ s.symm '' K, g₁ x = x := fun x hx => by
    show s.symm (g (s x)) = x
    rw [hgK _ fun h => hx ⟨_, h, s.symm_apply_apply x⟩, s.symm_apply_apply]
  have hkD : pushCoord g₁ '' unitBall = unitBall :=
    image_pushCoord (image_closedBall_of_eq_off g₁ (hK₁b.trans ball_subset_closedBall) hg₁)
  have hkpos : IsPositive (pushCoord g₁) := by
    obtain ⟨z, hz⟩ : ∃ z, z ∉ s.symm '' K := ⟨EuclideanSpace.single 0 1, fun h => by
      simpa using mem_ball_zero_iff.1 (hK₁b h)⟩
    refine IsPositive.of_eventuallyEq IsPositive.refl (x := spaceCoord z) ?_
    filter_upwards [(hK₁.isClosed.isOpen_compl.preimage spaceCoord.symm.continuous).mem_nhds
      (show spaceCoord.symm (spaceCoord z) ∈ (s.symm '' K)ᶜ by
        rwa [spaceCoord.symm_apply_apply])] with p hp
    rw [pushCoord_apply, hg₁ _ hp, spaceCoord.apply_symm_apply]
    rfl
  obtain ⟨Φ, hΦ, hΦD, hΦ0, hΦ1⟩ := H _ hkpos hkD
  obtain ⟨hP, hP'⟩ := hΦ.contDiff_pullCoord
  have hball : ∀ x ∈ closedBall (0 : E3) 1, spaceCoord x ∈ unitBall := fun x hx =>
    image_spaceCoord_closedBall.le (mem_image_of_mem _ hx)
  obtain ⟨J, hJ, hJ', hJ0, hJ1, C, hC, -, hJC⟩ := exists_isotopy_of_ballPath hK₁ hK₁b hg₁
    (Φ := fun t => pullCoord (Φ t)) hP hP' (fun t => image_pullCoord ((hΦD t).trans hkD))
    (fun x hx => by
      show spaceCoord.symm (Φ 0 (spaceCoord x)) = g₁ x
      rw [hΦ0 (hball x hx), pushCoord_apply, spaceCoord.symm_apply_apply,
        spaceCoord.symm_apply_apply])
    (fun x hx => by
      show spaceCoord.symm (Φ 1 (spaceCoord x)) = x
      rw [hΦ1 (hball x hx)]
      exact spaceCoord.symm_apply_apply x)
  let L : ℝ → E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3 := fun t => s.symm.trans ((J (1 - t)).trans s)
  have hL : ContDiff ℝ ∞ fun q : ℝ × E3 => L q.1 q.2 := by
    have h := s.contMDiff.contDiff.comp (hJ.comp ((contDiff_const.sub contDiff_fst).prodMk
      (s.symm.contMDiff.contDiff.comp contDiff_snd)) : ContDiff ℝ ∞
        fun q : ℝ × E3 => J (1 - q.1) (s.symm q.2))
    exact h
  refine ⟨fun t => L t, s '' C, hC.image s.continuous, hL, fun t x hx => ?_, fun x => ?_,
    funext fun x => ?_, fun t => (L t).injective, fun t x => ?_⟩
  · show s (J (1 - t) (s.symm x)) = x
    rw [hJC _ _ fun h => hx ⟨_, h, s.apply_symm_apply x⟩, s.apply_symm_apply]
  · show s (J (1 - 0) (s.symm x)) = x
    rw [sub_zero, hJ1, s.apply_symm_apply]
  · show s (J (1 - 1) (s.symm x)) = g x
    rw [sub_self, hJ0]
    show s (s.symm (g (s (s.symm x)))) = g x
    rw [s.apply_symm_apply, s.apply_symm_apply]
  · rw [← mfderiv_eq_fderiv]
    exact ((L t).mfderivToContinuousLinearEquiv (by simp) x).injective

end HandleCalculus.Gamma4

end
