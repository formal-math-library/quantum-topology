/-
Any product coordinates of the region between nested balls, read in four-space.
-/
import Canon.FoamCategories.Ball.Coordinates
import Canon.Lemmas.FloerLinks.BallCoordinates.NestedBalls
import Canon.Lemmas.FloerLinks.BallCoordinates.ShellExtension

/-!
# Product coordinates in the space

Read in nested round balls, product coordinates of a morphism of linked balls are a diffeomorphism
of open sets of `ℝ⁴` that carries the round shell to itself.

## Main results

* `FloerLinks.Ball.exists_shellCoordinates`: that diffeomorphism.
* `FloerLinks.Ball.exists_shellCoordinates_of`: that diffeomorphism for given nested balls.
-/

open Set Function Metric Module Manifold FoamCat
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.Ball

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- Product coordinates of a morphism, read in given nested round balls. -/
theorem exists_shellCoordinates_of {X Y : BallLink} {f : BallCobordism X Y}
    {Θ : sphere (0 : E₄) 1 × ℝ → Y.space} (hΘ : f.IsAnnulusChart Θ)
    {P : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space} {Q : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X.space}
    (hPQ : ∀ q, P (UnitBall.half q) = f.embedding (Q q)) :
    ∃ K : OpenPartialHomeomorph E₄ E₄,
      roundShell ⊆ K.source ∧ (0 : E₄) ∉ K.source ∧ ContDiffOn ℝ ∞ K K.source ∧
        ContDiffOn ℝ ∞ K.symm K.target ∧ (∀ x ∈ K.source, Bijective (fderiv ℝ K x)) ∧
        K '' roundShell = roundShell ∧
        ∀ p : sphere (0 : E₄) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          K ((1 / 2 + 1 / 2 * t) • (p : E₄)) = UnitBall.val (P.symm (Θ (p, t))) := by
  obtain ⟨hs, hinj, hd, himg, -, -, -⟩ := hΘ
  have hR : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ (UnitBall.val ∘ P.symm) :=
    UnitBall.contMDiff_val.comp P.symm.contMDiff
  have hRd : ∀ y, Bijective (mfderiv (𝓡∂ 4) (𝓡 4) (UnitBall.val ∘ P.symm) y) := fun y => by
    rw [mfderiv_comp y ((UnitBall.contMDiff_val _).mdifferentiableAt (by simp))
      ((P.symm.contMDiff y).mdifferentiableAt (by simp))]
    exact (UnitBall.bijective_mfderiv_val _).comp
      (P.symm.mfderivToContinuousLinearEquiv (by simp) y).bijective
  obtain ⟨K, hK, hK0, hKs, hKs', hKd, hKE⟩ := exists_shell_partialHomeomorph
    (E := (UnitBall.val ∘ P.symm) ∘ Θ) (hR.comp_contMDiffOn hs)
    ((UnitBall.val_injective.comp P.symm.injective).comp_injOn hinj) fun q hq => by
      rw [mfderiv_comp_mfderivWithin q ((hR _).mdifferentiableAt (by simp))
        ((hs q hq).mdifferentiableWithinAt (by simp))
        ((uniqueMDiffOn_univ.prod (uniqueDiffOn_Icc (zero_lt_one' ℝ)).uniqueMDiffOn) q hq)]
      exact (hRd _).2.comp (hd q hq).2
  refine ⟨K, hK, hK0, hKs, hKs', hKd, ?_, fun p t ht => hKE (p, t) ⟨mem_univ _, ht⟩⟩
  have hregion : ∀ y, y ∈ Θ '' (univ ×ˢ Icc 0 1) ↔ 1 / 2 ≤ ‖UnitBall.val (P.symm y)‖ := fun y => by
    rw [himg]
    exact (nested_norms hPQ y).1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hn : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hx.1
    have ht : 2 * ‖x‖ - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h := hKE (⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (norm_pos_iff.1 hn))⟩,
      2 * ‖x‖ - 1) ⟨mem_univ _, ht⟩
    dsimp only [comp_apply] at h
    rw [show (1 / 2 + 1 / 2 * (2 * ‖x‖ - 1)) • ‖x‖⁻¹ • x = x by
      rw [smul_smul]
      convert one_smul ℝ x using 2
      field_simp
      ring] at h
    rw [h]
    exact ⟨(hregion _).1 (mem_image_of_mem Θ ⟨mem_univ _, ht⟩), UnitBall.norm_val_le _⟩
  · intro hz
    obtain ⟨⟨p, t⟩, ⟨-, ht⟩, hpt⟩ := (hregion (P (UnitBall.retract z))).2 (by
      rw [P.symm_apply_apply, UnitBall.coe_retract hz.2]
      exact hz.1)
    refine ⟨(1 / 2 + 1 / 2 * t) • (p : E₄), ?_, ?_⟩
    · have hn : ‖(1 / 2 + 1 / 2 * t) • (p : E₄)‖ = 1 / 2 + 1 / 2 * t :=
        UnitBall.norm_radial p (by linarith [ht.1])
      exact ⟨by rw [hn]; linarith [ht.1], by rw [hn]; linarith [ht.2]⟩
    · rw [hKE (p, t) ⟨mem_univ _, ht⟩]
      show UnitBall.val (P.symm (Θ (p, t))) = z
      rw [hpt, P.symm_apply_apply, UnitBall.coe_retract hz.2]

/-- **Product coordinates in the space.** -/
theorem exists_shellCoordinates {X Y : BallLink} {f : BallCobordism X Y}
    {Θ : sphere (0 : E₄) 1 × ℝ → Y.space} (hΘ : f.IsAnnulusChart Θ) :
    ∃ (P : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space) (Q : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X.space)
      (K : OpenPartialHomeomorph E₄ E₄),
      UnitBall.orientation.Preserves Y.orientation P ∧
        UnitBall.orientation.Preserves X.orientation Q ∧
        (∀ q, P (UnitBall.half q) = f.embedding (Q q)) ∧
        roundShell ⊆ K.source ∧ (0 : E₄) ∉ K.source ∧ ContDiffOn ℝ ∞ K K.source ∧
        ContDiffOn ℝ ∞ K.symm K.target ∧ (∀ x ∈ K.source, Bijective (fderiv ℝ K x)) ∧
        K '' roundShell = roundShell ∧
        ∀ p : sphere (0 : E₄) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          K ((1 / 2 + 1 / 2 * t) • (p : E₄)) = UnitBall.val (P.symm (Θ (p, t))) := by
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := exists_nested_diffeomorph f
  obtain ⟨K, hK⟩ := exists_shellCoordinates_of hΘ hPQ
  exact ⟨P, Q, K, hP, hQ, hPQ, hK⟩

end FloerLinks.Ball

end
