/-
The two circles of the glued manifold and the zeros of its combing.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.AngleCrossing
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.LevelSurface
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.ProjectiveSpace.RegluedPresented

/-!
# The circles of the glued manifold

The two meridians are smooth circles on the surface of the glued manifold. The charts at the zeros
of the combing are those of the product of the 2-sphere and the circle.

## Main results

* `IsRegluing.exists_isLowerCircle`, `IsRegluing.exists_isUpperCircle`: the rotation and the twist
  along the two circles.
* `IsRegluing.exists_isIndexTwoChart`: the other zeros of the combing.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Kuperberg Kuperberg.SphereCircle
open FurtherProofs.KuperbergHennings

noncomputable section

namespace FurtherProofs.KuperbergFramed.ProjectiveSpace

variable {G f : ℝ → ℝ} {N : BordismB.ClosedOrientedManifold 3}
  {j₁ j₂ : Space → N.carrier} {k : N.carrier → ℝ}
  {F : (q : N.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) q}

namespace IsRegluing

/-- The differential of the function at the points of the surface, in the frame. -/
theorem frameGradient_fst (H : IsRegluing G f N j₁ j₂ k F) {p : Space} (hp : height p = 0)
    (i : Fin 3) : frameGradient F k (j₁ p) i = turnMatrix (radial p) 2 i :=
  (frameGradient_comp (isOpen_lt contMDiff_height.continuous continuous_const)
    H.isLocalDiffeomorphAt_fst H.frame_fst H.contMDiff H.apply_fst
    (show height p < 1 / 6 by rw [hp]; norm_num) i).trans (frameGradient_of_eq hp rfl i)

/-- The points of the surface. -/
theorem exists_eq_fst (H : IsRegluing G f N j₁ j₂ k F) {q : N.carrier} (hq : k q = 0) :
    ∃ p, height p = 0 ∧ j₁ p = q := by
  obtain ⟨p, hp, rfl⟩ := H.exists_fst q (by rw [hq]; norm_num)
  exact ⟨p, (H.apply_fst p hp).symm.trans hq, rfl⟩

/-- The surface is regular. -/
theorem exists_frameGradient_ne_zero (H : IsRegluing G f N j₁ j₂ k F) {q : N.carrier}
    (hq : k q = 0) : ∃ i, frameGradient F k q i ≠ 0 := by
  obtain ⟨p, hp, rfl⟩ := H.exists_eq_fst hq
  by_contra! hc
  simp only [H.frameGradient_fst hp] at hc
  have h1 := turnMatrixOf_row (sum_sq_of_norm (norm_radial p)) (radial_one_lt p)
  rw [show turnMatrixOf (radial p 0) (radial p 1) (radial p 2) = turnMatrix (radial p) from rfl, hc,
    hc, hc] at h1
  norm_num at h1

end IsRegluing

/-- The charts at the base points are away from the fibre over `(0, -1, 0)`. -/
theorem baseChart_mem {R ρ : ℝ} (h : (R = 7 ∧ ρ = 1) ∨ (R = 8 ∧ ρ = -1))
    (v : EuclideanSpace ℝ (Fin 3)) : baseChart R ρ v ∈ farPart := by
  have hbox := isBox_base h
  have hne := hbox.ne_zero v
  obtain ⟨hr, -, -⟩ := hbox.2.2.2.2 _ (norm_squash_sq_le v)
  have h1 : |squash v 1| ≤ ‖squash v‖ := PiLp.norm_apply_le (squash v) 1
  have h2 : ‖squash v‖ ≤ 2 := by nlinarith [norm_squash_sq_le v, norm_nonneg (squash v)]
  have h3 : (!₂[R * ρ, 0, 0] + ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))
      (squash v) : EuclideanSpace ℝ (Fin 3)) 1 = squash v 1 / 2 := by
    simp
    ring
  have h4 : ((baseChart R ρ v).1 : EuclideanSpace ℝ (Fin 3)) = _ := coe_direction hne
  show -(19 / 20) < ((baseChart R ρ v).1 : EuclideanSpace ℝ (Fin 3)) 1
  rw [h4, PiLp.smul_apply, smul_eq_mul, ← div_eq_inv_mul, lt_div_iff₀ (norm_pos_iff.2 hne), h3]
  linarith [(abs_le.1 h1).1]

/-- The charts at the centres of the fans are away from the fibre over `(0, -1, 0)`. -/
theorem centreChart_mem {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (v : EuclideanSpace ℝ (Fin 3)) :
    centreChart σ v ∈ farPart := by
  have hne := (isBox_centre hσ).ne_zero v
  have h1 : |squash v 0| ≤ ‖squash v‖ := PiLp.norm_apply_le (squash v) 0
  have h2 : ‖squash v‖ ≤ 2 := by nlinarith [norm_squash_sq_le v, norm_nonneg (squash v)]
  have h3 : 0 < (centre σ + ((1 / 4 : ℝ) • indexLin) (squash v) : EuclideanSpace ℝ (Fin 3)) 1 := by
    simp [indexLin_apply, centre]
    norm_num [fanH, fanQ]
    linarith [(abs_le.1 h1).1]
  have h4 : ((centreChart σ v).1 : EuclideanSpace ℝ (Fin 3)) = _ := coe_direction hne
  show -(19 / 20) < ((centreChart σ v).1 : EuclideanSpace ℝ (Fin 3)) 1
  rw [h4]
  exact lt_trans (by norm_num) (mul_pos (inv_pos.2 (norm_pos_iff.2 hne)) h3)

/-- The centres of the two fans. -/
theorem proj_centre_mem {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    proj (centre σ) ∈ indexChart '' unitDisc := by
  have h1 : ‖pairPoint σ‖ ≤ 1 := by
    rw [norm_pairPoint hσ]
    norm_num
  exact ⟨pairPoint σ, ⟨rfl, h1⟩, by rw [indexChart, boxChart_eq h1, indexLin_pairPoint]⟩

/-- The centres of the two fans are the zeros in the disc of the chart. -/
theorem image_indexChart_inter : indexChart '' unitDisc ∩ {p | IsCombingZero frame height p} =
    {centreChart 1 0, centreChart (-1) 0} := by
  obtain ⟨χu, χl, -, -, hu, hl, h⟩ := isOppositePair_indexChart
  obtain ⟨z1, g1⟩ := frameGradient_centre (σ := 1) (.inl rfl)
  obtain ⟨z2, g2⟩ := frameGradient_centre (σ := -1) (.inr rfl)
  have h1 : proj (centre 1) ∈ ({χu 0, χl 0} : Set Space) := h ▸ ⟨proj_centre_mem (.inl rfl), z1⟩
  have h2 : proj (centre (-1)) ∈ ({χu 0, χl 0} : Set Space) :=
    h ▸ ⟨proj_centre_mem (.inr rfl), z2⟩
  rw [h, (isZeroChart_centre (.inl rfl)).2, (isZeroChart_centre (.inr rfl)).2]
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · rw [← h2, g2] at hu
      norm_num at hu
    · rw [h1, h2]
  · rw [← show proj (centre 1) = χl 0 from h1, g1] at hl
    norm_num at hl

namespace IsRegluing

/-- The rotation and the twist along the lower circle. -/
theorem exists_isLowerCircle (H : IsRegluing G f N j₁ j₂ k F) (h : IsTwist G)
    (hf : Continuous f) : ∃ ϑ ψ : ℝ → ℝ,
    (∀ i, IsLowerCircle N.orientation F k (j₁ ∘ lowerCircle i) (-(1 / 2)) ϑ ψ (3 / 4)) ∧
      ∀ τ ∈ Ioo 0 (2 * π), Real.sin τ ≤ -(97 / 100) → ϑ τ ∈ Ioo (-1 : ℝ) (-(1 / 2)) ∧
        IsAngle ((f (Real.cos τ) + deriv G (Real.cos τ)) * Real.sin τ) 1 (ϑ τ) ∧ ψ τ = 5 / 4 := by
  obtain ⟨J, hJ, hinj, ho, hF, hk, hJ₁, -⟩ := H.exists_inclusion h
  obtain ⟨ϑ, ψ, hc, hτ⟩ := exists_isCircleRotation_lower (f := fun t => f t + deriv G t)
    (hf.add (h.contDiff.continuous_deriv (by simp)))
  obtain ⟨b1, b2⟩ := isBaseChart_base (R := 7) (ρ := 1) (.inl ⟨rfl, rfl⟩)
  refine ⟨ϑ, ψ, fun i => ⟨isCircleRotation_comp (U := {p | height p < 1 / 6})
    (isOpen_lt contMDiff_height.continuous continuous_const) H.isLocalDiffeomorphAt_fst H.frame_fst
    H.contMDiff H.apply_fst (fun z => ?_) hc, ⟨-1, by norm_num⟩, fun v => J (baseChart 7 1 v),
    isZeroChart_comp isOpen_farPart hJ hinj ho hF H.contMDiff hk (baseChart_mem (.inl ⟨rfl, rfl⟩))
      b1, ?_⟩, hτ⟩
  · show height (lowerCircle i z) < 1 / 6
    rw [height_lowerCircle]
    norm_num
  · show J (baseChart 7 1 0) = j₁ (lowerCircle i 1)
    rw [b2]
    exact hJ₁ _ (circleAt_one_mem (by norm_num) (by norm_num)) (height_lowerCircle i 1).le

/-- The rotation and the twist along the upper circle. -/
theorem exists_isUpperCircle (H : IsRegluing G f N j₁ j₂ k F) (h : IsTwist G)
    (hf : Continuous f) : ∃ ϑ ψ : ℝ → ℝ,
    (∀ i, IsUpperCircle N.orientation F k (j₂ ∘ upperCircle i) (1 / 2) ϑ ψ (1 / 4)) ∧
      ∀ τ ∈ Ioo 0 (2 * π), 97 / 100 ≤ Real.sin τ → ϑ τ ∈ Ioo (0 : ℝ) (1 / 2) ∧
        IsAngle (f (-Real.cos τ) * -Real.sin τ) 1 (ϑ τ) ∧ ψ τ = 1 / 4 := by
  obtain ⟨J, hJ, hinj, ho, hF, hk, -, hJ₂⟩ := H.exists_inclusion h
  obtain ⟨ϑ, ψ, hc, hτ⟩ := exists_isCircleRotation_upper hf
  obtain ⟨b1, b2⟩ := isBaseChart_base (R := 8) (ρ := -1) (.inr ⟨rfl, rfl⟩)
  refine ⟨ϑ, ψ, fun i => ⟨isCircleRotation_comp (U := {p | -(1 / 6) < height p})
    (isOpen_lt continuous_const contMDiff_height.continuous) H.isLocalDiffeomorphAt_snd H.frame_snd
    H.contMDiff H.apply_snd (fun z => ?_) hc, ⟨0, by norm_num⟩, fun v => J (baseChart 8 (-1) v),
    isZeroChart_comp isOpen_farPart hJ hinj ho hF H.contMDiff hk (baseChart_mem (.inr ⟨rfl, rfl⟩))
      b1, ?_⟩, hτ⟩
  · show -(1 / 6) < height (upperCircle i z)
    rw [height_upperCircle]
    norm_num
  · show J (baseChart 8 (-1) 0) = j₂ (upperCircle i 1)
    rw [b2]
    exact hJ₂ _ (circleAt_one_mem (by norm_num) (by norm_num)) (height_upperCircle i 1).ge

/-- The zeros of the combing off the base points. -/
theorem exists_isIndexTwoChart (H : IsRegluing G f N j₁ j₂ k F) (h : IsTwist G) :
    ∃ χ : EuclideanSpace ℝ (Fin 3) → N.carrier, IsIndexTwoChart N.orientation F k χ ∧
      (∀ v ∈ unitDisc, ∀ (i : Fin 1) (z : Circle),
        χ v ≠ (j₁ ∘ lowerCircle i) z ∧ χ v ≠ (j₂ ∘ upperCircle i) z) ∧
      ∀ q, k q = 0 → IsCombingZero F k q → (∃ i, q = (j₁ ∘ lowerCircle i) 1) ∨
        (∃ j, q = (j₂ ∘ upperCircle j) 1) ∨ q ∈ χ '' unitDisc := by
  obtain ⟨J, hJ, hinj, ho, hF, hk, hJ₁, hJ₂⟩ := H.exists_inclusion h
  obtain ⟨h1, h1'⟩ := isZeroChart_centre (σ := 1) (.inl rfl)
  obtain ⟨h2, h2'⟩ := isZeroChart_centre (σ := -1) (.inr rfl)
  have hlev : ∀ v ∈ unitDisc, height (indexChart v) = 0 := fun v hv => by
    have h := (isSurfaceChart_boxChart isBox_indexLin).2.2.2 v
    rwa [hv.1, sign_zero, sign_eq_zero_iff] at h
  refine ⟨fun v => J (indexChart v), isIndexTwoChart_comp isOpen_farPart hJ hinj ho hF H.contMDiff
    hk indexChart_mem isIndexTwoChart_indexChart ⟨centreChart 1, centreChart (-1), h1, h2, ?_, ?_,
      image_indexChart_inter,
      fun v => ⟨centreChart_mem (.inl rfl) v, centreChart_mem (.inr rfl) v⟩⟩,
    fun v hv i z => ⟨fun e => ?_, fun e => ?_⟩, fun q hq hz => ?_⟩
  · rw [h1', (frameGradient_centre (.inl rfl)).2]
    exact one_pos
  · rw [h2', (frameGradient_centre (.inr rfl)).2]
    norm_num
  · exact (indexChart_ne_circle hv.2 i z).1 (H.injOn_fst (by simp [hlev v hv])
      (by simp [height_lowerCircle]) ((hJ₁ _ (indexChart_mem v) (hlev v hv).le).symm.trans e))
  · exact (indexChart_ne_circle hv.2 i z).2 (H.injOn_snd (by simp [hlev v hv])
      (by simp [height_upperCircle]) ((hJ₂ _ (indexChart_mem v) (hlev v hv).ge).symm.trans e))
  · obtain ⟨p, hp, rfl⟩ := H.exists_eq_fst hq
    by_cases hpf : p ∈ farPart
    · rw [← hJ₁ p hpf hp.le] at hz ⊢
      rcases eq_of_isCombingZero hp
        ((isCombingZero_comp_iff isOpen_farPart hJ hF H.contMDiff hk hpf).1 hz) with
        rfl | rfl | ⟨σ, hσ, rfl⟩
      · exact .inl ⟨0, hJ₁ _ hpf hp.le⟩
      · exact .inr (.inl ⟨0, hJ₂ _ hpf hp.ge⟩)
      · obtain ⟨v, hv, e⟩ := proj_centre_mem hσ
        exact .inr (.inr ⟨v, hv, congrArg J e⟩)
    · have h3 := turnMatrix_two_two_pos (norm_radial p) (radial_one_neg (not_lt.1 hpf))
      rw [← H.frameGradient_fst hp, hz.2] at h3
      exact absurd h3 (lt_irrefl 0)

end IsRegluing

end FurtherProofs.KuperbergFramed.ProjectiveSpace

end
