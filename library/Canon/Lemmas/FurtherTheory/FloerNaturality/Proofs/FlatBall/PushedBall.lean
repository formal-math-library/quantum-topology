/-
The unit ball of space pushed across its boundary so that the boundary is transverse to surfaces.
-/
import Canon.Lemmas.Analysis.LipschitzPerturbation
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.FlatBall.CutDisc
import Canon.Lemmas.Manifold.GermExtension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The unit ball pushed across its boundary

Space is moved along the rays by a small multiple of a function with compact support.  With the
function which separates a disc in the unit ball from the rest of a surface, the surface then meets
the ball in the same disc, which crosses the sphere in its rim only, and transversally.

## Main results

* `FloerNaturality.FlatBall.exists_ray_displacement`;
* `FloerNaturality.FlatBall.IsCutInDisc.exists_pushed`.
-/

open scoped ContDiff Topology Manifold NNReal
open Set Metric Module Function Filter

noncomputable section

namespace FloerNaturality.FlatBall

/-- Euclidean space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- **Small displacements along the rays.** -/
theorem exists_ray_displacement {ζ : EuclideanSpace ℝ (Fin 3) → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsCompact C) (hζC : ∀ x ∉ C, ζ x = 0) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (ε : ℝ) (Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 3)), 0 < ε ∧
      (∀ y, Φ y = (1 - ε * ζ y) • y) ∧ (∀ y, |ε * ζ y| ≤ 1 / 2) ∧ (∀ y, ‖Φ y - y‖ ≤ δ) ∧
      ∀ y (t : ℝ), y ≠ 0 → 1 < t → ‖Φ y‖ < ‖Φ (t • y)‖ := by
  set W : E3 → E3 := fun y => ζ y • y with hW
  have hWs : ContDiff ℝ ∞ W := hζ.smul contDiff_id
  have hWC : HasCompactSupport W := .intro hC fun x hx => by simp [W, hζC x hx]
  obtain ⟨M₁, hM₁⟩ := hζ.continuous.bounded_above_of_compact_support (.intro hC hζC)
  obtain ⟨M₂, hM₂⟩ := hWs.continuous.bounded_above_of_compact_support hWC
  obtain ⟨M₃, hM₃⟩ := (hWs.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hWC.fderiv ℝ)
  have h1 := (norm_nonneg _).trans (hM₁ 0)
  have h2 := (norm_nonneg _).trans (hM₂ 0)
  have h3 := (norm_nonneg _).trans (hM₃ 0)
  set M := 1 + M₁ + M₂ + M₃
  have hM : 0 < M := by simp only [M]; linarith
  set ε := min δ (1 / 2) / M
  have hε : 0 < ε := by positivity
  have hεM : ∀ a, a ≤ M → ε * a ≤ min δ (1 / 2) := fun a ha => by
    refine (mul_le_mul_of_nonneg_left ha hε.le).trans_eq ?_
    exact div_mul_cancel₀ _ hM.ne'
  set X : E3 → E3 := fun y => -(ε • W y) with hX
  have hXs : ContDiff ℝ ∞ X := (hWs.const_smul ε).neg
  have hXd : ∀ y, ‖fderiv ℝ X y‖₊ ≤ 1 / 2 := fun y => by
    have hd : fderiv ℝ X y = -(ε • fderiv ℝ W y) :=
      (((hWs.differentiable (by simp) y).hasFDerivAt.const_smul ε).neg).fderiv
    rw [hd, nnnorm_neg, ← NNReal.coe_le_coe, coe_nnnorm, norm_smul, Real.norm_of_nonneg hε.le]
    refine (mul_le_mul_of_nonneg_left (hM₃ y) hε.le).trans ((hεM M₃ ?_).trans ?_)
    · simp only [M]; linarith
    · exact_mod_cast min_le_right _ _
  have hL := lipschitzWith_of_nnnorm_fderiv_le (hXs.differentiable (by simp)) hXd
  have h12 : (1 / 2 : ℝ≥0) < 1 := by norm_num
  let Φ : E3 ≃ₘ[ℝ] E3 :=
    { toEquiv := (LipschitzPerturbation.homeomorph X hL h12).toEquiv
      contMDiff_toFun := (LipschitzPerturbation.contDiff_homeomorph hL h12 hXs).contMDiff
      contMDiff_invFun :=
        (LipschitzPerturbation.contDiff_homeomorph_symm hL h12 (by simp) hXs).contMDiff }
  have hΦX : ∀ y, Φ y = y + X y := fun _ => rfl
  have hΦ : ∀ y, Φ y = (1 - ε * ζ y) • y := fun y => by
    rw [hΦX]
    simp only [X, W]
    rw [sub_smul, one_smul, mul_smul, sub_eq_add_neg]
  have hsmall : ∀ y, |ε * ζ y| ≤ 1 / 2 := fun y => by
    rw [abs_mul, abs_of_pos hε]
    refine (mul_le_mul_of_nonneg_left (hM₁ y) hε.le).trans ((hεM M₁ ?_).trans (min_le_right _ _))
    simp only [M]; linarith
  refine ⟨ε, Φ, hε, hΦ, hsmall, fun y => ?_, fun y t hy ht => ?_⟩
  · rw [hΦX, add_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hε.le]
    refine (mul_le_mul_of_nonneg_left (hM₂ y) hε.le).trans ((hεM M₂ ?_).trans (min_le_left _ _))
    simp only [M]; linarith
  · have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
    have hlip : ‖X (t • y) - X y‖ ≤ 1 / 2 * ‖t • y - y‖ := by
      have := hL.norm_sub_le (t • y) y
      simpa using this
    have e1 : X (t • y) - X y = (ε * ζ y - t * (ε * ζ (t • y))) • y := by
      simp only [X, W, sub_smul, mul_smul]
      rw [smul_comm (ζ (t • y)) t y, smul_comm ε t]
      abel
    have e2 : t • y - y = (t - 1) • y := by rw [sub_smul, one_smul]
    rw [e1, e2, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_of_nonneg (sub_nonneg.2 ht.le)] at hlip
    have h4 := (abs_le.1 (le_of_mul_le_mul_right (hlip.trans_eq (by ring)) hy' :
      |ε * ζ y - t * (ε * ζ (t • y))| ≤ 1 / 2 * (t - 1))).1
    have h5 := (abs_le.1 (hsmall y)).2
    rw [hΦ, hΦ, smul_smul, norm_smul, norm_smul]
    refine mul_lt_mul_of_pos_right ?_ hy'
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by nlinarith)]
    nlinarith

namespace IsCutInDisc

variable {T : Set (EuclideanSpace ℝ (Fin 3))} {k k' : EuclideanSpace ℝ (Fin 3) → ℝ} {r : ℝ}
  {d : ℂ → EuclideanSpace ℝ (Fin 3)}

/-- The rim of the disc lies on the unit sphere. -/
theorem norm_eq_one (h : IsCutInDisc T k k' r d) {z : ℂ} (hz : ‖z‖ = 1) : ‖d z‖ = 1 := by
  have hzr := mem_ball_zero_iff.2 (hz ▸ h.one_lt)
  have h1 := nonpos_of_outside h.one_lt hz (φ := fun w => 1 - ‖d w‖)
    (continuousAt_const.sub
      (h.contDiffOn.continuousOn.continuousAt (isOpen_ball.mem_nhds hzr)).norm) fun w hw hwr => by
      have := not_le.1 fun h' => hw.not_ge ((h.norm_le_iff hwr).1 h')
      linarith
  exact le_antisymm ((h.norm_le_iff (mem_ball_zero_iff.1 hzr)).2 hz.le) (by linarith)

/-- **The ball pushed across its boundary.**  After a diffeomorphism which moves along the rays the
zeros of `k` meet the ball in the same disc, which crosses the sphere in its rim only, and with
positive speed; the zeros of `k'` in the ball are inside, except for the rim. -/
theorem exists_pushed (h : IsCutInDisc T k k' r d) {O : Set (EuclideanSpace ℝ (Fin 3))}
    (hO : IsOpen O) (hBO : closedBall 0 1 ⊆ O) :
    ∃ (Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 3)) (R c : ℝ), 1 < R ∧ 0 < c ∧
      (∀ y, ‖Φ y‖ ≤ R → y ∈ O ∩ T) ∧
      (∀ z, ‖z‖ ≤ 1 → ‖Φ (d z)‖ ≤ 1 - c * (1 - ‖z‖)) ∧
      (∀ z, ‖z‖ = 1 → ‖Φ (d z)‖ = 1) ∧
      (∀ y ∈ T, 1 < ‖y‖ → k y = 0 → 1 < ‖Φ y‖) ∧
      (∀ y, ‖y‖ ≤ 1 → k' y = 0 → y ∉ d '' sphere 0 1 → ‖Φ y‖ < 1) ∧
      ∀ y, 1 ≤ ‖Φ y‖ → y ≠ 0 ∧ ∀ t : ℝ, 1 < t → 1 < ‖Φ (t • y)‖ := by
  obtain ⟨δ, hδ, hδO⟩ := (isCompact_closedBall (0 : E3) 1).exists_cthickening_subset_open
    (hO.inter h.isOpen) (subset_inter hBO h.closedBall_subset)
  rw [cthickening_closedBall hδ.le zero_le_one] at hδO
  obtain ⟨η, hη, hη1, hη2, hη3⟩ := h.exists_separating
  obtain ⟨χ, hχ, hχ01, hχ1, C, hC, -, hχ0⟩ := Manifold.exists_contDiff_eq_one_near
    (isCompact_closedBall (0 : E3) 1) isOpen_univ (subset_univ _)
  have hχ1' : ∀ y, ‖y‖ ≤ 1 → χ y = 1 := fun y hy =>
    hχ1.self_of_nhdsSet y (mem_closedBall_zero_iff.2 hy)
  obtain ⟨ε, Φ, hε, hΦ, hs, hΦδ, hray⟩ := exists_ray_displacement (hχ.mul hη) hC
    (fun x hx => by rw [hχ0 x hx, zero_mul]) (half_pos hδ)
  have hn : ∀ y, ‖Φ y‖ = (1 - ε * (χ y * η y)) * ‖y‖ := fun y => by
    rw [hΦ, norm_smul, Real.norm_of_nonneg]
    linarith [(abs_le.1 (hs y)).2]
  have hn1 : ∀ y, ‖y‖ ≤ 1 → ‖Φ y‖ = (1 - ε * η y) * ‖y‖ := fun y hy => by
    rw [hn, hχ1' y hy, one_mul]
  have hne : ∀ y, 1 ≤ ‖Φ y‖ → y ≠ 0 := fun y hy h0 => by
    rw [h0, hn, norm_zero, mul_zero] at hy
    exact absurd hy (by norm_num)
  refine ⟨Φ, 1 + δ / 2, ε / 2, by linarith, half_pos hε, fun y hy => ?_, fun z hz => ?_,
    fun z hz => ?_, fun y hyT hy hky => ?_, fun y hy hky hyC => ?_, fun y hy =>
      ⟨hne y hy, fun t ht => hy.trans_lt (hray y t (hne y hy) ht)⟩⟩
  · refine hδO (mem_closedBall_zero_iff.2 ?_)
    have h1 := norm_sub_norm_le y (Φ y)
    rw [norm_sub_rev] at h1
    linarith [hΦδ y]
  · have h1 := (h.norm_le_iff (hz.trans_lt h.one_lt)).2 hz
    have h2 := (abs_le.1 (hs (d z))).2
    rw [hχ1' _ h1, one_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left (hη1 z hz) hε.le
    have h4 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 (h2.trans (by norm_num) : _ ≤ (1 : ℝ)))
    have h5 := mul_nonneg hε.le (mul_nonneg (norm_nonneg z) (sub_nonneg.2 hz))
    rw [hn1 _ h1]
    nlinarith
  · have hzr := mem_ball_zero_iff.2 (hz ▸ h.one_lt)
    have h1 : η (d z) ≤ 0 := nonpos_of_outside h.one_lt hz (φ := fun w => η (d w))
      (hη.continuous.continuousAt.comp
        (h.contDiffOn.continuousOn.continuousAt (isOpen_ball.mem_nhds hzr))) fun w hw hwr => by
        have hwr' := mem_ball_zero_iff.2 hwr
        exact hη3 _ (h.mapsTo hwr') (not_le.1 fun h' => hw.not_ge ((h.norm_le_iff hwr).1 h'))
          (h.map_eq_zero w hwr')
    have h2 := hη1 z hz.le
    rw [hz] at h2
    have h3 : η (d z) = 0 := le_antisymm h1 (by linarith)
    rw [hn1 _ (h.norm_eq_one hz).le, h3, h.norm_eq_one hz]
    ring
  · have h1 := mul_nonpos_of_nonneg_of_nonpos hε.le
      (mul_nonpos_of_nonneg_of_nonpos (hχ01 y).1 (hη3 y hyT hy hky))
    rw [hn]
    nlinarith
  · have h1 := mul_pos hε (hη2 y hy hky hyC)
    have h2 := (abs_le.1 (hs y)).2
    rw [hχ1' _ hy, one_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left hy (sub_nonneg.2 (h2.trans (by norm_num) : _ ≤ (1 : ℝ)))
    rw [hn1 _ hy]
    linarith

end IsCutInDisc

end FloerNaturality.FlatBall

end
