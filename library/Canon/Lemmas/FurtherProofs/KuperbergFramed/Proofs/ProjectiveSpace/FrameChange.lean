/-
The rotation and the twist along a circle after a change of the framing.
-/
import Canon.Lemmas.Kuperberg.SphereCircle.Angles
import Canon.Lemmas.FurtherProofs.KuperbergFramed.NormalWinding

/-!
# Rotation and twist after a change of the framing

A framing is changed along a part of a circle, where before and after the change the first vector
points to one side of the circle and the third vector to the upper side of the surface. Then the
rotation and the twist along the circle change by less than half a turn.

## Main results

* `FurtherProofs.KuperbergFramed.exists_isCircleRotation_of_eq_or_pos`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Kuperberg Kuperberg.SphereCircle

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- A product with a conjugate lies in the slit plane if the two numbers are equal or both in the
upper half plane. -/
theorem mul_conj_mem_slitPlane {z w : ℂ} (hz : z ≠ 0) (h : w = z ∨ 0 < z.im ∧ 0 < w.im) :
    w * (starRingEnd ℂ) z ∈ Complex.slitPlane := by
  rcases h with rfl | ⟨h1, h2⟩
  · rw [Complex.mul_conj]
    exact Complex.ofReal_mem_slitPlane.2 (Complex.normSq_pos.2 hz)
  · rw [Complex.mem_slitPlane_iff]
    by_contra hc
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, not_or, not_lt,
      not_not] at hc
    have h3 := mul_nonpos_of_nonpos_of_nonneg hc.1 h1.le
    have h4 : 0 < w.im * (z.re ^ 2 + z.im ^ 2) := mul_pos h2 (by positivity)
    exact absurd (show w.im * (z.re ^ 2 + z.im ^ 2) ≤ 0 by linear_combination h3 + z.re * hc.2)
      (not_le.2 h4)

/-- The angles of two numbers add up to an angle of their product, up to a positive factor. -/
theorem isAngle_add_arg {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) {a : ℝ} (h : IsAngle z.re z.im a) :
    IsAngle w.re w.im (a + (w * (starRingEnd ℂ) z).arg / (2 * π)) := by
  have h0 : w * (starRingEnd ℂ) z ≠ 0 := mul_ne_zero hw ((map_ne_zero _).2 hz)
  obtain ⟨h1, h2⟩ := isAngle_arg h0
  set b := (w * (starRingEnd ℂ) z).arg / (2 * π)
  obtain ⟨h3, h4⟩ := h
  have hn : 0 < z.re ^ 2 + z.im ^ 2 := by
    have := Complex.normSq_pos.2 hz
    rw [Complex.normSq_apply] at this
    nlinarith
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] at h1 h2
  have e : 2 * π * (a + b) = 2 * π * a + 2 * π * b := by ring
  rw [IsAngle, e, Real.sin_add, Real.cos_add]
  generalize Real.cos (2 * π * a) = ca at *
  generalize Real.sin (2 * π * a) = sa at *
  generalize Real.cos (2 * π * b) = cb at *
  generalize Real.sin (2 * π * b) = sb at *
  have k1 : (z.re ^ 2 + z.im ^ 2) * (w.re * (sa * cb + ca * sb)) =
      (z.re ^ 2 + z.im ^ 2) * (w.im * (ca * cb - sa * sb)) := by
    linear_combination (w.re * (z.re * cb - z.im * sb) + w.im * (z.im * cb + z.re * sb)) * h3 +
      (z.re * ca + z.im * sa) * h1
  refine ⟨mul_left_cancel₀ hn.ne' k1, (mul_pos_iff_of_pos_left hn).1 ?_⟩
  have k2 := mul_pos h4 h2
  linear_combination k2 - (w.im * (z.re * cb - z.im * sb) - w.re * (z.im * cb + z.re * sb)) * h3

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {F G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
  {h : M → ℝ} {c : Circle → M}

/-- The velocity of a smooth closed curve in a framing is continuous. -/
theorem continuous_frameVelocity (hF : Manifold.IsFraming o F)
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s : ℝ => c (Circle.exp s)) :
    Continuous (frameVelocity F c) := by
  have h1 : Continuous fun t : ℝ => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp (Continuous.prodMk_left 1)
  exact hF.continuous_symm.comp ((hc.continuous_tangentMap (by simp)).comp h1)

/-- The pair of numbers whose angle is the rotation along the curve `c`. -/
def rotationPair (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (h : M → ℝ)
    (c : Circle → M) (τ : ℝ) : ℂ :=
  ⟨frameVelocity F c τ 0 * Real.sqrt (∑ i, frameGradient F h (c (Circle.exp τ)) i ^ 2),
    frameVelocity F c τ 1 * frameGradient F h (c (Circle.exp τ)) 2 -
      frameVelocity F c τ 2 * frameGradient F h (c (Circle.exp τ)) 1⟩

/-- The pair of numbers whose angle is the twist along the curve `c`. -/
def twistingPair (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (h : M → ℝ)
    (c : Circle → M) (τ : ℝ) : ℂ :=
  ⟨frameGradient F h (c (Circle.exp τ)) 1, frameGradient F h (c (Circle.exp τ)) 2⟩

theorem continuous_rotationPair (hF : Manifold.IsFraming o F) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s : ℝ => c (Circle.exp s)) :
    Continuous (rotationPair F h c) := by
  have h1 : ∀ i : Fin 3, Continuous fun τ => frameVelocity F c τ i := fun i =>
    (EuclideanSpace.proj i).continuous.comp (continuous_frameVelocity hF hc)
  have h2 : ∀ i : Fin 3, Continuous fun τ : ℝ => frameGradient F h (c (Circle.exp τ)) i := fun i =>
    (continuous_frameGradient hF hh i).comp hc.continuous
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (((h1 0).mul (Real.continuous_sqrt.comp
      (continuous_finsetSum _ fun i _ => (h2 i).pow 2))).prodMk
      (((h1 1).mul (h2 2)).sub ((h1 2).mul (h2 1))))

theorem continuous_twistingPair (hF : Manifold.IsFraming o F) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s : ℝ => c (Circle.exp s)) :
    Continuous (twistingPair F h c) := by
  have h2 : ∀ i : Fin 3, Continuous fun τ : ℝ => frameGradient F h (c (Circle.exp τ)) i := fun i =>
    (continuous_frameGradient hF hh i).comp hc.continuous
  exact Complex.equivRealProdCLM.symm.continuous.comp ((h2 1).prodMk (h2 2))

/-- A continuous angle of a pair changes by less than half a turn if the pair is changed only where
it is in the upper half plane, within the upper half plane. -/
theorem exists_angle_of_eq_or_pos {s : Set ℝ} {z w : ℝ → ℂ} (hz : Continuous z) (hw : Continuous w)
    {ϑ : ℝ → ℝ} (hϑ : ContinuousOn ϑ s) (ha : ∀ τ ∈ s, IsAngle (z τ).re (z τ).im (ϑ τ))
    (h : ∀ τ ∈ s, w τ = z τ ∨ 0 < (z τ).im ∧ 0 < (w τ).im) :
    ∃ ϑ' : ℝ → ℝ, ContinuousOn ϑ' s ∧ (∀ τ ∈ s, IsAngle (w τ).re (w τ).im (ϑ' τ)) ∧
      (∀ τ ∈ s, |ϑ' τ - ϑ τ| < 1 / 2) ∧ ∀ τ, w τ = z τ → ϑ' τ = ϑ τ := by
  have hz0 : ∀ τ ∈ s, z τ ≠ 0 := fun τ hτ h0 => (ha τ hτ).ne_zero (by rw [h0]; rfl)
  have hw0 : ∀ τ ∈ s, w τ ≠ 0 := fun τ hτ h0 => by
    rcases h τ hτ with h1 | ⟨-, h1⟩
    · exact hz0 τ hτ (h1 ▸ h0)
    · rw [h0] at h1
      exact lt_irrefl _ h1
  have hs : ∀ τ ∈ s, w τ * (starRingEnd ℂ) (z τ) ∈ Complex.slitPlane := fun τ hτ =>
    mul_conj_mem_slitPlane (hz0 τ hτ) (h τ hτ)
  refine ⟨fun τ => ϑ τ + (w τ * (starRingEnd ℂ) (z τ)).arg / (2 * π),
    hϑ.add (continuousOn_arg_comp (hw.mul (Complex.continuous_conj.comp hz)) hs),
    fun τ hτ => isAngle_add_arg (hz0 τ hτ) (hw0 τ hτ) (ha τ hτ), fun τ hτ => ?_, fun τ hτ => ?_⟩
  · have h1 := Complex.mem_slitPlane_iff_arg.1 (hs τ hτ)
    have h2 := Real.pi_pos
    rw [add_sub_cancel_left, abs_div, abs_of_pos (by positivity : 0 < 2 * π), div_lt_iff₀
      (by positivity)]
    have h3 := Complex.abs_arg_le_pi (w τ * (starRingEnd ℂ) (z τ))
    refine lt_of_le_of_ne (by linarith) fun h4 => h1.1 ?_
    rcases abs_eq_abs.1 (h4.trans (by rw [abs_of_pos h2]; ring : _ = |π|)) with h5 | h5
    · exact h5
    · linarith [Complex.neg_pi_lt_arg (w τ * (starRingEnd ℂ) (z τ))]
  · simp only [hτ, Complex.mul_conj]
    rw [Complex.arg_ofReal_of_nonneg (Complex.normSq_nonneg _), zero_div, add_zero]

/-- **Rotation and twist after a change of the framing.** The framing is changed along a part of the
circle away from the base point, where before and after the change the pairs of the rotation and of
the twist are in the upper half plane. -/
theorem exists_isCircleRotation_of_eq_or_pos (hF : Manifold.IsFraming o F)
    (hG : Manifold.IsFraming o G) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) {σ : ℝ} {ϑ ψ : ℝ → ℝ} {θ ψ₀ : ℝ}
    (H : IsCircleRotation F h c σ ϑ ψ θ ψ₀) (hend : ∀ᶠ τ in 𝓝 0, G (c (Circle.exp τ)) =
      F (c (Circle.exp τ)))
    (hcase : ∀ τ, G (c (Circle.exp τ)) = F (c (Circle.exp τ)) ∨
      (0 < (rotationPair F h c τ).im ∧ 0 < (rotationPair G h c τ).im) ∧
        0 < (twistingPair F h c τ).im ∧ 0 < (twistingPair G h c τ).im) :
    ∃ ϑ' ψ' : ℝ → ℝ, IsCircleRotation G h c σ ϑ' ψ' θ ψ₀ ∧
      ∀ τ ∈ Ioo 0 (2 * π), |ϑ' τ - ϑ τ| < 1 / 2 ∧ |ψ' τ - ψ τ| < 1 / 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := H
  have heq : ∀ τ, G (c (Circle.exp τ)) = F (c (Circle.exp τ)) →
      (∀ i, frameGradient G h (c (Circle.exp τ)) i = frameGradient F h (c (Circle.exp τ)) i) ∧
        frameVelocity G c τ = frameVelocity F c τ := fun τ hτ =>
    ⟨fun i => by rw [frameGradient, hτ]; rfl, by rw [frameVelocity, hτ]; rfl⟩
  have hrot : ∀ τ, G (c (Circle.exp τ)) = F (c (Circle.exp τ)) →
      rotationPair G h c τ = rotationPair F h c τ := fun τ hτ => by
    simp only [rotationPair, (heq τ hτ).1, (heq τ hτ).2]
  have htw : ∀ τ, G (c (Circle.exp τ)) = F (c (Circle.exp τ)) →
      twistingPair G h c τ = twistingPair F h c τ := fun τ hτ => by
    simp only [twistingPair, (heq τ hτ).1]
  obtain ⟨ϑ', k1, k2, k3, k4⟩ := exists_angle_of_eq_or_pos (continuous_rotationPair hF hh h1)
    (continuous_rotationPair hG hh h1) h2 (fun τ hτ => (h4 τ hτ).1)
    fun τ _ => (hcase τ).imp (hrot τ) fun h => h.1
  obtain ⟨ψ', l1, l2, l3, l4⟩ := exists_angle_of_eq_or_pos (continuous_twistingPair hF hh h1)
    (continuous_twistingPair hG hh h1) h3 (fun τ hτ => (h4 τ hτ).2)
    fun τ _ => (hcase τ).imp (htw τ) fun h => h.2
  have hend' : ∀ᶠ τ in 𝓝 (2 * π), G (c (Circle.exp τ)) = F (c (Circle.exp τ)) := by
    have h11 : Tendsto (fun τ : ℝ => τ - 2 * π) (𝓝 (2 * π)) (𝓝 0) :=
      (continuous_id.sub continuous_const).tendsto' _ _ (by simp)
    filter_upwards [h11.eventually hend] with τ hτ
    rwa [Circle.exp_sub_two_pi] at hτ
  have h0 := hend.self_of_nhds
  rw [Circle.exp_zero] at h0
  have hgr : ∀ i, frameGradient G h (c 1) i = frameGradient F h (c 1) i := fun i => by
    rw [frameGradient, h0]
    rfl
  refine ⟨ϑ', ψ', ⟨h1, k1, l1, fun τ hτ => ⟨k2 τ hτ, l2 τ hτ⟩, h5.congr' ?_, h6.congr' ?_,
    h7.congr' ?_, h8.congr' ?_, h9, by rwa [hgr, hgr, hgr]⟩, fun τ hτ => ⟨k3 τ hτ, l3 τ hτ⟩⟩
  · exact (hend.filter_mono nhdsWithin_le_nhds).mono fun τ hτ => (k4 τ (hrot τ hτ)).symm
  · exact (hend'.filter_mono nhdsWithin_le_nhds).mono fun τ hτ => (k4 τ (hrot τ hτ)).symm
  · exact (hend.filter_mono nhdsWithin_le_nhds).mono fun τ hτ => (l4 τ (htw τ hτ)).symm
  · exact (hend'.filter_mono nhdsWithin_le_nhds).mono fun τ hτ => (l4 τ (htw τ hτ)).symm

end FurtherProofs.KuperbergFramed

end
