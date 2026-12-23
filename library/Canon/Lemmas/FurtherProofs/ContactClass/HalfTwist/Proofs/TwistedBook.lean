/-
Half twists do not change the contact structure that an open book supports.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Proofs.AdaptedTurning
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.BoxForm
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.TurningBook
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.TwistDeriv

/-!
# Half twists and contact structures

A multiple of the differential of the time in the twist box has cross terms with the turning forms
before and after the half twists that are not negative.  So a contact form that has a positive cross
term with the first is isotopic to one that has a positive cross term with the second.

* `HalfTwist.exists_isSupportingOpenBook_twist`: after half twists an open book supports the same
  contact structure.
-/

open Set Function Filter Topology Module ContactClass GaugeAnalysis.ContactExistence Manifold3
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass.HalfTwist

/-- A common factor of modulus one does not matter. -/
theorem im_conj_exp_mul (t : ℝ) (u v : ℂ) :
    (conj (Complex.exp (t * Complex.I) * u) * (Complex.exp (t * Complex.I) * v)).im =
      (conj u * v).im := by
  have h : conj (Complex.exp (t * Complex.I)) * Complex.exp (t * Complex.I) = 1 := by
    rw [Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]
    simp
  rw [map_mul, mul_mul_mul_comm, h, one_mul]

/-- The cross term of the turning forms before and after half twists. -/
theorem crossTerm_twistVelocity (v z κ l : ℂ) (X c : ℝ) :
    2 * ((conj v * twistVelocity v z 0 0 X c (1, 0)).im *
        (conj (twistVelocity v z κ l X c (0, 1)) * twistVelocity v z κ l X c (0, Complex.I)).im -
      (conj v * twistVelocity v z 0 0 X c (0, 1)).im *
        (conj (twistVelocity v z κ l X c (1, 0)) * twistVelocity v z κ l X c (0, Complex.I)).im +
      (conj v * twistVelocity v z 0 0 X c (0, Complex.I)).im *
        (conj (twistVelocity v z κ l X c (1, 0)) * twistVelocity v z κ l X c (0, 1)).im) +
    ((conj (v + X * κ) * twistVelocity v z κ l X c (1, 0)).im *
        (2 * (conj (twistVelocity v z 0 0 X c (0, 1)) *
          twistVelocity v z 0 0 X c (0, Complex.I)).im) -
      (conj (v + X * κ) * twistVelocity v z κ l X c (0, 1)).im *
        (2 * (conj (twistVelocity v z 0 0 X c (1, 0)) *
          twistVelocity v z 0 0 X c (0, Complex.I)).im) +
      (conj (v + X * κ) * twistVelocity v z κ l X c (0, Complex.I)).im *
        (2 * (conj (twistVelocity v z 0 0 X c (1, 0)) *
          twistVelocity v z 0 0 X c (0, 1)).im)) =
    2 * Complex.normSq z * X * (X - c * Complex.normSq v) *
      (Complex.normSq κ + (conj κ * l).im) := by
  simp only [twistVelocity, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.normSq_apply, Complex.zero_re, Complex.zero_im, Complex.one_re,
    Complex.one_im]
  ring

/-- The cross term of a turning form after half twists with a multiple of the differential of the
time. -/
theorem time_crossTerm_twistVelocity (v z κ l : ℂ) (X c τ : ℝ) :
    2 * (τ * X * (conj (twistVelocity v z κ l X c (0, 1)) *
        twistVelocity v z κ l X c (0, Complex.I)).im) +
      ((conj (v + X * κ) * twistVelocity v z κ l X c (0, 1)).im *
        (τ * (c * (conj v * (z * Complex.I)).re)) -
      (conj (v + X * κ) * twistVelocity v z κ l X c (0, Complex.I)).im *
        (τ * (c * (conj v * (z * 1)).re))) =
    Complex.normSq z * τ *
      (2 * X * (1 + c * (conj v * κ).re) - c * (conj (v + X * κ) * v).re) := by
  simp only [twistVelocity, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.normSq_apply, Complex.one_re, Complex.one_im]
  ring

/-- The factor of the cross term that depends on the angle of the half twists is not negative. -/
theorem normSq_add_im_nonneg (t : ℝ) {a' : ℝ} (ha' : 0 ≤ a') :
    0 ≤ Complex.normSq (1 - Complex.exp (t * Complex.I)) + (conj (1 - Complex.exp (t * Complex.I)) *
      -(a' * Complex.I * Complex.exp (t * Complex.I))).im := by
  have h : Complex.normSq (1 - Complex.exp (t * Complex.I)) +
      (conj (1 - Complex.exp (t * Complex.I)) *
        -(a' * Complex.I * Complex.exp (t * Complex.I))).im = (2 + a') * (1 - Real.cos t) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    linear_combination (1 + a') * Real.sin_sq_add_cos_sq t
  rw [h]
  exact mul_nonneg (by linarith) (by linarith [Real.cos_le_one t])

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {s : M → ℂ} {Φ : ℝ × ℂ → M}
  {m : ℕ} {ε : ℝ} {χ a : ℝ → ℝ}

namespace IsTwistBox

variable (hΦ : IsTwistBox o s Φ ε)

include hΦ

/-- The positive frame of the box. -/
theorem exists_frame {p : ℝ × ℂ} (hp : p ∈ box ε) :
    ∃ b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) (Φ p)),
      b.orientation = o.toFun (Φ p) ∧
      frame b = ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ p ((1 : ℝ), (0 : ℂ)),
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ p ((0 : ℝ), (1 : ℂ)),
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ p ((0 : ℝ), Complex.I)] := by
  obtain ⟨b, hb, hbe⟩ := ContactOpenBook.exists_basis_of_preservesAt (hΦ.preservesAt p hp)
  refine ⟨b, hb, funext fun k => ?_⟩
  fin_cases k
  · exact (hbe 0).trans (congrArg _ realComplexBasis_zero)
  · exact (hbe 1).trans (congrArg _ realComplexBasis_one)
  · exact (hbe 2).trans (congrArg _ realComplexBasis_two)

/-- In the box the cross term of the turning forms before and after the half twists is not
negative. -/
theorem isNonnegAt_crossTerm_twist [T2Space M] (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ s)
    (h : IsTwist m ε χ a) {p : ℝ × ℂ} (hp : p ∈ box ε) :
    IsNonnegAt o (crossTerm (turningForm s) (turningForm (twist χ a s Φ ε))) (Φ p) := by
  obtain ⟨c, hc0, -, -, -, hχ⟩ := h.exists_hasFDerivAt_cutoff (p.2 ^ 2 - 1)
  have ha := (h.contDiff_angle.differentiable (by simp) p.1).hasDerivAt
  have hF := hΦ.contMDiff_twist hs h
  have hd := hΦ.dC_eq hF (fun q hq => hΦ.twist_apply χ a hq) hp hχ ha
  have hd₀ := hΦ.dC_eq hs (a := fun _ => 0) (fun q hq => (hΦ.apply_eq q hq).trans
    (by simp [twistModel])) hp hχ (hasDerivAt_const _ _)
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_self, neg_zero] at hd₀
  obtain ⟨b, hb, hbe⟩ := hΦ.exists_frame hp
  refine (isNonnegAt_iff _ hb).2 ?_
  rw [hbe, crossTerm_turningForm_apply hF]
  simp only [turningForm_apply hs, extDeriv_turningForm_apply hs, hd, hd₀, hΦ.apply_eq p hp,
    hΦ.twist_apply χ a hp, twistModel, im_conj_exp_mul]
  rw [crossTerm_twistVelocity]
  refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Complex.normSq_nonneg _))
    (h.cutoff_nonneg _)) ?_) (normSq_add_im_nonneg _ h.monotone_angle.deriv_nonneg)
  linarith [h.cutoff_nonneg ‖p.2 ^ 2 - 1‖,
    mul_nonneg (neg_nonneg.2 hc0) (Complex.normSq_nonneg (p.2 ^ 2 - 1))]

/-- In the box a multiple of the differential of the time has no negative cross term with the
turning form after the half twists, and a positive one where the cut-off is positive, except in the
middle between the strands. -/
theorem isNonnegAt_crossTerm_form {ρ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (hτ0 : ∀ t, 0 ≤ τ t) (h : IsTwist m ε χ a) {F : M → ℂ}
    (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F) {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hFΦ : ∀ p ∈ box ε, F (Φ p) = twistModel χ g p) {p : ℝ × ℂ} (hp : p ∈ box ε)
    (hρ : ∀ v : ℝ × ℂ, ρ (Φ p) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ p v] =
      τ p.1 * χ ‖p.2 ^ 2 - 1‖ * v.1)
    (hρ' : ∀ v w : ℝ × ℂ, Manifold.extDeriv (𝓡 3) ρ (Φ p) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ p v,
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ p w] =
        fderiv ℝ (fun p : ℝ × ℂ => τ p.1 * χ ‖p.2 ^ 2 - 1‖) p v * w.1 -
          fderiv ℝ (fun p : ℝ × ℂ => τ p.1 * χ ‖p.2 ^ 2 - 1‖) p w * v.1) :
    IsNonnegAt o (crossTerm ρ (turningForm F)) (Φ p) ∧ (0 < τ p.1 → p.2 ≠ 0 →
      0 < χ ‖p.2 ^ 2 - 1‖ → IsPositiveAt o (crossTerm ρ (turningForm F)) (Φ p)) := by
  obtain ⟨c, hc0, hc1, hc2, -, hχ⟩ := h.exists_hasFDerivAt_cutoff (p.2 ^ 2 - 1)
  have hd := hΦ.dC_eq hF hFΦ hp hχ (hg p.1).hasDerivAt
  have hφ : ∀ w : ℂ, fderiv ℝ (fun p : ℝ × ℂ => τ p.1 * χ ‖p.2 ^ 2 - 1‖) p (0, w) =
      τ p.1 * (c * (conj (p.2 ^ 2 - 1) * (2 * p.2 * w)).re) := fun w => by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => τ p.1 * χ ‖p.2 ^ 2 - 1‖ :=
      (hτ.comp contDiff_fst).mul (h.contDiff_cutoff_norm.comp ((contDiff_snd.pow 2).sub
        contDiff_const))
    have h2 : HasDerivAt (fun r : ℝ => p + r • ((0 : ℝ), w)) (0, w) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), w)).const_add p
    have h3 := ((h1.differentiable (by simp)) p).hasFDerivAt.comp_hasDerivAt_of_eq 0 h2 (by simp)
    refine h3.unique (((hasDerivAt_cutoff hχ w).const_mul (τ p.1)).congr_of_eventuallyEq
      (.of_forall fun r => ?_))
    simp
  obtain ⟨b, hb, hbe⟩ := hΦ.exists_frame hp
  have key : crossTerm ρ (turningForm F) (Φ p) (frame b) = Complex.normSq (2 * p.2) * τ p.1 *
      (2 * χ ‖p.2 ^ 2 - 1‖ * (1 + c * (conj (p.2 ^ 2 - 1) *
        (1 - Complex.exp (g p.1 * Complex.I))).re) - c * (conj (p.2 ^ 2 - 1 + χ ‖p.2 ^ 2 - 1‖ *
          (1 - Complex.exp (g p.1 * Complex.I))) * (p.2 ^ 2 - 1)).re) := by
    rw [hbe, crossTerm_turningForm_apply hF, ← time_crossTerm_twistVelocity (l :=
      -(deriv g p.1 * Complex.I * Complex.exp (g p.1 * Complex.I)))]
    simp only [hd, hFΦ p hp, twistModel, im_conj_exp_mul, hρ, hρ', hφ]
    ring
  have h1 : ‖1 - Complex.exp (g p.1 * Complex.I)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, Complex.norm_exp_ofReal_mul_I]
    norm_num
  generalize 1 - Complex.exp (g p.1 * Complex.I) = κ at key h1
  generalize p.2 ^ 2 - 1 = v at key hc1 hc2
  have h2 : 0 < 1 + c * (conj v * κ).re := by
    have h3 := (Complex.re_le_norm (conj v * κ)).trans_eq (norm_mul _ _)
    rw [Complex.norm_conj] at h3
    nlinarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg v)]
  have h3 : c * (conj (v + χ ‖v‖ * κ) * v).re ≤ 0 := by
    rcases hc2 with rfl | hv
    · rw [zero_mul]
    · refine mul_nonpos_of_nonpos_of_nonneg hc0 ?_
      have h4 := neg_le_of_abs_le (Complex.abs_re_le_norm (conj κ * v))
      rw [norm_mul, Complex.norm_conj] at h4
      have h5 : (conj (v + χ ‖v‖ * κ) * v).re = ‖v‖ ^ 2 + χ ‖v‖ * (conj κ * v).re := by
        rw [map_add, add_mul, Complex.add_re, Complex.conj_mul', map_mul, Complex.conj_ofReal,
          mul_assoc, Complex.re_ofReal_mul]
        norm_cast
      rw [h5]
      have h6 := mul_le_mul_of_nonneg_right h1 (norm_nonneg v)
      nlinarith [mul_nonneg (h.cutoff_nonneg ‖v‖) (neg_le_iff_add_nonneg.1 h4),
        mul_le_mul_of_nonneg_left h6 (h.cutoff_nonneg ‖v‖),
        mul_le_mul_of_nonneg_right (h.cutoff_le_one ‖v‖) (norm_nonneg v)]
  have h6 := h.cutoff_nonneg ‖v‖
  refine ⟨(isNonnegAt_iff _ hb).2 ?_, fun ht hz hX => (isPositiveAt_iff _ hb).2 ?_⟩
  · rw [key]
    exact mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (hτ0 _))
      (by linarith [mul_nonneg (mul_nonneg zero_le_two h6) h2.le])
  · rw [key]
    exact mul_pos (mul_pos (Complex.normSq_pos.2 (mul_ne_zero two_ne_zero hz)) ht)
      (by linarith [mul_pos (mul_pos two_pos hX) h2])

/-- At the middle between the strands, and where the cut-off vanishes, a cross term with the turning
form stays positive after the half twists. -/
theorem isPositiveAt_crossTerm_twist [T2Space M] (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ s)
    (h : IsTwist m ε χ a) {μ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {p : ℝ × ℂ}
    (hp : p ∈ box ε) (hz : p.2 = 0 ∨ χ ‖p.2 ^ 2 - 1‖ = 0)
    (hμ : IsPositiveAt o (crossTerm μ (turningForm s)) (Φ p)) :
    IsPositiveAt o (crossTerm μ (turningForm (twist χ a s Φ ε))) (Φ p) := by
  obtain ⟨c, -, -, -, hc, hχ⟩ := h.exists_hasFDerivAt_cutoff (p.2 ^ 2 - 1)
  have ha := (h.contDiff_angle.differentiable (by simp) p.1).hasDerivAt
  have ha0 : 0 ≤ deriv a p.1 := h.monotone_angle.deriv_nonneg
  have hF := hΦ.contMDiff_twist hs h
  have hd := hΦ.dC_eq hF (fun q hq => hΦ.twist_apply χ a hq) hp hχ ha
  have hd₀ := hΦ.dC_eq hs (a := fun _ => 0) (fun q hq => (hΦ.apply_eq q hq).trans
    (by simp [twistModel])) hp hχ (hasDerivAt_const _ _)
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_self, neg_zero] at hd₀
  obtain ⟨b, hb, hbe⟩ := hΦ.exists_frame hp
  refine (isPositiveAt_iff _ hb).2 ?_
  have h1 := hμ b hb
  rw [hbe, crossTerm_turningForm_apply hs] at h1
  rw [hbe, crossTerm_turningForm_apply hF]
  simp only [hd₀, hΦ.apply_eq p hp, im_conj_exp_mul] at h1
  simp only [hd, hΦ.twist_apply χ a hp, twistModel, im_conj_exp_mul]
  rcases hz with hz | hz
  · rw [hz] at h1 ⊢
    simp [twistVelocity, h.cutoff_eq_one 1 (by norm_num)] at h1 ⊢
    refine mul_pos (lt_of_lt_of_eq (by linarith : 0 < 1 + deriv a p.1) ?_) h1
    linear_combination -(1 + deriv a p.1) * Real.sin_sq_add_cos_sq (a p.1)
  · rw [hc hz, hz] at h1 ⊢
    simpa [twistVelocity] using h1

end IsTwistBox

/-- The cross term with a turning form depends on the function only to first order. -/
theorem crossTerm_turningForm_congr {F G : M → ℂ} (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F)
    (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ G) {x : M} (h : F =ᶠ[𝓝 x] G)
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (v : Fin 3 → TangentSpace (𝓡 3) x) :
    crossTerm α (turningForm F) x v = crossTerm α (turningForm G) x v := by
  rw [show v = ![v 0, v 1, v 2] by funext i; fin_cases i <;> rfl, crossTerm_turningForm_apply hF,
    crossTerm_turningForm_apply hG, h.self_of_nhds, dC, dC, dC, h.mfderiv_eq]
  rfl

/-- **Half twists keep the contact structure.**  If an open book supports a contact form, then so
does the book with the half twists. -/
theorem exists_isSupportingOpenBook_twist {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hα : IsSupportingOpenBook o α L π)
    (hs : IsBookFunction L π s) (hΦ : IsTwistBox o s Φ ε) (h : IsTwist m ε χ a) :
    ∃ B : OpenBook o, IsSupportingOpenBook o α B.binding B.proj ∧
      B.binding.carrier = {x | twist χ a s Φ ε x = 0} ∧
      B.proj = fun x => twist χ a s Φ ε x / (‖twist χ a s Φ ε x‖ : ℂ) := by
  obtain ⟨μ, hαμ, hμ⟩ := exists_isContactIsotopic_crossTerm_turningForm hα hs
  obtain ⟨hcompact, hT2, A, -, hA, -, hA1⟩ := id hαμ
  have hμc : IsContactForm o μ := hA1 ▸ hA 1
  have hs' := hs.contMDiff
  have hF := hΦ.contMDiff_twist hs' h
  have hε := hΦ.pos
  have heq : ∀ x ∉ Φ '' twistCore ε, twist χ a s Φ ε =ᶠ[𝓝 x] s := fun x hx => by
    filter_upwards [hΦ.isClosed_image_twistCore.isOpen_compl.mem_nhds hx] with y hy
    exact hΦ.twist_of_notMem h hy
  -- a multiple of the differential of the time
  let τ : ContDiffBump (0 : ℝ) := ⟨ε / 2, 3 * ε / 4, by linarith, by linarith⟩
  have hτ : τ.rOut = 3 * ε / 4 := rfl
  have hφ : ContDiff ℝ ∞ fun p : ℝ × ℂ => τ p.1 * χ ‖p.2 ^ 2 - 1‖ :=
    (τ.contDiff.comp contDiff_fst).mul (h.contDiff_cutoff_norm.comp ((contDiff_snd.pow 2).sub
      contDiff_const))
  have hKb : twistCore (3 * ε / 2) ⊆ box ε := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      (twistCore_subset_box (by linarith : 0 < 3 * ε / 2) hp).2⟩
  obtain ⟨ρ, hρ, hρV, hρ0, hρK⟩ := hΦ.exists_form hφ (isCompact_twistCore _) hKb fun p hp => by
    rcases le_or_gt ‖p.2 ^ 2 - 1‖ 14 with h1 | h1
    · rw [τ.zero_of_le_dist, zero_mul]
      rw [Real.dist_eq, sub_zero]
      by_contra h2
      obtain ⟨h3, h4⟩ := abs_lt.1 (not_le.1 h2)
      exact hp ⟨⟨by linarith, by linarith⟩, h1⟩
    · rw [h.cutoff_eq_zero _ h1.le, mul_zero]
  have hnn : ∀ {F : M → ℂ} {g : ℝ → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F → Differentiable ℝ g →
      (∀ p ∈ box ε, F (Φ p) = twistModel χ g p) → ∀ x,
        IsNonnegAt o (crossTerm ρ (turningForm F)) x := fun {F g} hF hg hFΦ x => by
    by_cases hx : x ∈ Φ '' twistCore (3 * ε / 2)
    · obtain ⟨p, hp, rfl⟩ := hx
      exact (hΦ.isNonnegAt_crossTerm_form τ.contDiff (fun _ => τ.nonneg) h hF hg hFΦ (hKb hp)
        (hρK p hp).1 (hρK p hp).2).1
    · intro b hb
      rw [show frame b = ![frame b 0, frame b 1, frame b 2] by funext i; fin_cases i <;> rfl,
        crossTerm_turningForm_apply hF, (hρ0 x hx).1, (hρ0 x hx).2]
      simp
  obtain ⟨β, hμβ, hβ⟩ := exists_isContactIsotopic_crossTerm_pos hμc hρ
    (isSmoothForm_turningForm hs') (isSmoothForm_turningForm hF) hρV (contactVolume_turningForm hs')
    (contactVolume_turningForm hF) hμ (hnn hs' (differentiable_const 0) fun q hq =>
      (hΦ.apply_eq q hq).trans (by simp [twistModel]))
    (hnn hF (h.contDiff_angle.differentiable (by simp)) fun q hq => hΦ.twist_apply χ a hq)
    (fun x => by
      by_cases hx : x ∈ Φ '' twistCore ε
      · obtain ⟨p, hp, rfl⟩ := hx
        have hp' := twistCore_subset_box hε hp
        by_cases hz : p.2 = 0 ∨ χ ‖p.2 ^ 2 - 1‖ = 0
        · exact Or.inl (hΦ.isPositiveAt_crossTerm_twist hs' h hp' hz (hμ _))
        · rw [not_or] at hz
          have hpK : p ∈ twistCore (3 * ε / 2) :=
            ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
          refine Or.inr ((hΦ.isNonnegAt_crossTerm_form τ.contDiff (fun _ => τ.nonneg) h hF
            (h.contDiff_angle.differentiable (by simp)) (fun q hq => hΦ.twist_apply χ a hq) hp'
            (hρK p hpK).1 (hρK p hpK).2).2 (τ.pos_of_mem_ball ?_) hz.1
              ((h.cutoff_nonneg _).lt_of_ne' hz.2))
          rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
          exact ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
      · exact Or.inl fun b hb => by
          rw [crossTerm_turningForm_congr hF hs' (heq x hx)]
          exact hμ x b hb)
    (fun x => by
      by_cases hx : x ∈ Φ '' twistCore ε
      · obtain ⟨p, hp, rfl⟩ := hx
        exact hΦ.isNonnegAt_crossTerm_twist hs' h (twistCore_subset_box hε hp)
      · intro b hb
        rw [crossTerm_turningForm_congr hF hs' (heq x hx), crossTerm_self,
          contactVolume_turningForm hs', mul_zero])
  have hβc : IsContactForm o β := by
    obtain ⟨-, -, A, -, hA, -, hA1⟩ := hμβ
    exact hA1 ▸ hA 1
  obtain ⟨B, ⟨hn, hB, β', hββ', hβ'⟩, hBc, hBp⟩ := exists_supportingOpenBook_of_crossTerm hβc hF hβ
    ⟨Φ (-(3 * ε / 4), 1), by
      rw [hΦ.twist_apply χ a ⟨⟨by linarith, by linarith⟩, by simp⟩, twistModel,
        h.angle_eq_zero _ (by linarith)]
      simp⟩
  exact ⟨B, ⟨hn, hB, β', FloerTheory.ContactIsotopy.isContactIsotopic_trans
    (FloerTheory.ContactIsotopy.isContactIsotopic_trans hαμ hμβ) hββ', hβ'⟩, hBc, hBp⟩

end FurtherProofs.ContactClass.HalfTwist
