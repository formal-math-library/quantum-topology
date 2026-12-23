/-
The angle of a function after half twists has no critical points.
-/
import Canon.Lemmas.ContactOpenBook.Existence
import Canon.Lemmas.FloerApplications.Contact.PageTurn
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.TwistDeriv

/-!
# The angle after half twists

* `HalfTwist.IsBookFunction.exists_im_ne_zero`: the angle of the function of an open book is
  regular.
* `HalfTwist.IsTwistBox.exists_im_ne_zero`: half twists keep the angle regular.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass.HalfTwist

/-- The angle of `v + X κ` grows in one direction of the plane. -/
theorem im_conj_mul_add_pos {v κ F : ℂ} {c : ℝ} (hc : c ≤ 0) (hc' : -(1 / 2) < c * ‖v‖)
    (hκ : ‖κ‖ ≤ 2) (hF : F ≠ 0) :
    0 < (conj F * (Complex.I * F + (c * (conj v * (Complex.I * F)).re : ℝ) * κ)).im := by
  have h0 : 0 < ‖F‖ := norm_pos_iff.2 hF
  have h1 : |c * (conj v * (Complex.I * F)).re| ≤ -(c * ‖v‖) * ‖F‖ := by
    rw [abs_mul, abs_of_nonpos hc, ← neg_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) (neg_nonneg.2 hc)
    simp
  have h2 : |(conj F * κ).im| ≤ ‖F‖ * 2 := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left hκ h0.le
  have h3 : (conj F * (Complex.I * F + (c * (conj v * (Complex.I * F)).re : ℝ) * κ)).im =
      ‖F‖ ^ 2 + c * (conj v * (Complex.I * F)).re * (conj F * κ).im := by
    rw [mul_add, Complex.add_im, mul_left_comm, Complex.conj_mul', mul_left_comm,
      Complex.im_ofReal_mul, ← Complex.ofReal_pow, mul_comm Complex.I, Complex.im_ofReal_mul,
      Complex.I_im, mul_one]
  have h4 := (abs_mul _ _).trans_le (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1))
  rw [h3]
  nlinarith [neg_abs_le (c * (conj v * (Complex.I * F)).re * (conj F * κ).im), mul_pos h0 h0]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {m : ℕ} {o : Manifold.Orientation (𝓡 3) M} {s : M → ℂ} {Φ : ℝ × ℂ → M}
  {ε : ℝ} {χ a : ℝ → ℝ}

/-- The angle of the function of an open book is regular. -/
theorem IsBookFunction.exists_im_ne_zero [CompactSpace M] [T2Space M] {n : ℕ}
    {L : Knot.Link (𝓡 3) M n} {ρ : M → ℂ} {θ : ℝ}
    (hs : IsBookFunction L (fun x => -(Complex.exp (θ * Complex.I) * ρ x)) s)
    (hρ : Manifold3.IsSupportingOpenBook.IsOpenBook o L ρ) {x : M} (hx : s x ≠ 0) :
    ∃ v : TangentSpace (𝓡 3) x,
      (conj (s x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x v)).im ≠ 0 := by
  obtain ⟨hsm, -, T, -, hT⟩ := hρ
  obtain ⟨X, -, -, hX⟩ := FarFloer.Contact.exists_turningField hsm hT
  have hxL : x ∉ ⋃ i, range (L i) := fun h => hx ((hs.eq_zero_iff x).2 h)
  refine ⟨X x, fun h0 => ?_⟩
  have h1 := ContactOpenBook.im_conj_unit_fderiv hx
    (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x (X x))
  have hu : ∀ y ∉ ⋃ i, range (L i), s y / (‖s y‖ : ℂ) = -Complex.exp (θ * Complex.I) * ρ y :=
    fun y hy => by
      have h2 : (‖s y‖ : ℂ) ≠ 0 := by simpa using mt (hs.eq_zero_iff y).1 hy
      exact (div_eq_iff h2).2 ((hs.eq_mul y hy).trans (by ring))
  have h2 : (fun z : ℂ => z / (‖z‖ : ℂ)) ∘ s =ᶠ[𝓝 x]
      ContinuousLinearMap.mul ℝ ℂ (-Complex.exp (θ * Complex.I)) ∘ ρ := by
    filter_upwards [L.isClosed_carrier.isOpen_compl.mem_nhds hxL] with y hy using hu y hy
  have h3 := mfderiv_comp_apply x
    ((ContactOpenBook.contDiffAt_unit hx).differentiableAt (by simp)).mdifferentiableAt
    (hs.contMDiff.mdifferentiable (by simp) x) (X x)
  have h4 := mfderiv_comp_apply x
    (ContinuousLinearMap.mul ℝ ℂ (-Complex.exp (θ * Complex.I))).differentiableAt.mdifferentiableAt
    ((hsm x hxL).1.mdifferentiableAt (by simp)) (X x)
  rw [mfderiv_eq_fderiv] at h3
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h4
  have h5 := h3.symm.trans ((congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ => A (X x))
    h2.mfderiv_eq).trans (h4.trans (congrArg _ (hX x hxL))))
  have h6 : conj (-Complex.exp (θ * Complex.I) * ρ x) * (-Complex.exp (θ * Complex.I) *
      (Complex.I * ρ x)) = Complex.I := by
    have h7 := Complex.conj_mul' (-Complex.exp (θ * Complex.I) * ρ x)
    rw [norm_mul, norm_neg, Complex.norm_exp_ofReal_mul_I, (hsm x hxL).2.1, mul_one,
      Complex.ofReal_one, one_pow] at h7
    linear_combination Complex.I * h7
  rw [h0, zero_div, hu x hxL] at h1
  exact one_ne_zero ((congrArg Complex.im h6).symm.trans ((congrArg (fun y =>
    (conj (-Complex.exp (θ * Complex.I) * ρ x) * y).im) h5).symm.trans h1))

/-- **Half twists keep the angle regular.** -/
theorem IsTwistBox.exists_im_ne_zero [T2Space M] (hΦ : IsTwistBox o s Φ ε) (h : IsTwist m ε χ a)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ s) (hreg : ∀ x, s x ≠ 0 → ∃ v : TangentSpace (𝓡 3) x,
      (conj (s x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x v)).im ≠ 0) {x : M}
    (hx : twist χ a s Φ ε x ≠ 0) : ∃ v : TangentSpace (𝓡 3) x, (conj (twist χ a s Φ ε x) *
      (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (twist χ a s Φ ε) x v)).im ≠ 0 := by
  by_cases hxc : x ∈ Φ '' twistCore ε
  · obtain ⟨p, hp, rfl⟩ := hxc
    have hp' := twistCore_subset_box hΦ.pos hp
    obtain ⟨c, hc0, hc1, -, -, hχ⟩ := h.exists_hasFDerivAt_cutoff (p.2 ^ 2 - 1)
    have ha := (h.contDiff_angle.differentiable (by simp) p.1).hasDerivAt
    have ha' := h.monotone_angle.deriv_nonneg (x := p.1)
    have hd := hΦ.dC_eq (hΦ.contMDiff_twist hs h) (fun q hq => hΦ.twist_apply χ a hq) hp' hχ ha
    rw [hΦ.twist_apply χ a hp', twistModel] at hx ⊢
    set κ := 1 - Complex.exp (a p.1 * Complex.I) with hκ
    set F := p.2 ^ 2 - 1 + χ ‖p.2 ^ 2 - 1‖ * κ with hF
    have hF0 : F ≠ 0 := right_ne_zero_of_mul hx
    have key : ∀ y : ℂ, (conj (Complex.exp (p.1 * Complex.I) * F) *
        (Complex.exp (p.1 * Complex.I) * y)).im = (conj F * y).im := fun y => by
      have h1 : conj (Complex.exp (p.1 * Complex.I)) * Complex.exp (p.1 * Complex.I) = 1 := by
        rw [Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]
        simp
      rw [map_mul, mul_mul_mul_comm, h1, one_mul]
    by_cases h0 : p.2 = 0
    · refine ⟨mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ p ((1 : ℝ), (0 : ℂ)), ?_⟩
      have h1 := (congrArg (fun y => (conj (Complex.exp (p.1 * Complex.I) * F) * y).im)
        (hd ((1 : ℝ), (0 : ℂ)))).trans (key _)
      refine ne_of_eq_of_ne h1 ?_
      have h2 : χ ‖p.2 ^ 2 - 1‖ = 1 := h.cutoff_eq_one _ (by simp [h0])
      have h3 : twistVelocity (p.2 ^ 2 - 1) (2 * p.2) κ
          (-(deriv a p.1 * Complex.I * Complex.exp (a p.1 * Complex.I))) (χ ‖p.2 ^ 2 - 1‖) c
          ((1 : ℝ), (0 : ℂ)) = (1 + deriv a p.1 : ℝ) * (Complex.I * F) := by
        rw [hF, twistVelocity, h2, hκ, h0, mul_zero, mul_zero, Complex.zero_re, mul_zero]
        push_cast
        ring
      rw [h3, mul_left_comm, Complex.im_ofReal_mul, mul_left_comm, Complex.conj_mul',
        ← Complex.ofReal_pow, mul_comm Complex.I, Complex.im_ofReal_mul, Complex.I_im, mul_one]
      have := norm_pos_iff.2 hF0
      positivity
    · refine ⟨mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ p ((0 : ℝ), Complex.I * F / (2 * p.2)), ?_⟩
      have h1 := (congrArg (fun y => (conj (Complex.exp (p.1 * Complex.I) * F) * y).im)
        (hd ((0 : ℝ), Complex.I * F / (2 * p.2)))).trans (key _)
      refine ne_of_eq_of_ne h1 (ne_of_gt ?_)
      have h2 : ‖κ‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, Complex.norm_exp_ofReal_mul_I]
        norm_num
      have h3 := im_conj_mul_add_pos hc0 hc1 h2 hF0
      rwa [twistVelocity, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero h0), Complex.ofReal_zero,
        zero_mul, zero_add]
  · have h1 : twist χ a s Φ ε =ᶠ[𝓝 x] s := by
      filter_upwards [hΦ.isClosed_image_twistCore.isOpen_compl.mem_nhds hxc] with y hy
      exact hΦ.twist_of_notMem h hy
    rw [h1.mfderiv_eq, h1.self_of_nhds]
    exact hreg x (h1.self_of_nhds ▸ hx)

end FurtherProofs.ContactClass.HalfTwist
