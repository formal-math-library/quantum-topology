/-
Legendrian curves in a slab are put in general position by turning the disc.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.BandedSkeleton
import Canon.Lemmas.FurtherProofs.ContactClass.GeneralPosition.LegendrianFamily

/-!
# General position near a point of a slab

In the disc and in the bands of a page, the contact flow of the function that turns the disc makes
the critical points of the height of a Legendrian curve simple and moves them off the skeleton.

## Main results

* `ContactClass.IsLegendrianFamily.isThinAt_disc`: general position in the disc.
* `ContactClass.IsLegendrianFamily.isThinAt_strip`: general position in the bands.
-/

open Set Filter Complex Manifold3
open scoped Manifold ContDiff Topology

noncomputable section

namespace ContactClass

/-- Off the middle of a band the Liouville form is not zero on vectors along the band. -/
theorem mul_saddleProfile_sub_ne_zero {s : ℝ} (hs : s ≠ 0) (hs1 : |s| < 1) :
    5 * saddleProfile s - s ≠ 0 := fun h => by
  have h1 := sq_le_mul_saddleProfile hs1
  have h2 : s * (5 * saddleProfile s - s) = 0 := by rw [h, mul_zero]
  nlinarith [sq_pos_of_ne_zero hs]

namespace IsLegendrianFamily

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {e : (x : M) → TangentSpace (𝓡 3) x} {σ : ℝ × ℝ → M} {C κ : ℝ} {τ : M → ℝ} {ψ : M → ℂ}
  {a b : ℂ → ℝ} {t : ℝ} {S : Set M}

/-- **General position near a point.**  If the parameter moves the critical points of the first
coordinate and moves the family across a wall, then for most values of the parameter the critical
points are simple and do not lie on the wall. -/
theorem isThinAt_of_wall (hσ : IsLegendrianFamily α e σ)
    (h : IsSlabReading α C κ τ ψ a b (σ (0, t))) {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hS : ∀ᶠ x in 𝓝 (σ (0, t)), x ∈ S → g (ψ x) = 0 ∧
      ∀ w : ℂ, a (ψ x) * w.re + b (ψ x) * w.im = 0 → fderiv ℝ g (ψ x) w = 0)
    (h0 : g (ψ (σ (0, t))) = 0 →
      fderiv ℝ g (ψ (σ (0, t))) (fderiv ℝ (ψ ∘ σ) (0, t) (1, 0)) ≠ 0)
    (hT : fderiv ℝ (τ ∘ σ) (0, t) (0, 1) = 0 →
      fderiv ℝ (fun p => fderiv ℝ (τ ∘ σ) p (0, 1)) (0, t) (1, 0) ≠ 0) :
    IsThinAt {p | deriv (fun u => τ (σ (p.1, u))) p.2 = 0 ∧
      (deriv (deriv fun u => τ (σ (p.1, u))) p.2 = 0 ∨ σ p ∈ S)} (0, t) := by
  refine ((isThinAt_double_critical (hσ.contDiffAt_fst h) hT).1.union
    (hσ.isThinAt_wall h hg hS h0)).mono (Eventually.of_forall fun p hp => ?_)
  exact hp.2.imp (fun h => ⟨hp.1, h⟩) fun h => ⟨hp.1, h⟩

variable [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {f m : M → ℝ}

/-- **General position in the disc.** -/
theorem isThinAt_disc (hσ : IsLegendrianFamily α e σ)
    (h : IsSlabReading α C 2 τ ψ (fun z => -z.im) (fun z => z.re) (σ (0, t))) (hC : C ≠ 0)
    (hα : IsContactForm o α) (he : IsContactField α f m e)
    (hf : ∀ᶠ x in 𝓝 (σ (0, t)), f x = (5 - normSq (ψ x)) ^ 2)
    (h0 : ψ (σ (0, t)) ≠ 0) (h5 : normSq (ψ (σ (0, t))) < 5) {n : ℕ} (hn : n ≠ 0)
    (hS : ∀ᶠ x in 𝓝 (σ (0, t)), x ∈ S → ((ψ x) ^ n).im = 0) :
    IsThinAt {p | deriv (fun u => τ (σ (p.1, u))) p.2 = 0 ∧
      (deriv (deriv fun u => τ (σ (p.1, u))) p.2 = 0 ∨ σ p ∈ S)} (0, t) := by
  have hq : ∀ z, HasFDerivAt normSq ((2 * z.re) • reCLM + (2 * z.im) • imCLM) z := fun z => by
    refine (((reCLM.hasFDerivAt (x := z)).mul reCLM.hasFDerivAt).add
      ((imCLM.hasFDerivAt (x := z)).mul imCLM.hasFDerivAt)).congr_fderiv ?_
    ext w
    simp
    ring
  have hk : ∀ z, HasFDerivAt (fun z => (25 - normSq z ^ 2) / C)
      ((-(4 * normSq z) / C) • (z.re • reCLM + z.im • imCLM)) z := fun z => by
    refine ((((hq z).pow 2).const_sub 25).mul_const C⁻¹).congr_fderiv ?_
    ext w
    simp
    ring
  have hF : ∀ z, HasFDerivAt (fun z => (5 - normSq z) ^ 2)
      ((-(4 * (5 - normSq z))) • (z.re • reCLM + z.im • imCLM)) z := fun z => by
    refine (((hq z).const_sub 5).pow 2).congr_fderiv ?_
    ext w
    simp
    ring
  obtain ⟨hv, hm⟩ := hσ.fderiv_eq_of_hamiltonian h hα he (k := fun z => (25 - normSq z ^ 2) / C)
    (X := fun z => (-(2 * (5 - normSq z)) : ℝ) * (I * z)) hf two_ne_zero hC
    (Eventually.of_forall fun z => ⟨(hF z).differentiableAt, fun w => by
      rw [(hF z).fderiv]
      simp
      ring, by
      rw [mul_div_cancel₀ _ hC, normSq_apply]
      simp
      ring⟩) (hk _).differentiableAt
  have hg : ∀ z w : ℂ, fderiv ℝ (fun z : ℂ => (z ^ n).im) z w = (n * z ^ (n - 1) * w).im :=
    fun z w => (congrArg (fun L : ℂ →L[ℝ] ℝ => L w) (imCLM.hasFDerivAt.comp z
      ((hasDerivAt_pow n z).hasFDerivAt.restrictScalars ℝ)).fderiv).trans (by simp [mul_comm])
  have hw : ∀ {z w : ℂ}, z ≠ 0 → -z.im * w.re + z.re * w.im = 0 → ∃ r : ℝ, w = r * z :=
    fun {z w} hz hw => by
      have h1 : normSq z ≠ 0 := (normSq_pos.2 hz).ne'
      refine ⟨(z.re * w.re + z.im * w.im) / normSq z, Complex.ext ?_ ?_⟩
      · rw [re_ofReal_mul]
        field_simp
        rw [normSq_apply]
        linear_combination -z.im * hw
      · rw [im_ofReal_mul]
        field_simp
        rw [normSq_apply]
        linear_combination z.re * hw
  refine hσ.isThinAt_of_wall h (g := fun z => (z ^ n).im) (imCLM.contDiff.comp (contDiff_id.pow n))
    ?_ (fun h1 => ?_) fun h1 h2 => ?_
  · filter_upwards [hS, h.contMDiffAt_snd.self_of_nhds.continuousAt.eventually_ne h0]
      with x hx hx0 hxS
    refine ⟨hx hxS, fun w h1 => ?_⟩
    obtain ⟨r, rfl⟩ := hw hx0 h1
    rw [hg, ← mul_left_comm, mul_assoc, pow_sub_one_mul hn, im_ofReal_mul, ← ofReal_natCast,
      im_ofReal_mul, hx hxS, mul_zero, mul_zero]
  · rw [hg, hv, mul_left_comm, im_ofReal_mul, mul_left_comm, mul_assoc, pow_sub_one_mul hn]
    simp only [mul_im, I_re, I_im, natCast_re, natCast_im, zero_mul, one_mul, zero_add, add_zero,
      mul_re, sub_zero]
    refine mul_ne_zero (by linarith) (mul_ne_zero (Nat.cast_ne_zero.2 hn) fun h2 => ?_)
    exact pow_ne_zero n h0 (Complex.ext h2 h1)
  · have h3 := (hσ.eventually_eq_zero h).self_of_nhds
    rw [h1, mul_zero, zero_add] at h3
    obtain ⟨r, hr⟩ := hw h0 h3
    have hr0 : r ≠ 0 := fun h4 => hσ.fderiv_snd_ne_zero h hα (hr.trans (by rw [h4]; simp))
    have hq0 := (normSq_pos.2 h0).ne'
    refine mul_ne_zero (div_ne_zero (neg_ne_zero.2 (mul_ne_zero four_ne_zero hq0)) hC)
      (mul_ne_zero hr0 hq0) (Eq.trans ?_ h2)
    rw [hm, (hk _).fderiv, hr]
    change _ = _ * (_ * (r * ψ (σ (0, t)) : ℂ).re + _ * (r * ψ (σ (0, t)) : ℂ).im)
    rw [re_ofReal_mul, im_ofReal_mul, normSq_apply]
    ring

/-- **General position in the bands.** -/
theorem isThinAt_strip (hσ : IsLegendrianFamily α e σ)
    (h : IsSlabReading α C 1 τ ψ (fun z => 5 * saddleProfile z.im - z.im)
      (fun z => 5 * deriv saddleProfile z.im * z.re) (σ (0, t))) (hC : C ≠ 0)
    (hα : IsContactForm o α) (he : IsContactField α f m e)
    (hf : ∀ᶠ x in 𝓝 (σ (0, t)), f x = (ψ x).im ^ 2) (h0 : (ψ (σ (0, t))).im ≠ 0)
    (h1 : |(ψ (σ (0, t))).im| < 1) (hS : ∀ᶠ x in 𝓝 (σ (0, t)), x ∈ S → (ψ x).re = 0) :
    IsThinAt {p | deriv (fun u => τ (σ (p.1, u))) p.2 = 0 ∧
      (deriv (deriv fun u => τ (σ (p.1, u))) p.2 = 0 ∨ σ p ∈ S)} (0, t) := by
  have hF : ∀ z : ℂ, HasFDerivAt (fun z : ℂ => z.im ^ 2) ((2 * z.im) • imCLM) z := fun z => by
    refine ((imCLM.hasFDerivAt (x := z)).pow 2).congr_fderiv ?_
    ext w
    simp
  have hk : ∀ z : ℂ, HasFDerivAt (fun z : ℂ => (10 * z.im * saddleProfile z.im - z.im ^ 2) / C)
      (((10 * saddleProfile z.im + 10 * z.im * deriv saddleProfile z.im - 2 * z.im) / C) •
        imCLM) z := fun z => by
      refine (((((hasDerivAt_id z.im).const_mul 10).mul
        (contDiff_saddleProfile.differentiable (by simp) z.im).hasDerivAt).sub
        (hasDerivAt_pow 2 z.im)).div_const C |>.comp_hasFDerivAt z
          (imCLM.hasFDerivAt (x := z))).congr_fderiv ?_
      ext w
      simp
  obtain ⟨hv, hm⟩ := hσ.fderiv_eq_of_hamiltonian h hα he
    (k := fun z : ℂ => (10 * z.im * saddleProfile z.im - z.im ^ 2) / C)
    (X := fun z => (-(2 * z.im) : ℝ)) hf one_ne_zero hC
    (Eventually.of_forall fun z => ⟨(hF z).differentiableAt, fun w => by
      rw [(hF z).fderiv]
      simp, by
      rw [mul_div_cancel₀ _ hC]
      simp
      ring⟩) (hk _).differentiableAt
  refine hσ.isThinAt_of_wall h (g := fun z => z.re) reCLM.contDiff ?_ (fun _ => ?_) fun h2 h3 => ?_
  · have hc := h.contMDiffAt_snd.self_of_nhds.continuousAt
    filter_upwards [hS, hc.eventually (continuous_im.continuousAt.eventually_ne h0),
      hc.eventually ((isOpen_lt continuous_im.abs continuous_const).mem_nhds h1)]
      with x hx hx0 hx1 hxS
    refine ⟨hx hxS, fun w hw => ?_⟩
    rw [hx hxS, mul_zero, zero_mul, add_zero] at hw
    exact (congrArg (fun L : ℂ →L[ℝ] ℝ => L w) reCLM.fderiv).trans
      ((mul_eq_zero.1 hw).resolve_left (mul_saddleProfile_sub_ne_zero hx0 hx1))
  · rw [hv]
    refine (congrArg (fun L : ℂ →L[ℝ] ℝ => L _) reCLM.fderiv).trans_ne ?_
    simpa using h0
  · have h4 := (hσ.eventually_eq_zero h).self_of_nhds
    rw [h2, mul_zero, zero_add] at h4
    rw [hm, (hk _).fderiv] at h3
    rcases mul_eq_zero.1 h3 with h3 | h3
    · rw [div_eq_zero_iff, or_iff_left hC] at h3
      have h5 := sq_le_mul_saddleProfile h1
      have h6 := mul_nonneg (sq_nonneg (ψ (σ (0, t))).im)
        (deriv_saddleProfile_nonneg (ψ (σ (0, t))).im)
      have h7 := sq_pos_of_ne_zero h0
      have h8 := congrArg ((ψ (σ (0, t))).im * ·) h3
      simp only [mul_zero] at h8
      nlinarith
    · replace h3 : (fderiv ℝ (ψ ∘ σ) (0, t) (0, 1)).im = 0 := h3
      rw [h3, mul_zero, add_zero] at h4
      exact hσ.fderiv_snd_ne_zero h hα
        (Complex.ext ((mul_eq_zero.1 h4).resolve_left (mul_saddleProfile_sub_ne_zero h0 h1)) h3)

end IsLegendrianFamily

end ContactClass
