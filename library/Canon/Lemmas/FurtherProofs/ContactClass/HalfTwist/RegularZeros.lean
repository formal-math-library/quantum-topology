/-
The zeros of a complex function after half twists are regular.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Zeros

/-!
# The zeros after half twists are regular

* `HalfTwist.IsTwistBox.surjective_mfderiv_twist`: half twists keep the zeros of a function regular.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass.HalfTwist

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {m : ℕ} {o : Manifold.Orientation (𝓡 3) M} {s : M → ℂ} {Φ : ℝ × ℂ → M}
  {ε : ℝ} {χ a : ℝ → ℝ}

/-- **Half twists keep the zeros regular.** -/
theorem IsTwistBox.surjective_mfderiv_twist [T2Space M] (hΦ : IsTwistBox o s Φ ε)
    (h : IsTwist m ε χ a) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ s)
    (hreg : ∀ x, s x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x)) {x : M}
    (hx : twist χ a s Φ ε x = 0) : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (twist χ a s Φ ε) x) := by
  by_cases hxc : x ∈ Φ '' twistCore ε
  · obtain ⟨p, hp, rfl⟩ := hxc
    have hp' := twistCore_subset_box hΦ.pos hp
    rw [hΦ.twist_apply χ a hp', h.twistModel_eq_zero_iff] at hx
    have h0 : p.2 ≠ 0 := fun h0 => by
      rw [h0, zero_pow two_ne_zero] at hx
      exact Complex.exp_ne_zero _ hx.symm
    intro (y : ℂ)
    -- the derivative along the plane
    let w : ℂ := y / (Complex.exp (p.1 * Complex.I) * (2 * p.2))
    have hd := (hΦ.contMDiff_twist hs h).mdifferentiable (by simp) (Φ p)
    have hd' := (hΦ.isLocalDiffeomorphAt p hp').contMDiffAt.mdifferentiableAt (by simp)
    refine ⟨mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ p ((0 : ℝ), w), ?_⟩
    have h1 : HasDerivAt (fun r : ℝ => p.2 + r * w) w 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const w).const_add p.2
    have h2 : HasDerivAt (fun r : ℝ => (p.1, p.2 + r * w)) ((0 : ℝ), w) 0 :=
      (hasDerivAt_const (0 : ℝ) p.1).prodMk h1
    have h3 := (mdifferentiableAt_iff_differentiableAt.1
      (hd.comp p hd')).hasFDerivAt.comp_hasDerivAt_of_eq 0 h2 (by simp)
    have h4 := mfderiv_comp_apply p hd hd' ((0 : ℝ), w)
    rw [mfderiv_eq_fderiv] at h4
    refine h4.symm.trans (h3.unique ?_)
    have h5 : HasDerivAt (fun r : ℝ => Complex.exp (p.1 * Complex.I) *
        ((p.2 + r * w) ^ 2 - Complex.exp (a p.1 * Complex.I))) y 0 := by
      refine (((h1.pow 2).sub_const _).const_mul _).congr_deriv ?_
      have := Complex.exp_ne_zero (p.1 * Complex.I)
      simp only [Complex.ofReal_zero, zero_mul, add_zero, w]
      field_simp
      norm_num
      ring
    refine h5.congr_of_eventuallyEq ?_
    have h6 : ‖p.2 ^ 2 - 1‖ < 5 := by
      rw [hx]
      refine (norm_sub_le _ _).trans_lt ?_
      rw [Complex.norm_exp_ofReal_mul_I, norm_one]
      norm_num
    have h7 : ∀ᶠ r : ℝ in 𝓝 0, ‖(p.2 + r * w) ^ 2 - 1‖ < 5 :=
      (Continuous.tendsto (by fun_prop) (0 : ℝ)).eventually_lt_const (by simpa using h6)
    filter_upwards [h2.continuousAt.eventually ((isOpen_box ε).mem_nhds (by simpa using hp')), h7]
      with r hr hr'
    exact (hΦ.twist_apply χ a hr).trans (h.twistModel_eq (p := (p.1, p.2 + r * w)) hr'.le)
  · have h1 : twist χ a s Φ ε =ᶠ[𝓝 x] s := by
      filter_upwards [hΦ.isClosed_image_twistCore.isOpen_compl.mem_nhds hxc] with y hy
      exact hΦ.twist_of_notMem h hy
    rw [h1.mfderiv_eq]
    exact hreg x (h1.self_of_nhds ▸ hx)

end FurtherProofs.ContactClass.HalfTwist
