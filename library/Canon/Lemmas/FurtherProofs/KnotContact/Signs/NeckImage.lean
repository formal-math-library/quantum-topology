/-
The image of translation at the neck.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CapImages

/-!
# Translation at the neck

The end of a cap annihilates the radial direction.  So the image of the constant radial section, cut
off at a radius, vanishes near the origin and near infinity.

## Main results

* `KnotContact.EndOperator.IsCap.potential_radial`: the end annihilates the radial direction.
* `KnotContact.EndOperator.IsCap.exists_invertForm_eq_zero`: the image of the section that is cut
  off, in the coordinate `-1 / z`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact.EndOperator

variable {C : EndOperator} {r : Vec} {R : ℝ}

private theorem dbarOperator_of_eventuallyEq {B : ℂ → Vec →L[ℝ] Vec} {ξ : ℂ → Vec} {a : Vec} {z : ℂ}
    (hz : z ∈ upperHalf) (h : ξ =ᶠ[𝓝 z] fun _ => a) :
    dbarOperator (Fin.elim0 : Fin 0 → ℝ) B ξ z = B z a := by
  rw [dbarOperator_congr h, dbarOperator, if_pos (puncturedHalf_elim0 ▸ hz)]
  simp

/-- The end of a cap annihilates the radial direction. -/
theorem IsCap.potential_radial (h : C.IsCap r) (hR : C.IsStatic R) {z : ℂ} (hz : z ∈ upperHalf)
    (hRz : R ≤ ‖z‖) : C.potential z r = 0 := by
  obtain ⟨⟨-, η, hη, hηt, hηr⟩, -⟩ := h.hasIndex
  have hBs : ContDiffOn ℝ ∞ C.potential upperHalf := h.isFramed.2.2.1
  have hηs : ContDiffOn ℝ ∞ η (puncturedHalf (Fin.elim0 : Fin 0 → ℝ)) := hη.2.1
  have h1 : dbarOperator (Fin.elim0 : Fin 0 → ℝ) C.potential (η - fun _ => r) ∈
      discTargetSpace (Fin.elim0 : Fin 0 → ℝ) :=
    dbarOperator_mem_of_isExpDecaying hBs (hR.isEndBounded ⟨hBs, R, fun _ _ _ => rfl⟩)
      ((puncturedHalf_elim0 ▸ hηs).sub contDiffOn_const) hηr
  rw [dbarOperator_sub hηs contDiffOn_const] at h1
  have h2 := sub_mem (show dbarOperator (Fin.elim0 : Fin 0 → ℝ) C.potential η ∈
    discTargetSpace (Fin.elim0 : Fin 0 → ℝ) from hηt) h1
  rw [sub_sub_cancel] at h2
  have h0 : 0 < ‖z‖ := hR.1.trans_le hRz
  have h3 : (starRingEnd ℂ) z • C.potential z r = 0 := by
    refine norm_le_zero_iff.1 (le_of_forall_pos_lt_add fun ε hε => ?_)
    obtain ⟨N, hN⟩ := h2.2.2.2.exists_norm_lt hε
    set t : ℝ := max 0 (N - Real.log ‖z‖)
    have h4 : Complex.exp (Complex.log z + t) = Real.exp t * z := by
      rw [Complex.exp_add, Complex.exp_log (norm_pos_iff.1 h0), mul_comm, Complex.ofReal_exp]
    have h5 := hN (Complex.log z + t) (by
      simp [endStrip, Complex.log_im, Complex.arg_nonneg_iff.2 hz, Complex.arg_le_pi]) (by
      rw [one_mul, Complex.add_re, Complex.log_re, Complex.ofReal_re]
      linarith [le_max_right 0 (N - Real.log ‖z‖)])
    have h6 : (Real.exp t * z : ℂ) ∈ upperHalf := by
      rw [upperHalf, mem_ofPred_eq, Complex.im_ofReal_mul]
      exact mul_nonneg (Real.exp_pos t).le hz
    have h7 := hR.2.2.2 z hz hRz (Real.exp t) (Real.one_le_exp (le_max_left _ _))
    rw [h4, dbarOperator_of_eventuallyEq h6 (Eventually.of_forall fun _ => rfl), map_mul,
      Complex.conj_ofReal, mul_comm, mul_smul, Complex.coe_smul] at h5
    rw [zero_add, ← h7]
    exact h5
  exact (smul_eq_zero.1 h3).resolve_left (by simpa using norm_pos_iff.1 h0)

/-- The image of translation at the neck, in the coordinate `-1 / z`, vanishes near the origin and
near infinity. -/
theorem IsCap.exists_invertForm_eq_zero (h : C.IsCap r) (hR : C.IsStatic R) :
    ∃ η > 0, ∀ z : ℂ, 1 ≤ η * ‖z‖ ∨ ‖z‖ ≤ η →
      invertForm (C.operator (neckVariation r R)) z = 0 := by
  have hR0 := hR.1
  refine ⟨min (R / 2) (4 * R)⁻¹, by positivity, fun z hz => ?_⟩
  rcases eq_or_ne z 0 with rfl | h0
  · simp [invertForm]
  refine smul_eq_zero_of_right _ ?_
  by_cases hζ : invert z ∈ upperHalf
  · have h1 : ‖invert z‖ = ‖z‖⁻¹ := by simp [invert]
    have h2 : 0 < ‖z‖ := norm_pos_iff.2 h0
    rcases hz with hz | hz
    · have h3 : ‖invert z‖ < R := by
        rw [h1]
        refine inv_lt_of_inv_lt₀ hR0 ?_
        have := hz.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) h2.le)
        rw [inv_lt_iff_one_lt_mul₀ hR0]
        linarith
      refine (dbarOperator_of_eventuallyEq hζ (a := 0) ?_).trans (map_zero _)
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h3] with w hw
      rw [neckVariation, Real.smoothTransition.zero_of_nonpos, zero_smul]
      rw [sub_nonpos, div_le_one hR0]
      exact le_of_lt hw
    · have h3 : 2 * R < ‖invert z‖ := by
        rw [h1, lt_inv_comm₀ (by positivity) h2]
        refine (hz.trans (min_le_right _ _)).trans_lt ?_
        gcongr
        linarith
      refine (dbarOperator_of_eventuallyEq hζ (a := r) ?_).trans
        (h.potential_radial hR hζ (by linarith))
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h3] with w hw
      rw [neckVariation, Real.smoothTransition.one_of_one_le, one_smul]
      rw [le_sub_iff_add_le, le_div_iff₀ hR0]
      have : 2 * R < ‖w‖ := hw
      linarith
  · exact if_neg fun h => hζ h.1

end KnotContact.EndOperator

end
