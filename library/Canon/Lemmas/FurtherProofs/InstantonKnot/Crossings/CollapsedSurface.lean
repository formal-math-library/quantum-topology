/-
The surface of a marked 3-manifold has a dual that is constant on a compact set off the surface.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Moves

/-!
# Duals of a surface that are constant far from it

The map to the circle that is dual to the surface of a marked 3-manifold is composed with a smooth
map of the circle that is the identity near 1 and has the value -1 off a small arc.

## Main results

* `InstantonKnot.exists_collapse`: the map of the circle.
* `InstantonKnot.Marked.exists_collapsedSurface`: a dual with the value -1 on a compact set.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set

namespace FurtherProofs.InstantonKnot

/-- A smooth map of the circle that is the identity near 1 and has the value -1 left of a vertical
line. -/
theorem exists_collapse {m : ℝ} (hm : m < 1) :
    ∃ G : ℂ → ℂ, (∀ᶠ z in 𝓝 1, ‖z‖ = 1 → G z = z) ∧ ∀ z : ℂ, ‖z‖ = 1 →
      ContDiffAt ℝ ∞ G z ∧ ‖G z‖ = 1 ∧ (G z = 1 → z = 1) ∧ (z.re ≤ m → G z = -1) ∧
        G z * conj z ∈ Complex.slitPlane := by
  let t : ℂ → ℝ := fun z => Real.smoothTransition (((1 + m) / 2 - z.re) / ((1 - m) / 2))
  let q : ℂ → ℂ := fun z => (1 - t z) • z - t z
  have hb : 0 < (1 - m) / 2 := by linarith
  have ht : ContDiff ℝ ∞ t := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub Complex.reCLM.contDiff).div_const _)
  have hq : ContDiff ℝ ∞ q := ((contDiff_const.sub ht).smul contDiff_id).sub
    (Complex.ofRealCLM.contDiff.comp ht)
  have ht0 {z : ℂ} (hz : (1 + m) / 2 ≤ z.re) : t z = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le)
  have ht1 {z : ℂ} (hz : z.re ≤ m) : t z = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hb).2 (by linarith))
  refine ⟨fun z => ‖q z‖⁻¹ • q z, ?_, fun z hz => ?_⟩
  · filter_upwards [Complex.continuous_re.continuousAt.eventually_const_lt
      (show (1 + m) / 2 < (1 : ℂ).re by simp; linarith)] with z hz h1
    simp [q, ht0 hz.le, h1]
  have h1 : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  have hre : (q z).re = (1 - t z) * z.re - t z := by simp [q]
  have him : (q z).im = (1 - t z) * z.im := by simp [q]
  have h2 : z.im = 0 → z ≠ 1 → z.re = -1 := fun h3 h4 => by
    rw [h3, mul_zero, add_zero, mul_self_eq_one_iff] at h1
    exact h1.resolve_left fun h5 => h4 (Complex.ext h5 h3)
  have h3 : z = 1 → t z = 0 := fun h4 => ht0 (by rw [h4, Complex.one_re]; linarith)
  have h4 : q z * conj z ∈ Complex.slitPlane := by
    have h5 : (q z * conj z).re = 1 - t z - t z * z.re := by
      rw [Complex.mul_re, hre, him, Complex.conj_re, Complex.conj_im]
      linear_combination (1 - t z) * h1
    have h6 : (q z * conj z).im = t z * z.im := by
      rw [Complex.mul_im, hre, him, Complex.conj_re, Complex.conj_im]
      ring
    rw [Complex.mem_slitPlane_iff, h5, h6, or_iff_not_imp_right, not_not, mul_eq_zero]
    rintro (h7 | h7)
    · simp [h7]
    · by_cases h8 : z = 1
      · simp [h3 h8]
      · simp [h2 h7 h8]
  have h5 : q z ≠ 0 := left_ne_zero_of_mul (Complex.slitPlane_ne_zero h4)
  have h6 : 0 < ‖q z‖⁻¹ := inv_pos.2 (norm_pos_iff.2 h5)
  refine ⟨?_, ?_, fun h7 => ?_, fun h7 => ?_, ?_⟩
  · exact ((hq.contDiffAt.norm ℝ h5).inv (norm_ne_zero_iff.2 h5)).smul hq.contDiffAt
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h5)]
  · by_contra h8
    have h9 : ‖q z‖⁻¹ * (q z).re = 1 := (Complex.smul_re _ _).symm.trans (congrArg Complex.re h7)
    have h10 : ‖q z‖⁻¹ * (q z).im = 0 := (Complex.smul_im _ _).symm.trans (congrArg Complex.im h7)
    have h11 : 0 < (q z).re := pos_of_mul_pos_right (h9 ▸ one_pos) h6.le
    rw [him, mul_eq_zero_iff_left h6.ne', mul_eq_zero] at h10
    obtain h10 | h10 := h10
    · rw [hre, h10] at h11
      linarith
    · rw [hre, h2 h10 h8] at h11
      linarith
  · simp [q, ht1 h7]
  · rw [smul_mul_assoc]
    rw [Complex.mem_slitPlane_iff] at h4 ⊢
    rw [Complex.smul_re, Complex.smul_im]
    exact h4.imp (mul_pos h6) (mul_ne_zero h6.ne')

/-- **The dual of the surface may be made constant** on a compact set off the surface. -/
theorem Marked.exists_collapsedSurface (A : Marked) {S : Set A.Y} (hS : IsCompact S)
    (h : ∀ y ∈ S, A.surface y ≠ 1) :
    ∃ θ : A.Y → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ ∧ (∀ y, ‖θ y‖ = 1) ∧ (∀ y ∈ S, θ y = -1) ∧
      (∀ y, θ y = 1 ↔ A.surface y = 1) ∧ (∀ y, A.surface y = 1 → θ =ᶠ[𝓝 y] A.surface) ∧
        SameClassOn univ A.surface θ := by
  have hf := A.contMDiff_surface.continuous
  obtain ⟨m, hm, hSm⟩ : ∃ m < (1 : ℝ), ∀ y ∈ S, (A.surface y).re ≤ m := by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, one_pos, by simp⟩
    obtain ⟨y, hy, hmax⟩ := hS.exists_isMaxOn hne (Complex.continuous_re.comp hf).continuousOn
    refine ⟨_, lt_of_le_of_ne ((Complex.re_le_norm _).trans_eq (A.norm_surface y)) fun h1 => ?_,
      hmax⟩
    have h2 := Complex.nonneg_iff.1 (Complex.re_eq_norm.1 (h1.trans (A.norm_surface y).symm))
    exact h y hy (Complex.ext h1 h2.2.symm)
  obtain ⟨G, h1, h2⟩ := exists_collapse hm
  have h3 : ∀ y, A.surface y = 1 → G ∘ A.surface =ᶠ[𝓝 y] A.surface := fun y hy => by
    filter_upwards [hf.continuousAt.eventually (hy ▸ h1)] with z hz using hz (A.norm_surface z)
  choose h4 h5 h6 h7 h8 using fun y => h2 _ (A.norm_surface y)
  refine ⟨G ∘ A.surface, fun y => (h4 y).contMDiffAt.comp y A.contMDiff_surface.contMDiffAt, h5,
    fun y hy => h7 y (hSm y hy), fun y => ⟨h6 y, fun h9 => (h3 y h9).self_of_nhds.trans h9⟩, h3,
    fun y => Complex.arg (G (A.surface y) * conj (A.surface y)), ?_, fun y _ => ?_⟩
  · have h9 : Continuous fun y => G (A.surface y) * conj (A.surface y) :=
      (continuous_iff_continuousAt.2 fun y => (h4 y).continuousAt.comp hf.continuousAt).mul
        (Complex.continuous_conj.comp hf)
    exact (continuous_iff_continuousAt.2 fun y => ContinuousAt.comp
      (f := fun y => G (A.surface y) * conj (A.surface y)) (Complex.continuousAt_arg (h8 y))
        h9.continuousAt).continuousOn
  · have h9 := Complex.norm_mul_exp_arg_mul_I (G (A.surface y) * conj (A.surface y))
    rw [norm_mul, RCLike.norm_conj, h5, A.norm_surface, mul_one, Complex.ofReal_one, one_mul] at h9
    rw [h9, mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, A.norm_surface]
    simp

end FurtherProofs.InstantonKnot
