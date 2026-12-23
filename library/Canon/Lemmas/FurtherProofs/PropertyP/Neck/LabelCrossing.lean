/-
The common negative point of the two maps of a double torus to the circle.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.TorusLabels
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.CrossedPair

/-!
# The common negative point of the maps of a double torus

The two maps of a double torus to the circle which belong to the lower torus are both `-1` at the
centre of the lower torus only.

## Main result

* `FurtherProofs.PropertyP.IsTorusLabel.isCrossedPair`
-/

open scoped ContDiff Manifold Topology
open Set Function Real

noncomputable section

namespace FurtherProofs.PropertyP

theorem turns_half : turns (1 / 2) = 1 / 2 := by
  rw [turns_eq (q := 1) (by norm_num) (by norm_num),
    show (4 * (1 / 2) + 3 / 2 - 2 * ((1 : ℤ) : ℝ) - 1 : ℝ) = 1 / 2 by norm_num,
    smoothTransition_half]
  norm_num

/-- A turn is a half integer at the half integers only. -/
theorem exp_turns_eq_neg_one_iff {y : ℝ} :
    Circle.exp (2 * π * turns y) = -1 ↔ ∃ n : ℤ, y = 1 / 2 + n := by
  have h1 : Circle.exp (2 * π * (1 / 2)) = -1 := by
    rw [show 2 * π * (1 / 2) = π by ring]
    exact Circle.ext (by simp)
  rw [← h1, Circle.exp_eq_exp]
  constructor
  · rintro ⟨m, hm⟩
    have h2 : turns y = 1 / 2 + m := by
      have h3 : 2 * π * turns y = 2 * π * (1 / 2 + m) := by
        rw [hm]
        ring
      exact mul_left_cancel₀ (by positivity) h3
    have h3 : turns (y - round y) = 1 / 2 + (m - round y : ℤ) := by
      have h4 := turns_add_int (y - round y) (round y)
      rw [sub_add_cancel, h2] at h4
      push_cast
      linarith
    rcases (abs_sub_round y).lt_or_eq with h4 | h4
    · have h5 := abs_turns_lt h4
      rw [h3, abs_lt] at h5
      have h6 : -1 < m - round y := by
        exact_mod_cast (by linarith [h5.1] : (-1 : ℝ) < (m - round y : ℤ))
      have h7 : m - round y < 0 := by
        exact_mod_cast (by linarith [h5.2] : ((m - round y : ℤ) : ℝ) < 0)
      omega
    · rcases (abs_eq (by norm_num)).1 h4 with h5 | h5
      · exact ⟨round y, by linarith⟩
      · exact ⟨round y - 1, by push_cast; linarith⟩
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    rw [turns_add_int, turns_half]
    ring

/-- The centre is a regular point of a turn. -/
theorem exists_hasDerivAt_turns_half : ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt turns d (1 / 2) := by
  have h1 := (hasDerivAt_stair (fun q => ((q / 2 : ℤ) : ℝ)) (q := 1) (τ := 4 * (1 / 2) + 3 / 2)
    (by norm_num) (by norm_num)).comp (1 / 2)
      (((hasDerivAt_id (1 / 2 : ℝ)).const_mul 4).add_const (3 / 2))
  refine ⟨_, ?_, h1⟩
  have h2 := deriv_smoothTransition_pos (t := 4 * (1 / 2) + 3 / 2 - 2 * ((1 : ℤ) : ℝ) - 1)
    (by norm_num) (by norm_num)
  refine mul_ne_zero (mul_ne_zero (by norm_num) h2.ne') (by norm_num)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {R : Type*} [TopologicalSpace R] [ChartedSpace H R]
  {up low : ℂ → R} {α : Fin 2 → R → Circle}

/-- **The maps of the lower torus** are both `-1` at its centre only. -/
theorem IsTorusLabel.isCrossedPair (hα : IsTorusLabel I up low α) (h : IsDoubleTorus I up low) :
    IsCrossedPair I (fun x => (α 0 x : ℂ)) fun x => (α 1 x : ℂ) := by
  have := Fact.mk Complex.finrank_real_complex
  have hs : ∀ i, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => (α i x : ℂ) := fun i =>
    contMDiff_coe_sphere.comp (hα.contMDiff i)
  have hneg : ∀ i x, (α i x : ℂ) = -1 ↔ α i x = -1 := fun i x => by
    rw [← Circle.coe_inj]
    rfl
  have hl := h.isHoledTorus_low
  have hz₀ : (⟨1 / 2, 1 / 2⟩ : ℂ) ∈ holedPlane := fun m n =>
    Or.inl (lt_abs_sub_intCast (by norm_num) m)
  refine ⟨hs 0, fun x => (α 0 x).norm_coe, hs 1, fun x => (α 1 x).norm_coe, low ⟨1 / 2, 1 / 2⟩,
    fun x => ⟨fun ⟨h0, h1⟩ => ?_, ?_⟩, ?_⟩
  · rw [hneg] at h0 h1
    obtain ⟨z, hz, rfl⟩ : ∃ z ∈ holedPlane, low z = x := by
      obtain ⟨z, hz, rfl | rfl⟩ := h.exists_eq x
      · rcases mem_widePlane_or hz with hz' | ⟨w, hw, m, n, rfl⟩
        · rw [hα.apply_up 0 z hz'] at h0
          exact absurd (congrArg ((↑) : Circle → ℂ) h0) (by norm_num)
        · exact ⟨ringInversion w, gluingRing_subset_holedPlane (ringInversion_mem hw), by
            rw [h.isHoledTorus_up.add_eq (gluingRing_subset_holedPlane hw), h.up_eq hw]⟩
      · exact ⟨z, hz, rfl⟩
    rw [hα.apply_low 0 z hz, exp_turns_eq_neg_one_iff] at h0
    rw [hα.apply_low 1 z hz, exp_turns_eq_neg_one_iff] at h1
    obtain ⟨m, hm⟩ := h0
    obtain ⟨n, hn⟩ := h1
    rw [← hl.add_eq hz₀ m n]
    exact congrArg low (Complex.ext hm hn)
  · rintro rfl
    rw [hneg, hneg, hα.apply_low 0 _ hz₀, hα.apply_low 1 _ hz₀, exp_turns_eq_neg_one_iff,
      exp_turns_eq_neg_one_iff]
    exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  · set F : R → ℝ × ℝ := fun x => ((α 0 x : ℂ).im, (α 1 x : ℂ).im)
    have hF : ContMDiff I 𝓘(ℝ, ℝ × ℝ) ∞ F :=
      (Complex.imCLM.contDiff.comp_contMDiff (hs 0)).prodMk_space
        (Complex.imCLM.contDiff.comp_contMDiff (hs 1))
    obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_turns_half
    have h1 : HasDerivAt (fun y => sin (2 * π * turns y)) (-(2 * π * d)) (1 / 2) := by
      have h2 := (hd'.const_mul (2 * π)).sin
      rwa [turns_half, show 2 * π * (1 / 2) = π by ring, cos_pi, neg_one_mul] at h2
    have hre := h1.comp_hasFDerivAt (⟨1 / 2, 1 / 2⟩ : ℂ) Complex.reCLM.hasFDerivAt
    have him := h1.comp_hasFDerivAt (⟨1 / 2, 1 / 2⟩ : ℂ) Complex.imCLM.hasFDerivAt
    have h2 : HasFDerivAt (fun z : ℂ => (sin (2 * π * turns z.re), sin (2 * π * turns z.im)))
        (((-(2 * π * d)) • Complex.reCLM).prod ((-(2 * π * d)) • Complex.imCLM)) ⟨1 / 2, 1 / 2⟩ :=
      hre.prodMk him
    have h3 : (F ∘ low) =ᶠ[𝓝 ⟨1 / 2, 1 / 2⟩]
        fun z : ℂ => (sin (2 * π * turns z.re), sin (2 * π * turns z.im)) := by
      filter_upwards [isOpen_holedPlane.mem_nhds hz₀] with z hz
      simp only [F, comp_apply, hα.apply_low _ z hz, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      rfl
    have h4 := mfderiv_comp (⟨1 / 2, 1 / 2⟩ : ℂ) (hF.mdifferentiableAt (by simp))
      ((hl.isLocalDiffeomorphAt _ hz₀).contMDiffAt.mdifferentiableAt (by simp))
    rw [h3.mfderiv_eq, mfderiv_eq_fderiv, h2.fderiv] at h4
    refine Surjective.of_comp (g := mfderiv 𝓘(ℝ, ℂ) I low ⟨1 / 2, 1 / 2⟩) fun b => ?_
    have h5 : -(2 * π * d) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (by positivity) hd)
    refine ⟨(⟨b.1 / -(2 * π * d), b.2 / -(2 * π * d)⟩ : ℂ), (DFunLike.congr_fun h4 _).symm.trans
      (Prod.ext ?_ ?_)⟩
    exacts [mul_div_cancel₀ _ h5, mul_div_cancel₀ _ h5]

end FurtherProofs.PropertyP
