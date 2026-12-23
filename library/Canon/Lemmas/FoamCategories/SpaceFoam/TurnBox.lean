/-
Turned boxes are turned upright by a motion of the plane.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.BraidBox
import Canon.Lemmas.FoamCategories.SpaceFoam.Motion
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Spiral

/-!
# Turning a box upright

A motion of the plane turns a disk about its centre and moves nothing far away. A foam which is a
braid in a turned box is a braid in an upright box when it is seen through such a motion.

## Main results

* `FoamCat.SpaceFoam.exists_isPlaneMotion_turn`: the motion.
* `FoamCat.SpaceFoam.IsBraidedOn.comp_turn`: the foam seen through it.
* `FoamCat.SpaceFoam.IsLocalMove.exists_upright`: every local move becomes one in an upright box.
-/

open Set Metric Filter Topology
open scoped ContDiff

noncomputable section

namespace FoamCat.SpaceFoam

variable {ι : Type} {κ : ι → ℕ × ℕ × ℕ} {F F' : SpaceFoam ι} {φ : ℂ ≃ₜ ℂ} {p c : ℂ} {a b s r : ℝ}

/-- A motion of the plane turns the disk of radius `s` about `p`. -/
theorem exists_isPlaneMotion_turn (hc : ‖c‖ = 1) (hs : 0 ≤ s) (hsr : s < r)
    (hr : ∀ z ∈ closedBall p r, |z.re| < 1 ∧ |z.im| < 1) :
    ∃ φ, IsPlaneMotion φ ∧ ∀ z, ‖z - p‖ ≤ s → φ z = p + c * (z - p) := by
  have hd : 0 < r ^ 2 - s ^ 2 := by nlinarith
  have harg : Complex.exp (c.arg * Complex.I) = c := by
    simpa [hc] using Complex.norm_mul_exp_arg_mul_I c
  obtain ⟨φ, hφ, hφz⟩ := FurtherNotions.PlanarIsotopy.exists_isOrientedDiffeo_planeTwist p
    (f := fun q => c.arg * Real.smoothTransition ((r ^ 2 - q) / (r ^ 2 - s ^ 2)))
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub contDiff_id).div_const _)))
  obtain ⟨z₀, hz₀, hmax⟩ := (isCompact_closedBall p r).exists_isMaxOn
    ⟨p, mem_closedBall_self (hs.trans hsr.le)⟩
    (f := fun z : ℂ => max |z.re| |z.im|) (by fun_prop)
  have h1 : max |z₀.re| |z₀.im| < 1 := max_lt (hr z₀ hz₀).1 (hr z₀ hz₀).2
  refine ⟨φ, ⟨FurtherNotions.PlanarIsotopy.isOrientedDiffeo_iff.1 hφ,
    (max |z₀.re| |z₀.im| + 1) / 2, by linarith, fun z hz => ?_⟩, fun z hz => ?_⟩
  · have hz' : r < ‖z - p‖ := by
      by_contra h
      have h2 : max |z.re| |z.im| ≤ max |z₀.re| |z₀.im| :=
        hmax (mem_closedBall_iff_norm.2 (not_lt.1 h))
      have h3 := le_max_left |z.re| |z.im|
      have h4 := le_max_right |z.re| |z.im|
      rcases hz with hz | hz <;> linarith
    rw [hφz, ShortProofs.TuraevViroExtended.planeTwist_of_eq_zero]
    rw [Real.smoothTransition.zero_of_nonpos, mul_zero]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hd.le
  · rw [hφz, ShortProofs.TuraevViroExtended.planeTwist_of_eq (θ := c.arg), harg]
    rw [Real.smoothTransition.one_of_one_le, mul_one]
    rw [one_le_div hd]
    nlinarith [norm_nonneg (z - p)]

/-- The points of a box lie in the disk about its centre. -/
theorem norm_sub_lt_of_mem_box {z : ℂ} (hs : 0 ≤ s) (hab : a ^ 2 + b ^ 2 < s ^ 2)
    (hz : z ∈ box p 1 a b) : ‖z - p‖ < s := by
  obtain ⟨h1, h2⟩ := hz
  rw [div_one] at h1 h2
  refine lt_of_pow_lt_pow_left₀ 2 hs (lt_of_le_of_lt ?_ hab)
  rw [Complex.sq_norm, Complex.normSq_apply, ← pow_two, ← pow_two]
  exact add_le_add (sq_le_sq' (by linarith [(abs_le.1 h1).1]) (abs_le.1 h1).2)
    (sq_le_sq' (by linarith [(abs_le.1 h2).1]) (abs_le.1 h2).2)

/-- A turn carries the upright box to the turned box. -/
theorem apply_mem_box_iff (hc : c ≠ 0) (hs : 0 ≤ s) (hab : a ^ 2 + b ^ 2 < s ^ 2)
    (hφ : ∀ z, ‖z - p‖ ≤ s → φ z = p + c * (z - p)) {z : ℂ} :
    φ z ∈ box p c a b ↔ z ∈ box p 1 a b := by
  have key : ∀ z ∈ box p 1 a b, φ z = p + c * (z - p) := fun z hz =>
    hφ z (norm_sub_lt_of_mem_box hs hab hz).le
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨w, hw⟩ := exists_add_mul_eq (p := p) (z := φ z) hc
    rw [hw, add_mul_mem_box hc] at h
    have h1 : p + w ∈ box p 1 a b := by
      rw [← one_mul w, add_mul_mem_box one_ne_zero]
      exact h
    rwa [φ.injective (hw.trans (by rw [key _ h1, add_sub_cancel_left]) : φ z = φ (p + w))]
  · rw [key z h, add_mul_mem_box hc]
    simpa [box] using h

/-- **A foam seen through a turn** is a braid in the upright box if it is one in the turned box. -/
theorem IsBraidedOn.comp_turn {A : Finset ℕ} (h : IsBraidedOn κ F A p c a b)
    (hF : ∀ k, ContDiff ℝ ∞ (F.gap k)) (hm : IsPlaneMotion φ) (hc : c ≠ 0) (hs : 0 ≤ s)
    (hab : a ^ 2 + b ^ 2 < s ^ 2) (hφ : ∀ z, ‖z - p‖ ≤ s → φ z = p + c * (z - p)) :
    IsBraidedOn κ (F.comp φ) A p 1 a b := by
  have hmem : ∀ z, φ z ∈ box p c a b ↔ z ∈ box p 1 a b := fun z =>
    apply_mem_box_iff hc hs hab hφ
  have hp : φ p = p := by simpa using hφ p (by simpa using hs)
  have hz : ∀ z ∈ box p 1 a b, (φ z - p) / c = (z - p) / 1 := fun z hz => by
    rw [hφ z (norm_sub_lt_of_mem_box hs hab hz).le, add_sub_cancel_left, mul_div_cancel_left₀ _ hc,
      div_one]
  refine ⟨fun k hk z hz h0 => ?_, fun k hk z hz' h0 => ?_, fun k hk z hz' => ?_,
    fun k hk l hl hkl => ?_, fun k hk l hl m hm hkl hlm => ?_, fun i hi => ?_⟩
  · refine h.seam k hk (φ z) ((hmem z).2 hz) ?_
    have h1 : HasFDerivAt φ (c • ContinuousLinearMap.id ℝ ℂ) z := by
      refine HasFDerivAt.congr_of_eventuallyEq
        ((((hasFDerivAt_id z).sub_const p).const_mul c).const_add p) ?_
      filter_upwards [isOpen_ball.mem_nhds
        (mem_ball_iff_norm.2 (norm_sub_lt_of_mem_box hs hab hz))] with w hw
      exact hφ w (mem_ball_iff_norm.1 hw).le
    have h2 := DFunLike.congr_fun (fderiv_comp_motion hm (hF k) z) 1
    rw [h1.fderiv] at h2
    simpa using h2.symm.trans h0
  · exact h.side k hk (φ z) ((hmem z).2 hz') (by rw [hz z hz']; exact h0)
  · exact h.free k hk (φ z) ((hmem z).2 hz')
  · rcases h.touch k hk l hl hkl with ⟨m, h1, h2, h3, h4⟩ | h1
    · exact .inl ⟨m, h1, h2, h3, h4.trans_eq (congrArg (F.gap m) hp).symm⟩
    · refine .inr fun z hz' => ?_
      have := mul_ne_mul_comp (hm.surjective_fderiv z) (h1 (φ z) ((hmem z).2 hz'))
      rwa [← fderiv_comp_motion hm (hF k), ← fderiv_comp_motion hm (hF l)] at this
  · obtain ⟨i, h1, h2, h3, h4⟩ := h.corner k hk l hl m hm hkl hlm
    exact ⟨i, h1, h2, h3, h4.trans_eq (congrArg (F.gap i) hp).symm⟩
  · refine h.dot i ?_
    rw [← φ.apply_symm_apply (F.dot i)]
    exact (hmem _).2 hi

/-- **Local moves in upright boxes.** Seen through a motion of the plane, a local move takes place
in an upright box. -/
theorem IsLocalMove.exists_upright (h : IsLocalMove κ F F') (hF : ∀ k, ContDiff ℝ ∞ (F.gap k))
    (hF' : ∀ k, ContDiff ℝ ∞ (F'.gap k)) :
    ∃ (φ : ℂ ≃ₜ ℂ) (A : Finset ℕ) (p : ℂ) (a b : ℝ) (K : Set ℂ), IsPlaneMotion φ ∧ 0 < a ∧ 0 < b ∧
      (∀ z ∈ box p 1 a b, |z.re| < 1 ∧ |z.im| < 1) ∧ IsBraidedOn κ (F.comp φ) A p 1 a b ∧
      IsBraidedOn κ (F'.comp φ) A p 1 a b ∧ IsCompact K ∧ K ⊆ interior (box p 1 a b) ∧
      (∀ k, ∀ z ∉ K, (F'.comp φ).gap k z = (F.comp φ).gap k z) ∧
      ∀ i, (F'.comp φ).dot i = (F.comp φ).dot i ∨
        (F.comp φ).dot i ∈ K ∧ (F'.comp φ).dot i ∈ K := by
  obtain ⟨A, p, c, a, b, r, K, hc, ha, hb, hr, hab, hball, hA, hA', hK, hKbox, hgap, hdot⟩ := h
  have hc0 : c ≠ 0 := norm_pos_iff.1 (hc ▸ one_pos)
  obtain ⟨s, hs, hsr⟩ := exists_between ((Real.sqrt_lt' hr).2 hab)
  have hs0 : 0 < s := (Real.sqrt_nonneg _).trans_lt hs
  have hab' : a ^ 2 + b ^ 2 < s ^ 2 := (Real.sqrt_lt' hs0).1 hs
  obtain ⟨φ, hm, hφ⟩ := exists_isPlaneMotion_turn hc hs0.le hsr hball
  have hbox : φ ⁻¹' box p c a b = box p 1 a b :=
    Set.ext fun z => apply_mem_box_iff hc0 hs0.le hab' hφ
  refine ⟨φ, A, p, a, b, φ ⁻¹' K, hm, ha, hb, fun z hz => hball z (mem_closedBall_iff_norm.2
    ((norm_sub_lt_of_mem_box hs0.le hab' hz).le.trans hsr.le)),
    hA.comp_turn hF hm hc0 hs0.le hab' hφ, hA'.comp_turn hF' hm hc0 hs0.le hab' hφ,
    φ.isCompact_preimage.2 hK, ?_, fun k z hz => hgap k (φ z) hz, fun i => ?_⟩
  · rw [← hbox, ← φ.preimage_interior]
    exact preimage_mono hKbox
  · refine (hdot i).imp (congrArg φ.symm) fun h => ?_
    simpa [comp] using h

end FoamCat.SpaceFoam
