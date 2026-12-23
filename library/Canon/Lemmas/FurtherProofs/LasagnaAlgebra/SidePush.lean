/-
Pushing the ball of a quarter of the radius sideways.
-/
import Canon.Lemmas.Lasagna.GlTwo.Reading.Transfer
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Pushes to one side

A smooth radius agrees with the norm from a quarter on and lies between it and a quarter inside.
Moving every point by `4 / 3` of what its radius lacks of one, times a vector `c` of length at most
a half, fixes the unit sphere, carries the centred ball of radius a quarter to the one about `c`
and the radial segments outside it to straight segments; it is the end of a smooth motion.

* `FurtherProofs.LasagnaAlgebra.exists_sidePush`: **the motion.**
-/

open scoped ContDiff Manifold RealInnerProductSpace
open Set Metric Function

noncomputable section

namespace FurtherProofs.LasagnaAlgebra

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The bump `exp (-1/v)` has slope `v⁻² exp (-1/v)`, between zero and four. -/
private theorem hasDerivAt_flat (v : ℝ) :
    HasDerivAt expNegInvGlue (v⁻¹ ^ 2 * expNegInvGlue v) v ∧
      0 ≤ v⁻¹ ^ 2 * expNegInvGlue v ∧ v⁻¹ ^ 2 * expNegInvGlue v ≤ 4 := by
  refine ⟨?_, mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg v), ?_⟩
  · simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) v
  · rcases le_or_gt v 0 with hv | hv
    · simp [expNegInvGlue.zero_of_nonpos hv]
    have hw : 0 < v⁻¹ := inv_pos.2 hv
    have h := Real.add_one_le_exp (v⁻¹ / 2)
    have h2 : (v⁻¹ / 2) ^ 2 ≤ Real.exp (v⁻¹ / 2) * Real.exp (v⁻¹ / 2) := by nlinarith
    rw [← Real.exp_add, add_halves] at h2
    rw [expNegInvGlue, if_neg (not_le.2 hv), Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)]
    linarith

/-- The bump stays below the identity. -/
private theorem flat_le (v : ℝ) (hv : 0 ≤ v) : expNegInvGlue v ≤ v := by
  rcases hv.eq_or_lt with rfl | hv
  · simp
  have h := Real.add_one_le_exp v⁻¹
  rw [expNegInvGlue, if_neg (not_le.2 hv), Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hv]
  linarith

/-- The square of the smooth radius at squared norm `u`. -/
private def radiusSq (u : ℝ) : ℝ := u + 1 / 4 * expNegInvGlue (1 / 16 - u)

private theorem radiusSq_of_le {u : ℝ} (hu : 1 / 16 ≤ u) : radiusSq u = u := by
  rw [radiusSq, expNegInvGlue.zero_of_nonpos (by linarith : 1 / 16 - u ≤ 0), mul_zero, add_zero]

private theorem hasDerivAt_radiusSq (u : ℝ) :
    ∃ a ∈ Icc (0 : ℝ) 1, HasDerivAt radiusSq a u ∧ (1 / 16 ≤ u → a = 1) := by
  obtain ⟨hd, h0, h4⟩ := hasDerivAt_flat (1 / 16 - u)
  refine ⟨1 + 1 / 4 * -((1 / 16 - u)⁻¹ ^ 2 * expNegInvGlue (1 / 16 - u)),
    ⟨by linarith, by linarith⟩, ?_, fun hu => ?_⟩
  · refine (((hasDerivAt_id u).add
      ((hd.comp u ((hasDerivAt_id u).const_sub (1 / 16))).const_mul (1 / 4))).congr_deriv
      (by ring)).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun _ => rfl
  · rw [expNegInvGlue.zero_of_nonpos (by linarith : 1 / 16 - u ≤ 0)]
    ring

private theorem radiusSq_pos {u : ℝ} (hu : 0 ≤ u) : 0 < radiusSq u := by
  have h := expNegInvGlue.nonneg (1 / 16 - u)
  rcases hu.eq_or_lt with rfl | hu
  · have := expNegInvGlue.pos_of_pos (x := 1 / 16 - 0) (by norm_num)
    unfold radiusSq
    linarith
  · unfold radiusSq
    linarith

/-- The smooth radius. -/
private def smoothRadius (x : E4) : ℝ := √(radiusSq (‖x‖ ^ 2))

private theorem smoothRadius_of_le {x : E4} (hx : 1 / 4 ≤ ‖x‖) : smoothRadius x = ‖x‖ := by
  rw [smoothRadius, radiusSq_of_le (by nlinarith), Real.sqrt_sq (norm_nonneg x)]

private theorem smoothRadius_mem {x : E4} (hx : ‖x‖ ≤ 1 / 4) :
    smoothRadius x ∈ Icc ‖x‖ (1 / 4) := by
  have hu : ‖x‖ ^ 2 ≤ 1 / 16 := by nlinarith [norm_nonneg x]
  have h0 := expNegInvGlue.nonneg (1 / 16 - ‖x‖ ^ 2)
  have h1 := flat_le (1 / 16 - ‖x‖ ^ 2) (by linarith)
  constructor
  · exact Real.le_sqrt_of_sq_le (by unfold radiusSq; linarith)
  · rw [smoothRadius, Real.sqrt_le_iff]
    exact ⟨by norm_num, by unfold radiusSq; linarith⟩

private theorem contDiff_smoothRadius : ContDiff ℝ ∞ smoothRadius := by
  unfold smoothRadius radiusSq
  exact (((contDiff_norm_sq ℝ).add (contDiff_const.mul
    ((expNegInvGlue.contDiff).comp (contDiff_const.sub (contDiff_norm_sq ℝ))))).sqrt
      fun x => (radiusSq_pos (sq_nonneg ‖x‖)).ne')

/-- The differential of the smooth radius. -/
private theorem hasFDerivAt_smoothRadius (x : E4) :
    ∃ b : ℝ, |b| * ‖x‖ ≤ 1 ∧ (‖x‖ = 1 / 4 → b = 4) ∧
      HasFDerivAt smoothRadius (b • innerSL ℝ x) x := by
  obtain ⟨a, ⟨ha0, ha1⟩, ha, ha'⟩ := hasDerivAt_radiusSq (‖x‖ ^ 2)
  have hpos := radiusSq_pos (sq_nonneg ‖x‖)
  have hr : 0 < smoothRadius x := Real.sqrt_pos.2 hpos
  have hle : ‖x‖ ≤ smoothRadius x := by
    rcases le_total ‖x‖ (1 / 4) with h | h
    exacts [(smoothRadius_mem h).1, (smoothRadius_of_le h).ge]
  refine ⟨a / smoothRadius x, ?_, fun hx => ?_, ?_⟩
  · rw [abs_of_nonneg (div_nonneg ha0 hr.le), div_mul_eq_mul_div, div_le_one hr]
    exact (mul_le_of_le_one_left (norm_nonneg x) ha1).trans hle
  · rw [ha' (by rw [hx]; norm_num), smoothRadius_of_le hx.ge, hx]
    norm_num
  · have h := (Real.hasDerivAt_sqrt hpos.ne').comp (‖x‖ ^ 2) ha
    have h' := h.comp_hasFDerivAt x ((hasStrictFDerivAt_norm_sq x).hasFDerivAt)
    refine h'.congr_fderiv ?_
    ext v
    simp only [smoothRadius, one_div, mul_inv_rev, smul_apply, smul_eq_mul,
      innerSL_apply_apply, ofNat_smul_eq_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp

private theorem lipschitz_smoothRadius (x y : E4) :
    |smoothRadius x - smoothRadius y| ≤ ‖x - y‖ := by
  have h : LipschitzWith 1 smoothRadius :=
    lipschitzWith_of_nnnorm_fderiv_le (contDiff_smoothRadius.differentiable (by simp)) fun z => by
      obtain ⟨b, hb, -, hd⟩ := hasFDerivAt_smoothRadius z
      rw [hd.fderiv, ← NNReal.coe_le_coe, NNReal.coe_one, coe_nnnorm, norm_smul,
        innerSL_apply_norm, Real.norm_eq_abs]
      exact hb
  simpa [Real.dist_eq, dist_eq_norm] using h.dist_le_mul x y

variable {c : E4} {k : ℝ}

/-- The push by the amount `k`. -/
private def pushMap (c : E4) (k : ℝ) (x : E4) : E4 := x + (k * (1 - smoothRadius x)) • c

private theorem dist_pushMap (hc : ‖c‖ ≤ 1 / 2) (hk : k ∈ Icc (0 : ℝ) (4 / 3)) (x y : E4) :
    ‖(pushMap c k x - x) - (pushMap c k y - y)‖ ≤ 2 / 3 * ‖x - y‖ := by
  simp only [pushMap, add_sub_cancel_left, ← sub_smul, norm_smul, Real.norm_eq_abs]
  rw [show k * (1 - smoothRadius x) - k * (1 - smoothRadius y) =
    -(k * (smoothRadius x - smoothRadius y)) by ring, abs_neg, abs_mul, abs_of_nonneg hk.1]
  have h := mul_le_mul (mul_le_mul hk.2 (lipschitz_smoothRadius x y) (abs_nonneg _) (by norm_num))
    hc (norm_nonneg c) (by positivity)
  linarith

private theorem bijective_pushMap (hc : ‖c‖ ≤ 1 / 2) (hk : k ∈ Icc (0 : ℝ) (4 / 3)) :
    Bijective (pushMap c k) := by
  refine ⟨fun x y h => sub_eq_zero.1 (norm_le_zero_iff.1 ?_), fun y => ?_⟩
  · have := dist_pushMap hc hk x y
    rw [h, sub_sub_sub_cancel_left, norm_sub_rev] at this
    linarith
  · have hT : ContractingWith (2 / 3) fun x => y - (pushMap c k x - x) :=
      ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun a b => by
        rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]
        simpa using dist_pushMap hc hk a b⟩
    refine ⟨hT.fixedPoint _, ?_⟩
    have h := hT.fixedPoint_isFixedPt
    simp only [IsFixedPt] at h
    rw [sub_eq_iff_eq_add'] at h
    simpa using h.symm

private theorem contDiff_pushMap : ContDiff ℝ ∞ fun p : ℝ × E4 => pushMap c p.1 p.2 :=
  contDiff_snd.add ((contDiff_fst.mul (contDiff_const.sub
    (contDiff_smoothRadius.comp contDiff_snd))).smul contDiff_const)

private theorem hasFDerivAt_pushMap (k : ℝ) (x : E4) :
    ∃ b : ℝ, |b| * ‖x‖ ≤ 1 ∧ (‖x‖ = 1 / 4 → b = 4) ∧ HasFDerivAt (pushMap c k)
      (ContinuousLinearMap.id ℝ E4 + (-(k * b) • innerSL ℝ x).smulRight c) x := by
  obtain ⟨b, hb, hb4, hd⟩ := hasFDerivAt_smoothRadius x
  refine ⟨b, hb, hb4, ((hasFDerivAt_id x).add
    (((hd.const_sub 1).const_mul k).smul_const c)).congr_fderiv ?_⟩
  ext v
  simp [mul_assoc]

private theorem bijective_fderiv_pushMap (hc : ‖c‖ ≤ 1 / 2) (hk : k ∈ Icc (0 : ℝ) (4 / 3))
    (x : E4) : Bijective (fderiv ℝ (pushMap c k) x) := by
  obtain ⟨b, hb, -, hd⟩ := hasFDerivAt_pushMap (c := c) k x
  rw [hd.fderiv]
  have hinj : Injective ((ContinuousLinearMap.id ℝ E4 +
      (-(k * b) • innerSL ℝ x).smulRight c : E4 →L[ℝ] E4) : E4 →ₗ[ℝ] E4) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => norm_le_zero_iff.1 ?_
    simp only [ContinuousLinearMap.coe_coe, add_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, innerSL_apply_apply, smul_eq_mul] at hv
    have h : ‖v‖ = |k * b * ⟪x, v⟫| * ‖c‖ := by
      have e := congrArg norm (eq_neg_of_add_eq_zero_left hv)
      rwa [norm_neg, norm_smul, Real.norm_eq_abs, neg_mul, abs_neg] at e
    rw [abs_mul, abs_mul, abs_of_nonneg hk.1] at h
    have h1 : |b| * |⟪x, v⟫| ≤ ‖v‖ :=
      (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x v) (abs_nonneg b)).trans
        (by nlinarith [mul_le_mul_of_nonneg_right hb (norm_nonneg v)])
    have h2 : k * (|b| * |⟪x, v⟫|) * ‖c‖ ≤ 4 / 3 * ‖v‖ * (1 / 2) :=
      mul_le_mul (mul_le_mul hk.2 h1 (by positivity) (by norm_num)) hc (norm_nonneg c)
        (by positivity)
    linarith [h, h2, mul_assoc k |b| |⟪x, v⟫|]
  exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩

/-- Across the spheres of radius a quarter and one, moved along, no point passes. -/
private theorem norm_pushMap_sub (hc : ‖c‖ ≤ 1 / 2) (hk : k ∈ Icc (0 : ℝ) (4 / 3)) {s : ℝ}
    (hs : 1 / 4 ≤ s) (x : E4) :
    |‖pushMap c k x - (k * (1 - s)) • c‖ - ‖x‖| ≤ 2 / 3 * |s - ‖x‖| := by
  have hρ : |s - smoothRadius x| ≤ |s - ‖x‖| := by
    rcases le_total ‖x‖ (1 / 4) with h | h
    · obtain ⟨h1, h2⟩ := smoothRadius_mem h
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [smoothRadius_of_le h]
  refine (abs_norm_sub_norm_le _ _).trans (le_of_eq_of_le ?_ (?_ :
    |k * (s - smoothRadius x)| * ‖c‖ ≤ _))
  · rw [← Real.norm_eq_abs, ← norm_smul]
    congr 1
    simp only [pushMap]
    module
  · rw [abs_mul, abs_of_nonneg hk.1]
    have h := mul_le_mul (mul_le_mul hk.2 hρ (abs_nonneg _) (by norm_num)) hc (norm_nonneg c)
      (by positivity)
    linarith

private theorem side_iff {r n s : ℝ} (h : |r - n| ≤ 2 / 3 * |s - n|) :
    (r < s ↔ n < s) ∧ (r ≤ s ↔ n ≤ s) := by
  rcases le_total n s with hn | hn
  · rw [abs_of_nonneg (by linarith : 0 ≤ s - n)] at h
    have := abs_le.1 h
    constructor <;> constructor <;> intro _ <;> linarith
  · rw [abs_of_nonpos (by linarith : s - n ≤ 0)] at h
    have := abs_le.1 h
    constructor <;> constructor <;> intro _ <;> linarith

/-- **The push to one side.** -/
theorem exists_sidePush (hc : ‖c‖ ≤ 1 / 2) :
    ∃ F : ℝ → E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4, ContDiff ℝ ∞ (fun p : ℝ × E4 => F p.1 p.2) ∧
      (∀ x, F 0 x = x) ∧ (∀ t x, ‖x‖ = 1 → F t x = x) ∧
      (∀ t x, ‖F t x‖ ≤ 1 ↔ ‖x‖ ≤ 1) ∧
      (∀ x, 1 / 4 ≤ ‖x‖ → F 1 x = x + (4 / 3 * (1 - ‖x‖)) • c) ∧
      (∀ x, ‖F 1 x - c‖ < 1 / 4 ↔ ‖x‖ < 1 / 4) ∧
      ∀ x v, ‖x‖ = 1 / 4 → 0 < ⟪x, v⟫ → 0 < ⟪x, fderiv ℝ (F 1) x v⟫ := by
  let κ : ℝ → ℝ := fun t => 4 / 3 * Real.smoothTransition t
  have hκ : ∀ t, κ t ∈ Icc (0 : ℝ) (4 / 3) := fun t =>
    ⟨mul_nonneg (by norm_num) (Real.smoothTransition.nonneg t),
      by simp only [κ]; linarith [Real.smoothTransition.le_one t]⟩
  have hsm : ∀ t, ContDiff ℝ ∞ (pushMap c (κ t)) := fun t =>
    contDiff_pushMap.comp (contDiff_const.prodMk contDiff_id)
  choose F hF using fun t => Manifold.exists_diffeomorph_of_bijective_mfderiv (n := ∞)
    (by simp) (hsm t).contMDiff (bijective_pushMap hc (hκ t))
    fun x => by rw [mfderiv_eq_fderiv]; exact bijective_fderiv_pushMap hc (hκ t) x
  have h1 : κ 1 = 4 / 3 := by simp [κ]
  refine ⟨F, ?_, fun x => ?_, fun t x hx => ?_, fun t x => ?_, fun x hx => ?_, fun x => ?_,
    fun x v hx hv => ?_⟩
  · simp only [hF]
    exact contDiff_pushMap.comp
      (((contDiff_const.mul (Real.smoothTransition.contDiff.comp contDiff_fst))).prodMk
        contDiff_snd)
  · simp [hF, pushMap, κ]
  · simp [hF, pushMap, smoothRadius_of_le (hx.ge.trans' (by norm_num)), hx]
  · have h := norm_pushMap_sub hc (hκ t) (by norm_num : (1 : ℝ) / 4 ≤ 1) x
    rw [sub_self, mul_zero, zero_smul, sub_zero] at h
    rw [hF]
    exact (side_iff h).2
  · rw [hF, h1, pushMap, smoothRadius_of_le hx]
  · have h := norm_pushMap_sub hc (hκ 1) le_rfl x
    rw [h1, show (4 : ℝ) / 3 * (1 - 1 / 4) = 1 by norm_num, one_smul, ← h1] at h
    rw [hF]
    exact (side_iff h).1
  · obtain ⟨b, -, hb, hd⟩ := hasFDerivAt_pushMap (c := c) (κ 1) x
    rw [hF, hd.fderiv, hb hx, h1]
    simp only [add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply,
      smul_eq_mul, inner_add_right, real_inner_smul_right]
    have hxc : |⟪x, c⟫| ≤ 1 / 8 := (abs_real_inner_le_norm x c).trans (by
      rw [hx]; linarith)
    nlinarith [(abs_le.1 hxc).2, (abs_le.1 hxc).1]

end FurtherProofs.LasagnaAlgebra

end
