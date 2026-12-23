/-
Motions of the half plane along vector fields.
-/
import Canon.Lemmas.KnotContact.HalfPlane.Transform
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Motion
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Motions along vector fields

The motion along a combination of vector fields is the identity plus that combination.  For small
parameters the combination is a contraction: its derivative is small where the cutoff is one, and
elsewhere it is the derivative at such a point.  Hence the motion is a diffeomorphism of the half
plane.

## Main results

* `KnotContact.Gluing.bijOn_add_upperHalf`: the identity plus a contraction that is real on the real
  line preserves the half plane.
* `KnotContact.Gluing.isMotion_ofFields`: motions along fields that are real affine where the cutoff
  is not one.
-/

open Set Filter Topology Metric
open scoped ContDiff

namespace KnotContact.Gluing

/-- The identity plus a contraction that is real on the real line preserves the half plane. -/
theorem bijOn_add_upperHalf {g : ℂ → ℂ} (hg : ∀ z w, ‖g z - g w‖ ≤ 1 / 2 * ‖z - w‖)
    (hr : ∀ s : ℝ, (g s).im = 0) : BijOn (fun z => z + g z) upperHalf upperHalf := by
  have him (z : ℂ) : |(g z).im| ≤ 1 / 2 * |z.im| := by
    have h1 := (Complex.abs_im_le_norm _).trans (hg z z.re)
    have h2 : z - z.re = z.im * Complex.I := Complex.ext (by simp) (by simp)
    rwa [Complex.sub_im, hr, sub_zero, h2, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs] at h1
  refine ⟨fun z hz => ?_, fun z _ w _ h => ?_, fun w hw => ?_⟩
  · have h1 := him z
    rw [abs_of_nonneg (show 0 ≤ z.im from hz)] at h1
    have h2 := neg_le_of_abs_le h1
    have h3 : 0 ≤ z.im := hz
    show 0 ≤ (z + g z).im
    rw [Complex.add_im]
    linarith
  · have h1 := hg z w
    rw [show g z - g w = -(z - w) by linear_combination h, norm_neg] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))
  · have hc : ContractingWith (1 / 2) fun z => w - g z :=
      ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z z' => by
        rw [dist_sub_left, dist_eq_norm, dist_eq_norm]
        simpa using hg z z'⟩
    have h1 : w - g (ContractingWith.fixedPoint _ hc) = ContractingWith.fixedPoint _ hc :=
      hc.fixedPoint_isFixedPt
    set z := ContractingWith.fixedPoint _ hc
    have h2 : z + g z = w := by linear_combination -h1
    refine ⟨z, ?_, h2⟩
    by_contra hz
    have hz : z.im < 0 := not_le.1 hz
    have h3 := him z
    rw [abs_of_neg hz] at h3
    have h4 := le_of_abs_le h3
    have h5 : 0 ≤ w.im := hw
    rw [← h2, Complex.add_im] at h5
    linarith

theorem norm_le_half {L : ℂ →L[ℝ] ℂ} (h : ‖(L 1, L Complex.I)‖ ≤ 1 / 4) : ‖L‖ ≤ 1 / 2 := by
  refine L.opNorm_le_bound (by norm_num) fun v => ?_
  have h1 : L v = v.re • L 1 + v.im • L Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    conv_lhs => rw [← Complex.re_add_im v]
    simp
  have h2 := (norm_fst_le (L 1, L Complex.I)).trans h
  have h3 := (norm_snd_le (L 1, L Complex.I)).trans h
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h4 := mul_le_mul (Complex.abs_re_le_norm v) h2 (norm_nonneg _) (norm_nonneg _)
  have h5 := mul_le_mul (Complex.abs_im_le_norm v) h3 (norm_nonneg _) (norm_nonneg _)
  linarith

theorem slopeOf_smul {c : ℝ} (hc : |c| < 1) : slopeOf (c, c * Complex.I) = Complex.I := by
  have h : (1 : ℂ) + c ≠ 0 := fun h => by
    have h1 := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at h1
    exact absurd (neg_lt_of_abs_lt hc) (by linarith)
  rw [slopeOf, show Complex.I + c * Complex.I = (1 + c) * Complex.I by ring, div_mul_cancel_left₀ h,
    Complex.inv_I, neg_neg]

/-- Combinations of fields as in the hypotheses of `isMotion_ofFields`. -/
theorem norm_sum_smul_fderiv_le {U : Type*} [Fintype U] {X : U → ℂ → ℂ} {χ : ℂ → ℝ}
    (hone : ∀ z, χ z = 1 ∨ ∃ w, χ w = 1 ∧ ∃ c : U → ℝ, ∀ j,
      fderiv ℝ (X j) z = c j • .id ℝ ℂ ∧ fderiv ℝ (X j) w = c j • .id ℝ ℂ) {q : U → ℝ}
    (hq : (Motion.ofFields X χ).IsSmall q) (z : ℂ) : ‖∑ j, q j • fderiv ℝ (X j) z‖ ≤ 1 / 2 := by
  have key {z : ℂ} (hz : χ z = 1) : ‖∑ j, q j • fderiv ℝ (X j) z‖ ≤ 1 / 2 := by
    refine norm_le_half ((congrArg norm ?_).trans_le (hq z))
    simp [Motion.ofFields, hz, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  rcases hone z with hz | ⟨w, hw, c, hc⟩
  · exact key hz
  · simpa only [fun j => (hc j).1, fun j => (hc j).2] using key hw

/-- Motions along fields that are real affine where `χ` is not one. -/
theorem isMotion_ofFields {U : Type*} [Fintype U] {X : U → ℂ → ℂ} {χ : ℂ → ℝ} {A : Finset ℝ}
    (hX : ∀ j, ContDiff ℝ ∞ (X j)) (hχ : Continuous χ) (hχ1 : ∀ z, |χ z| ≤ 1)
    (hre : ∀ j (s : ℝ), (X j s).im = 0)
    (hone : ∀ z, χ z = 1 ∨ ∃ w, χ w = 1 ∧ ∃ c : U → ℝ, ∀ j,
      fderiv ℝ (X j) z = c j • .id ℝ ℂ ∧ fderiv ℝ (X j) w = c j • .id ℝ ℂ)
    (hnear : ∀ a ∈ A, ∃ ρ > 0, ∃ b c : U → ℝ, ∀ z : ℂ, ‖z - a‖ ≤ ρ →
      χ z = 0 ∧ ∀ j, X j z = b j + c j * (z - a))
    (htop : ∃ R, ∃ c : U → ℝ, (∀ z : ℂ, R ≤ ‖z‖ → ∀ j, X j z = c j * z) ∧
      ((∀ z : ℂ, R ≤ ‖z‖ → χ z = 0) ∨ c = 0)) :
    (Motion.ofFields X χ).IsMotion A := by
  have hd (j : U) : Differentiable ℝ (X j) := (hX j).differentiable (by simp)
  have hD (q : U → ℝ) (z : ℂ) : HasFDerivAt (fun z => ∑ j, q j • X j z)
      (∑ j, q j • fderiv ℝ (X j) z) z :=
    .fun_sum fun j _ => (hd j z).hasFDerivAt.const_smul (q j)
  have hmap (q : U → ℝ) {z : ℂ} (hz : z ∈ upperHalf) :
      fderivWithin ℝ ((Motion.ofFields X χ).map q) upperHalf z =
        .id ℝ ℂ + ∑ j, q j • fderiv ℝ (X j) z :=
    ((hasFDerivAt_id z).add (hD q z)).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_upperHalf z hz)
  have hlip {q : U → ℝ} (hq : (Motion.ofFields X χ).IsSmall q) (z w : ℂ) :
      ‖∑ j, q j • X j z - ∑ j, q j • X j w‖ ≤ 1 / 2 * ‖z - w‖ :=
    convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => (hD q z).hasFDerivWithinAt) (fun z _ => norm_sum_smul_fderiv_le hone hq z)
      (mem_univ w) (mem_univ z)
  have hcoef {q c : U → ℝ} (hq : (Motion.ofFields X χ).IsSmall q) {z w : ℂ} (hzw : z ≠ w)
      (h : ∀ j, X j z - X j w = c j * (z - w)) : |∑ j, q j * c j| ≤ 1 / 2 := by
    have h1 : ∑ j, q j • X j z - ∑ j, q j • X j w = (∑ j, q j * c j : ℝ) * (z - w) := by
      rw [← Finset.sum_sub_distrib, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← smul_sub, h, Complex.real_smul, Complex.ofReal_mul, mul_assoc]
    have h2 := hlip hq z w
    rw [h1, norm_mul, Complex.norm_real] at h2
    exact le_of_mul_le_mul_right h2 (norm_pos_iff.2 (sub_ne_zero.2 hzw))
  obtain ⟨R, ct, hR, hRχ⟩ := htop
  choose! ρ hρ b c hb using hnear
  refine ⟨?_, ?_, ?_,
    ⟨closedBall 0 R \ ⋃ a ∈ A, ball (a : ℂ) (ρ a), ?_, fun a ha h => ?_, fun z hz => ?_⟩,
    fun z => ?_, fun q hq => ?_, fun q _ => ?_, fun q hq z hz => ?_, fun q _ s => ?_,
    fun q hq z hz => ?_, fun a ha => ?_, ?_⟩
  · refine continuous_finsetSum _ fun j _ => ?_
    refine (ContinuousLinearMap.smulRightL ℝ (U → ℝ) (ℂ × ℂ)
      (ContinuousLinearMap.proj j)).continuous.comp (hχ.smul ?_)
    exact (((hX j).continuous_fderiv (by simp)).clm_apply continuous_const).prodMk
      (((hX j).continuous_fderiv (by simp)).clm_apply continuous_const)
  · refine (continuous_snd.add (continuous_finsetSum _ fun j _ => ?_)).continuousOn
    exact ((continuous_apply j).comp continuous_fst).smul ((hX j).continuous.comp continuous_snd)
  · refine (continuous_const.add (continuous_finsetSum _ fun j _ => ?_)).continuousOn.congr
      fun a ha => hmap a.1 ha.2
    exact ((continuous_apply j).comp continuous_fst).smul
      (((hX j).continuous_fderiv (by simp)).comp continuous_snd)
  · exact (isCompact_closedBall _ _).diff (isOpen_biUnion fun _ _ => isOpen_ball)
  · exact h.2 (mem_biUnion ha (mem_ball_self (hρ a ha)))
  · have h0 (h : χ z = 0) : (Motion.ofFields X χ).part z = 0 :=
      ContinuousLinearMap.ext fun q => by simp [Motion.ofFields, h]
    by_cases hzR : ‖z‖ ≤ R
    · obtain ⟨a, ha, h⟩ := mem_iUnion₂.1 (not_not.1 fun h => hz ⟨mem_closedBall_zero_iff.2 hzR, h⟩)
      exact h0 (hb a ha z (mem_ball_iff_norm.1 h).le).1
    · rcases hRχ with h | h
      · exact h0 (h z (not_le.1 hzR).le)
      · have h1 (j : U) : fderiv ℝ (X j) z = 0 := by
          have h2 : X j =ᶠ[𝓝 z] fun _ => 0 := by
            filter_upwards
              [continuous_norm.continuousAt.eventually_const_lt (not_le.1 hzR)] with w hw
            rw [hR w hw.le, h, Pi.zero_apply, Complex.ofReal_zero, zero_mul]
          rw [h2.fderiv_eq, fderiv_const_apply]
        exact ContinuousLinearMap.ext fun q => by simp [Motion.ofFields, h1]
  · simp [Motion.ofFields]
  · refine bijOn_add_upperHalf (hlip hq) fun s => ?_
    rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [Complex.smul_im, hre, smul_zero]
  · exact (contDiff_id.add (ContDiff.sum fun j _ => (hX j).const_smul (q j))).contDiffOn
  · rw [hmap q hz, injective_iff_map_eq_zero]
    intro v hv
    have h1 : (∑ j, q j • fderiv ℝ (X j) z) v = -v := by
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact hv
    have h2 := (∑ j, q j • fderiv ℝ (X j) z).le_of_opNorm_le (norm_sum_smul_fderiv_le hone hq z) v
    rw [h1, norm_neg] at h2
    exact norm_le_zero_iff.1 (by linarith)
  · simp [Motion.ofFields, hre]
  · rw [slope, hmap q hz]
    rcases hone z with h | ⟨w, hw, c, hc⟩
    · simp [slopeOf, Motion.ofFields, h, Prod.fst_sum, Prod.snd_sum]
    · have h1 : ∑ j, q j • fderiv ℝ (X j) z = (∑ j, q j * c j) • .id ℝ ℂ := by
        simp only [fun j => (hc j).1, smul_smul, Finset.sum_smul]
      have h2 := norm_sum_smul_fderiv_le hone hq z
      rw [h1, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs] at h2
      have h3 : (Motion.ofFields X χ).part z q =
          (((χ z * ∑ j, q j * c j : ℝ) : ℂ), (χ z * ∑ j, q j * c j : ℝ) * Complex.I) := by
        simp only [Motion.ofFields, sum_apply, (hc _).1]
        simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Finset.mul_sum, Finset.sum_mul,
          mul_left_comm, mul_assoc]
      have h4 : |χ z * ∑ j, q j * c j| < 1 := by
        rw [abs_mul]
        linarith [mul_le_mul (hχ1 z) h2 (abs_nonneg _) zero_le_one]
      rw [h1, h3, slopeOf_smul h4]
      simpa [slopeOf] using slopeOf_smul (h2.trans_lt (by norm_num))
  · obtain hρa := hρ a ha
    refine ⟨ρ a, hρa, fun q hq =>
      ⟨a + ∑ j, q j * b a j, 1 + ∑ j, q j * c a j, ?_, fun z _ hz => ?_⟩⟩
    · have h1 := hcoef (c := c a) hq (z := a + ρ a) (w := a) (by simpa using hρa.ne') fun j => by
        rw [(hb a ha _ _).2, (hb a ha _ _).2]
        · ring
        · simpa using hρa.le
        · simp [abs_of_pos hρa]
      linarith [neg_le_of_abs_le h1]
    · simp only [Motion.ofFields, (hb a ha z hz).2, Complex.real_smul, mul_add,
        Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
      push_cast
      ring
  · refine ⟨R, fun q hq => ⟨1 + ∑ j, q j * ct j, ?_, fun z _ hz => ?_⟩⟩
    · have h1 := hcoef (c := ct) hq (z := (|R| + 1 : ℝ)) (w := (|R| + 2 : ℝ))
        (fun h => by simpa using Complex.ofReal_injective h) fun j => by
          rw [hR, hR, mul_sub] <;>
          · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            linarith [le_abs_self R]
      linarith [neg_le_of_abs_le h1]
    · simp only [Motion.ofFields, hR z hz, Complex.real_smul, ← mul_assoc, ← Finset.sum_mul]
      push_cast
      ring

end KnotContact.Gluing
