/-
A change of parameter that makes the radius of a disc that of the parameter near the rim.
-/
import Canon.Lemmas.Kirby.ExoticTrace.Concordance.FingerMove
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Norm

/-!
# Stretching along the rays

A function that is `1` on the unit circle and grows along the rays there is made equal to the
radius near the circle by a diffeomorphism of the plane that keeps the rays, fixes the circle and
is the identity near `0`.  The cut-off is so slow that the radius keeps growing along the rays.

## Main results

* `Kirby.ExoticTrace.exists_rayStretch`: the change of parameter.
-/

open Set Metric Function Filter
open scoped Topology ContDiff InnerProductSpace

noncomputable section

namespace Kirby.ExoticTrace

/-- A cut-off about the unit circle, over a short logarithmic scale. -/
def rimCut (a L : ℝ) (z : ℂ) : ℝ := 1 - slowStep a L ((‖z‖ ^ 2 - 1 : ℝ) : ℂ)

variable {a L : ℝ} {z : ℂ}

theorem contDiff_rimCut (ha : 0 < a) (L : ℝ) : ContDiff ℝ ∞ (rimCut a L) :=
  contDiff_const.sub ((contDiff_slowStep ha L).comp
    (Complex.ofRealCLM.contDiff.comp ((contDiff_norm_sq ℝ).sub contDiff_const)))

theorem rimCut_mem_Icc (a L : ℝ) (z : ℂ) : rimCut a L z ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact sub_nonneg.2 (Real.smoothTransition.le_one _)
  · exact sub_le_self _ (Real.smoothTransition.nonneg _)

theorem rimCut_eq_one (ha : 0 < a) (hL : 0 < L) (hz : (‖z‖ ^ 2 - 1) ^ 2 ≤ 2 * a) :
    rimCut a L z = 1 := by
  rw [rimCut, slowStep_eq_zero ha hL (by rwa [Complex.norm_real, Real.norm_eq_abs, sq_abs]),
    sub_zero]

theorem rimCut_eq_zero (ha : 0 < a) (hL : 0 < L)
    (hz : 3 * a * Real.exp L ≤ (‖z‖ ^ 2 - 1) ^ 2) : rimCut a L z = 0 := by
  rw [rimCut, slowStep_eq_one ha hL (by rwa [Complex.norm_real, Real.norm_eq_abs, sq_abs]),
    sub_self]

/-- The slope of the cut-off along the rays. -/
theorem abs_fderiv_rimCut_mul_le (ha : 0 < a) (hL : 0 < L) (z : ℂ) :
    |fderiv ℝ (rimCut a L) z z| * |‖z‖ ^ 2 - 1| ≤ 2 * ‖z‖ ^ 2 * (4 / L) := by
  set u := ‖z‖ ^ 2 - 1
  have hu : HasFDerivAt (fun y : ℂ => ((‖y‖ ^ 2 - 1 : ℝ) : ℂ)) _ z :=
    Complex.ofRealCLM.hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).norm_sq.sub_const 1)
  have h : HasFDerivAt (rimCut a L) _ z :=
    (((contDiff_slowStep ha L).differentiable (by simp) (u : ℂ)).hasFDerivAt.comp z hu).const_sub 1
  rw [h.fderiv]
  simp only [neg_apply, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, id_eq, real_inner_self_eq_norm_sq, nsmul_eq_mul, Nat.cast_ofNat,
    Complex.ofRealCLM_apply, abs_neg]
  obtain ⟨h0, h4⟩ := fderiv_slowStep_self ha hL (u : ℂ)
  have hlin : ∀ c : ℝ, fderiv ℝ (slowStep a L) (u : ℂ) (c : ℂ) =
      c * fderiv ℝ (slowStep a L) (u : ℂ) 1 := fun c => by
    rw [show (c : ℂ) = c • (1 : ℂ) by simp, map_smul, smul_eq_mul]
  rw [hlin] at h0 h4
  rw [hlin, ← abs_mul, mul_assoc, mul_comm _ u, abs_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ 2 * ‖z‖ ^ 2 by positivity)]
  exact mul_le_mul_of_nonneg_left ((abs_of_nonneg h0).le.trans h4) (by positivity)

variable {σ : ℂ → ℝ}

/-- The radius after the stretch. -/
def stretchRadius (σ : ℂ → ℝ) (a L : ℝ) (z : ℂ) : ℝ := ‖z‖ + rimCut a L z * (σ z - ‖z‖)

/-- The stretch along the rays. -/
def rayStretch (σ : ℂ → ℝ) (a L : ℝ) (z : ℂ) : ℂ :=
  (1 + rimCut a L z * (σ z / ‖z‖ - 1)) • z

theorem rayStretch_eq (σ : ℂ → ℝ) (a L : ℝ) (hz : z ≠ 0) :
    rayStretch σ a L z = (stretchRadius σ a L z / ‖z‖) • z := by
  have : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  rw [rayStretch, stretchRadius]
  congr 1
  field_simp

theorem norm_rayStretch (σ : ℂ → ℝ) (a L : ℝ) (hz : z ≠ 0) (h : 0 ≤ stretchRadius σ a L z) :
    ‖rayStretch σ a L z‖ = stretchRadius σ a L z := by
  rw [rayStretch_eq σ a L hz, norm_smul, norm_div, Real.norm_of_nonneg h, norm_norm,
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hz)]

/-- The data of a stretch: a cut-off supported in an annulus in which the radius grows faster
than the cut-off can take away. -/
theorem exists_stretch_bounds {O : Set ℂ} (hO : IsOpen O) (hσ : ContDiffOn ℝ ∞ σ O)
    (hcirc : sphere (0 : ℂ) 1 ⊆ O) (hσ1 : ∀ z, ‖z‖ = 1 → σ z = 1)
    (hgrow : ∀ z, ‖z‖ = 1 → 0 < fderiv ℝ σ z z) :
    ∃ (η κ K : ℝ), 0 < η ∧ η ≤ 1 / 2 ∧ 0 < κ ∧ 0 ≤ K ∧
      ∀ z, |‖z‖ - 1| ≤ η → z ∈ O ∧ κ ≤ fderiv ℝ σ z z ∧ 0 < σ z ∧
        |σ z - ‖z‖| ≤ K * |‖z‖ ^ 2 - 1| := by
  have hS := isCompact_sphere (0 : ℂ) 1
  have hdc : ContinuousOn (fun z => fderiv ℝ σ z z) O :=
    ((hσ.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_id)
  obtain ⟨u, hu, hum⟩ := hS.exists_isMinOn ⟨1, by simp⟩ (hdc.mono hcirc)
  have hu0 := hgrow u (mem_sphere_zero_iff_norm.1 hu)
  set U := (O ∩ (fun z => fderiv ℝ σ z z) ⁻¹' Ioi (fderiv ℝ σ u u / 2)) ∩ (O ∩ σ ⁻¹' Ioi 0)
  have hU : IsOpen U := (hdc.isOpen_inter_preimage hO isOpen_Ioi).inter
    (hσ.continuousOn.isOpen_inter_preimage hO isOpen_Ioi)
  have hSU : sphere (0 : ℂ) 1 ⊆ U := fun z hz => by
    have := isMinOn_iff.1 hum z hz
    refine ⟨⟨hcirc hz, ?_⟩, hcirc hz, ?_⟩
    · show fderiv ℝ σ u u / 2 < fderiv ℝ σ z z
      linarith
    · show 0 < σ z
      rw [hσ1 z (mem_sphere_zero_iff_norm.1 hz)]
      exact one_pos
  obtain ⟨η₀, hη₀, hηU⟩ := hS.exists_cthickening_subset_open hU hSU
  set η := min η₀ (1 / 2) with hηdef
  have hη : 0 < η := by positivity
  have hη2 : η ≤ 1 / 2 := min_le_right _ _
  have hmem : ∀ z, |‖z‖ - 1| ≤ η → z ∈ U := fun z hz => by
    have hz0 : z ≠ 0 := fun h => by
      rw [h, norm_zero] at hz
      norm_num at hz
      linarith
    have hr : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz0
    refine hηU (mem_cthickening_of_dist_le z (‖z‖⁻¹ • z) η₀ _ (by simp [hr]) ?_)
    rw [dist_eq_norm, show z - ‖z‖⁻¹ • z = (1 - ‖z‖⁻¹) • z by rw [sub_smul, one_smul], norm_smul,
      Real.norm_eq_abs, ← abs_norm z, ← abs_mul, abs_norm, sub_mul, one_mul, inv_mul_cancel₀ hr]
    exact hz.trans (min_le_left _ _)
  set s := {z : ℂ | |‖z‖ - 1| ≤ η}
  have hs : IsCompact s := (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset
    (isClosed_le ((continuous_norm.sub continuous_const).abs) continuous_const)
    fun z hz => mem_closedBall_zero_iff.2 (by linarith [(abs_le.1 (show |‖z‖ - 1| ≤ η from hz)).2])
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn
    ((hσ.continuousOn_fderiv_of_isOpen hO (by simp)).mono fun z hz => (hmem z hz).1.1)
  refine ⟨η, fderiv ℝ σ u u / 2, |C| + 1, hη, hη2, half_pos hu0, by positivity, fun z hz =>
    ⟨(hmem z hz).1.1, le_of_lt (hmem z hz).1.2, (hmem z hz).2.2, ?_⟩⟩
  -- mean value theorem along the ray
  have hz0 : z ≠ 0 := fun h => by
    rw [h, norm_zero] at hz
    norm_num at hz
    linarith
  set w := ‖z‖⁻¹ • z with hw
  have hw1 : ‖w‖ = 1 := by simp [hw, norm_ne_zero_iff.2 hz0]
  have hzw : ‖z‖ • w = z := by
    rw [hw, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hz0), one_smul]
  have hin : ∀ t ∈ uIcc 1 ‖z‖, t • w ∈ s := fun t ht => by
    have ht' : |t - 1| ≤ |‖z‖ - 1| := abs_sub_left_of_mem_uIcc ht
    have ht0 : 0 ≤ t := by
      have := (abs_le.1 (ht'.trans hz)).1
      linarith
    show |‖t • w‖ - 1| ≤ η
    rw [norm_smul, hw1, mul_one, Real.norm_of_nonneg ht0]
    exact ht'.trans hz
  have hder : ∀ t ∈ uIcc 1 ‖z‖, HasDerivWithinAt (fun t : ℝ => σ (t • w))
      (fderiv ℝ σ (t • w) w) (uIcc 1 ‖z‖) t := fun t ht =>
    ((((hσ.contDiffAt (hO.mem_nhds (hmem _ (hin t ht)).1.1)).differentiableAt
      (by simp)).hasFDerivAt).comp_hasDerivAt t
      (by simpa using (hasDerivAt_id t).smul_const w)).hasDerivWithinAt
  have h := (convex_uIcc (1 : ℝ) ‖z‖).norm_image_sub_le_of_norm_hasDerivWithin_le (C := |C|) hder
    (fun t ht => by
      refine ((fderiv ℝ σ (t • w)).le_opNorm w).trans ?_
      rw [hw1, mul_one]
      exact (hC _ (hin t ht)).trans (le_abs_self C)) left_mem_uIcc right_mem_uIcc
  rw [one_smul, hzw, hσ1 w hw1, Real.norm_eq_abs, Real.norm_eq_abs] at h
  have h1 : |‖z‖ - 1| ≤ |‖z‖ ^ 2 - 1| := by
    rw [show ‖z‖ ^ 2 - 1 = (‖z‖ - 1) * (‖z‖ + 1) by ring, abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg _)
      (le_abs_self (‖z‖ + 1) |>.trans' (by linarith [norm_nonneg z]))
  calc |σ z - ‖z‖| = |(σ z - 1) - (‖z‖ - 1)| := by ring_nf
    _ ≤ |σ z - 1| + |‖z‖ - 1| := abs_sub _ _
    _ ≤ (|C| + 1) * |‖z‖ - 1| := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Under those bounds the radius grows along the rays. -/
theorem fderiv_stretchRadius_pos {η κ K : ℝ} (ha : 0 < a) (hL : 0 < L)
    (hσd : |‖z‖ - 1| ≤ η → DifferentiableAt ℝ σ z) (hK : 0 ≤ K)
    (hbd : |‖z‖ - 1| ≤ η → κ ≤ fderiv ℝ σ z z ∧ |σ z - ‖z‖| ≤ K * |‖z‖ ^ 2 - 1|)
    (hη : η ≤ 1 / 2) (hsmall : 2 * (4 / L) * (4 * K) < min κ (1 / 2))
    (hsupp : η < |‖z‖ - 1| → rimCut a L =ᶠ[𝓝 z] fun _ => 0) (hz : z ≠ 0) :
    0 < fderiv ℝ (stretchRadius σ a L) z z := by
  have hn := ((contDiffAt_norm ℝ hz (n := 1)).differentiableAt one_ne_zero).hasFDerivAt
  have hnz : fderiv ℝ (fun y : ℂ => ‖y‖) z z = ‖z‖ :=
    DifferentiableAt.fderiv_norm_self hn.differentiableAt
  rcases le_or_gt |‖z‖ - 1| η with h | h
  · obtain ⟨hk, hs⟩ := hbd h
    have hd : HasFDerivAt (stretchRadius σ a L) _ z := hn.add
      (((contDiff_rimCut ha L).differentiable (by simp) z).hasFDerivAt.mul
        ((hσd h).hasFDerivAt.sub hn))
    rw [hd.fderiv]
    simp only [add_apply, smul_apply, sub_apply, smul_eq_mul, hnz]
    obtain ⟨hc0, hc1⟩ := rimCut_mem_Icc a L z
    have hr : 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 := by
      constructor <;> linarith [(abs_le.1 h).1, (abs_le.1 h).2]
    have h1 : min κ (1 / 2) ≤ (1 - rimCut a L z) * ‖z‖ + rimCut a L z * fderiv ℝ σ z z := by
      nlinarith [min_le_left κ (1 / 2 : ℝ), min_le_right κ (1 / 2 : ℝ)]
    have h2 : |(σ z - ‖z‖) * fderiv ℝ (rimCut a L) z z| ≤ 2 * (4 / L) * (4 * K) := by
      rw [abs_mul]
      calc |σ z - ‖z‖| * |fderiv ℝ (rimCut a L) z z|
          ≤ K * |‖z‖ ^ 2 - 1| * |fderiv ℝ (rimCut a L) z z| :=
            mul_le_mul_of_nonneg_right hs (abs_nonneg _)
        _ = K * (|fderiv ℝ (rimCut a L) z z| * |‖z‖ ^ 2 - 1|) := by ring
        _ ≤ K * (2 * ‖z‖ ^ 2 * (4 / L)) :=
            mul_le_mul_of_nonneg_left (abs_fderiv_rimCut_mul_le ha hL z) hK
        _ ≤ K * (2 * 2 ^ 2 * (4 / L)) := by gcongr; exact hr.2
        _ = _ := by ring
    linarith [(abs_le.1 h2).1]
  · have he : stretchRadius σ a L =ᶠ[𝓝 z] fun y => ‖y‖ := by
      filter_upwards [hsupp h] with y hy
      simp [stretchRadius, hy]
    rw [he.fderiv_eq, hnz]
    exact norm_pos_iff.2 hz

/-- **The stretch along the rays.** -/
theorem exists_rayStretch {O : Set ℂ} (hO : IsOpen O) (hσ : ContDiffOn ℝ ∞ σ O)
    (hcirc : sphere (0 : ℂ) 1 ⊆ O) (hσ1 : ∀ z, ‖z‖ = 1 → σ z = 1)
    (hgrow : ∀ z, ‖z‖ = 1 → 0 < fderiv ℝ σ z z) :
    ∃ (G : ℂ → ℂ) (η : ℝ), 0 < η ∧ η < 1 ∧ ContDiff ℝ ∞ G ∧ Injective G ∧
      (∀ z, Bijective (fderiv ℝ G z)) ∧ (∀ z, ‖z‖ = 1 → G z = z) ∧
      (∀ z, ‖z‖ < 1 → ‖G z‖ < 1) ∧ G =ᶠ[𝓝 0] id ∧
      ∀ z, |‖z‖ - 1| ≤ η → σ (G z) = ‖z‖ := by
  obtain ⟨η, κ, K, hη, hη2, hκ, hK, hbd⟩ := exists_stretch_bounds hO hσ hcirc hσ1 hgrow
  obtain ⟨L, hL, hsmall⟩ : ∃ L, 0 < L ∧ 2 * (4 / L) * (4 * K) < min κ (1 / 2) := by
    refine ⟨(32 * K + 1) / min κ (1 / 2), by positivity, ?_⟩
    rw [show 2 * (4 / ((32 * K + 1) / min κ (1 / 2))) * (4 * K) =
      32 * K * min κ (1 / 2) / (32 * K + 1) by field_simp; ring, div_lt_iff₀ (by positivity)]
    nlinarith [show 0 < min κ (1 / 2 : ℝ) by positivity]
  obtain ⟨a, ha, ha3⟩ : ∃ a, 0 < a ∧ 3 * a * Real.exp L = η ^ 2 / 4 :=
    ⟨η ^ 2 / 4 / (3 * Real.exp L), by positivity, by field_simp⟩
  have hzero : ∀ z : ℂ, η / 2 ≤ |‖z‖ - 1| → rimCut a L z = 0 := fun z hz => by
    refine rimCut_eq_zero ha hL ?_
    rw [ha3, show (‖z‖ ^ 2 - 1) ^ 2 = (|‖z‖ - 1| * (‖z‖ + 1)) ^ 2 by
      rw [mul_pow, sq_abs, ← mul_pow]; ring]
    calc η ^ 2 / 4 = (η / 2 * 1) ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith [norm_nonneg z]
  have hev : ∀ z : ℂ, η < |‖z‖ - 1| → rimCut a L =ᶠ[𝓝 z] fun _ => 0 := fun z hz => by
    filter_upwards [continuousAt_const.eventually_lt
      ((continuous_norm.sub continuous_const).abs.continuousAt (x := z))
      (show η / 2 < |‖z‖ - 1| by linarith)] with y hy
    exact hzero y (le_of_lt hy)
  have hmpos : ∀ z : ℂ, z ≠ 0 → 0 < stretchRadius σ a L z := fun z hz => by
    rcases le_or_gt |‖z‖ - 1| η with h | h
    · obtain ⟨hc0, hc1⟩ := rimCut_mem_Icc a L z
      rw [show stretchRadius σ a L z =
        (1 - rimCut a L z) * ‖z‖ + rimCut a L z * σ z by rw [stretchRadius]; ring]
      rcases hc1.eq_or_lt with e | e
      · rw [e]; simp [(hbd z h).2.2.1]
      · have := mul_pos (sub_pos.2 e) (norm_pos_iff.2 hz)
        nlinarith [(hbd z h).2.2.1]
    · rw [stretchRadius, (hev z h).self_of_nhds]
      simpa using hz
  have hder : ∀ z : ℂ, z ≠ 0 → 0 < fderiv ℝ (stretchRadius σ a L) z z := fun z hz =>
    fderiv_stretchRadius_pos (η := η) ha hL
      (fun h => (hσ.contDiffAt (hO.mem_nhds (hbd z h).1)).differentiableAt (by simp)) hK
      (fun h => ⟨(hbd z h).2.1, (hbd z h).2.2.2⟩) hη2 hsmall (hev z) hz
  have hF : ContDiff ℝ ∞ (rayStretch σ a L) := contDiff_iff_contDiffAt.2 fun z => by
    rcases le_or_gt |‖z‖ - 1| η with h | h
    · have hz0 : z ≠ 0 := fun e => by
        rw [e, norm_zero] at h
        norm_num at h
        linarith
      exact (contDiffAt_const.add ((contDiff_rimCut ha L).contDiffAt.mul
        (((hσ.contDiffAt (hO.mem_nhds (hbd z h).1)).div (contDiffAt_norm ℝ hz0)
          (norm_ne_zero_iff.2 hz0)).sub contDiffAt_const))).smul contDiffAt_id
    · refine contDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hev z h] with y hy
      simp [rayStretch, hy]
  have hF0 : rayStretch σ a L =ᶠ[𝓝 0] id := by
    filter_upwards [hev 0 (by rw [norm_zero]; norm_num; linarith)] with y hy
    simp [rayStretch, hy]
  have hmsm : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℝ (stretchRadius σ a L) z := fun z hz => by
    by_contra h
    exact absurd (hder z hz) (by simp [fderiv_zero_of_not_differentiableAt h])
  have hmono : ∀ w : ℂ, ‖w‖ = 1 →
      StrictMonoOn (fun t : ℝ => stretchRadius σ a L (t • w)) (Ioi 0) := fun w hw => by
    have hne : ∀ t ∈ Ioi (0 : ℝ), t • w ≠ 0 := fun t ht =>
      smul_ne_zero (ne_of_gt ht) fun h => by simp [h] at hw
    have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => stretchRadius σ a L (t • w))
        (fderiv ℝ (stretchRadius σ a L) (t • w) w) t := fun t ht =>
      HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => t • w) t
        (hmsm (t • w) (hne t ht)).hasFDerivAt (show HasDerivAt (fun t : ℝ => t • w) w t by
          simpa using (hasDerivAt_id t).smul_const w)
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Ioi] at ht
    rw [(hd t ht).deriv]
    have h := hder _ (hne t ht)
    rw [map_smul, smul_eq_mul] at h
    exact (mul_pos_iff_of_pos_left ht).1 h
  have hFn : ∀ z : ℂ, z ≠ 0 → ‖rayStretch σ a L z‖ = stretchRadius σ a L z := fun z hz =>
    norm_rayStretch σ a L hz (hmpos z hz).le
  have hFz : ∀ z : ℂ, z ≠ 0 → rayStretch σ a L z ≠ 0 := fun z hz h => by
    have := hFn z hz
    rw [h, norm_zero] at this
    exact (hmpos z hz).ne this
  have hinj : Injective (rayStretch σ a L) := by
    intro z w e
    rcases eq_or_ne z 0 with rfl | hz
    · rw [hF0.self_of_nhds] at e
      exact (not_not.1 fun hw => hFz w (Ne.symm hw) e.symm)
    rcases eq_or_ne w 0 with rfl | hw
    · rw [hF0.self_of_nhds] at e
      exact absurd e (hFz z hz)
    have hzn := norm_pos_iff.2 hz
    have hwn := norm_pos_iff.2 hw
    have hm : stretchRadius σ a L z = stretchRadius σ a L w := by rw [← hFn z hz, e, hFn w hw]
    have hdir : ‖z‖⁻¹ • z = ‖w‖⁻¹ • w := by
      rw [rayStretch_eq σ a L hz, rayStretch_eq σ a L hw, ← hm, div_eq_mul_inv, div_eq_mul_inv,
        mul_smul, mul_smul] at e
      exact smul_right_injective ℂ (hmpos z hz).ne' e
    have hz' : z = ‖z‖ • (‖z‖⁻¹ • z) := by rw [smul_smul, mul_inv_cancel₀ hzn.ne', one_smul]
    have hw' : w = ‖w‖ • (‖z‖⁻¹ • z) := by
      rw [hdir, smul_smul, mul_inv_cancel₀ hwn.ne', one_smul]
    have hr : ‖z‖ = ‖w‖ := (hmono (‖z‖⁻¹ • z) (by simp [hzn.ne'])).injOn hzn hwn
      (show stretchRadius σ a L (‖z‖ • _) = stretchRadius σ a L (‖w‖ • _) by rw [← hz', ← hw', hm])
    rw [hz', hw', hr]
  have hFd : ∀ z, Bijective (fderiv ℝ (rayStretch σ a L) z) := by
    intro z
    rcases eq_or_ne z 0 with rfl | hz
    · rw [hF0.fderiv_eq, fderiv_id]
      exact bijective_id
    refine ⟨?_, LinearMap.injective_iff_surjective.1 ?_⟩ <;>
    · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have hn := ((contDiffAt_norm ℝ hz (n := 1)).differentiableAt one_ne_zero).hasFDerivAt
      set μ := fun y : ℂ => stretchRadius σ a L y / ‖y‖
      have hμ : DifferentiableAt ℝ μ z := by
        have h := (hmsm z hz).mul (hn.differentiableAt.inv (norm_ne_zero_iff.2 hz))
        exact h.congr_of_eventuallyEq (Eventually.of_forall fun y => div_eq_mul_inv _ _)
      have he : rayStretch σ a L =ᶠ[𝓝 z] fun y => μ y • y := by
        filter_upwards [isOpen_ne.mem_nhds hz] with y hy using rayStretch_eq σ a L hy
      have hd : HasFDerivAt (fun y => μ y • y) _ z := hμ.hasFDerivAt.smul (hasFDerivAt_id z)
      change fderiv ℝ (rayStretch σ a L) z v = 0 at hv
      rw [he.fderiv_eq, hd.fderiv] at hv
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply] at hv
      have hμ0 : μ z ≠ 0 := div_ne_zero (hmpos z hz).ne' (norm_ne_zero_iff.2 hz)
      set k := -(fderiv ℝ μ z v) / μ z with hk
      have hvk : v = k • z := by
        refine smul_right_injective ℂ hμ0 ?_
        show μ z • v = μ z • k • z
        rw [smul_smul, hk, mul_div_cancel₀ _ hμ0, neg_smul]
        exact eq_neg_of_add_eq_zero_left hv
      rw [hvk, map_smul, smul_eq_mul, smul_smul, ← add_smul, smul_eq_zero,
        or_iff_left hz] at hv
      have hray : fderiv ℝ (stretchRadius σ a L) z z = fderiv ℝ μ z z * ‖z‖ + μ z * ‖z‖ := by
        have he' : stretchRadius σ a L =ᶠ[𝓝 z] fun y => μ y * ‖y‖ := by
          filter_upwards [isOpen_ne.mem_nhds hz] with y hy
          simp [μ, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hy)]
        have h2 : HasFDerivAt (fun y => μ y * ‖y‖) _ z := hμ.hasFDerivAt.mul hn
        rw [he'.fderiv_eq, h2.fderiv]
        simp only [add_apply, smul_apply, smul_eq_mul,
          DifferentiableAt.fderiv_norm_self hn.differentiableAt]
        ring
      have hpos : 0 < μ z + fderiv ℝ μ z z := by
        have := hder z hz
        rw [hray] at this
        exact (mul_pos_iff_of_pos_right (norm_pos_iff.2 hz)).1 (by linarith)
      have hk0 : k = 0 := by
        rcases mul_eq_zero.1 (show k * (μ z + fderiv ℝ μ z z) = 0 by linarith) with h | h
        · exact h
        · linarith
      rw [hvk, hk0, zero_smul]
  have hone : ∀ z : ℂ, ‖z‖ = 1 → rayStretch σ a L z = z := fun z hz => by
    simp [rayStretch, hσ1 z hz, hz]
  have hlt : ∀ z : ℂ, z ≠ 0 → (‖z‖ < 1 ↔ stretchRadius σ a L z < 1) := fun z hz => by
    have hzn := norm_pos_iff.2 hz
    have hw : ‖‖z‖⁻¹ • z‖ = 1 := by simp [hzn.ne']
    have h := (hmono _ hw).lt_iff_lt hzn (mem_Ioi.2 (zero_lt_one' ℝ))
    simp only [smul_smul, mul_inv_cancel₀ hzn.ne', one_smul, one_mul] at h
    rw [show stretchRadius σ a L (‖z‖⁻¹ • z) = 1 by rw [stretchRadius, hσ1 _ hw, hw]; ring] at h
    exact h.symm
  have hsurj : Surjective (rayStretch σ a L) := fun y => by
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, hF0.self_of_nhds⟩
    have hyn := norm_pos_iff.2 hy
    set w := ‖y‖⁻¹ • y
    have hw : ‖w‖ = 1 := by simp [w, hyn.ne']
    obtain ⟨t₀, ht₀, ht₀y, ht₀1⟩ : ∃ t₀, 0 < t₀ ∧ t₀ < ‖y‖ ∧ t₀ ≤ 1 / 4 :=
      ⟨min (‖y‖ / 2) (1 / 4), by positivity, (min_le_left _ _).trans_lt (by linarith),
        min_le_right _ _⟩
    have hval : ∀ t : ℝ, 0 ≤ t → η < |t - 1| → stretchRadius σ a L (t • w) = t := fun t ht h => by
      have hn : ‖t • w‖ = t := by rw [norm_smul, hw, mul_one, Real.norm_of_nonneg ht]
      rw [stretchRadius, (hev _ (by rwa [hn])).self_of_nhds, hn]
      ring
    have hc : ContinuousOn (fun t : ℝ => stretchRadius σ a L (t • w)) (Icc t₀ (‖y‖ + 3)) :=
      fun t ht => (ContinuousAt.comp (f := fun t : ℝ => t • w)
        (hmsm (t • w) (smul_ne_zero (ne_of_gt (ht₀.trans_le ht.1))
          fun h => by simp [h] at hw)).continuousAt
        (continuousAt_id.smul continuousAt_const)).continuousWithinAt
    obtain ⟨t, ht, hty⟩ := intermediate_value_Icc (by linarith) hc
      (show ‖y‖ ∈ Icc _ _ from ⟨by
        rw [hval t₀ ht₀.le (by rw [abs_of_neg (by linarith)]; linarith)]; exact ht₀y.le,
      by rw [hval _ (by linarith) (by rw [abs_of_pos (by linarith)]; linarith)]; linarith⟩)
    have ht0 : 0 < t := ht₀.trans_le ht.1
    refine ⟨t • w, ?_⟩
    have hne : t • w ≠ 0 := smul_ne_zero ht0.ne' fun h => by simp [h] at hw
    change stretchRadius σ a L (t • w) = ‖y‖ at hty
    rw [rayStretch_eq σ a L hne, hty, norm_smul, hw, mul_one, Real.norm_of_nonneg ht0.le,
      smul_smul, div_mul_cancel₀ _ ht0.ne', smul_smul, mul_inv_cancel₀ hyn.ne', one_smul]
  obtain ⟨-, hG⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv isOpen_univ
    hF.contDiffOn hinj.injOn fun z _ => hFd z
  rw [image_univ, hsurj.range_eq, contDiffOn_univ] at hG
  set G := invFunOn (rayStretch σ a L) univ
  have hFG : ∀ z, rayStretch σ a L (G z) = z := fun z =>
    invFunOn_eq ⟨(hsurj z).choose, mem_univ _, (hsurj z).choose_spec⟩
  have hGF : ∀ z, G (rayStretch σ a L z) = z := fun z => hinj (hFG _)
  have hG1 : ∀ z, ‖z‖ = 1 → G z = z := fun z hz => hinj (by rw [hFG, hone z hz])
  obtain ⟨δ, hδ, hδ1, hδnear⟩ : ∃ δ, 0 < δ ∧ δ < 1 ∧ ∀ z, |‖z‖ - 1| ≤ δ →
      |‖G z‖ - 1| ≤ η ∧ rimCut a L (G z) = 1 := by
    have hO' : IsOpen {z | |‖G z‖ - 1| < η ∧ (‖G z‖ ^ 2 - 1) ^ 2 < 2 * a} :=
      (isOpen_lt ((hG.continuous.norm.sub continuous_const).abs) continuous_const).inter
        (isOpen_lt (((hG.continuous.norm.pow 2).sub continuous_const).pow 2) continuous_const)
    obtain ⟨δ, hδ, hsub⟩ := (isCompact_sphere (0 : ℂ) 1).exists_cthickening_subset_open hO'
      fun z hz => by
        have h1 := mem_sphere_zero_iff_norm.1 hz
        simp [hG1 z h1, h1, hη, ha]
    refine ⟨min δ (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num), fun z hz => ?_⟩
    have hz0 : z ≠ 0 := fun e => by
      rw [e, norm_zero] at hz
      norm_num at hz
    have hr : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz0
    obtain ⟨h1, h2⟩ := hsub (mem_cthickening_of_dist_le z (‖z‖⁻¹ • z) δ _
      (by simp [hr]) (by
        rw [dist_eq_norm, show z - ‖z‖⁻¹ • z = (1 - ‖z‖⁻¹) • z by rw [sub_smul, one_smul],
          norm_smul, Real.norm_eq_abs, ← abs_norm z, ← abs_mul, abs_norm, sub_mul, one_mul,
          inv_mul_cancel₀ hr]
        exact hz.trans (min_le_left _ _)))
    exact ⟨le_of_lt h1, rimCut_eq_one ha hL (le_of_lt h2)⟩
  refine ⟨G, δ, hδ, hδ1, hG, fun z w e => ?_, fun z => ?_, hG1, fun z hz => ?_, ?_,
    fun z hz => ?_⟩
  · rw [← hFG z, e, hFG]
  · have hd := (hF.differentiable (by simp) (G z)).hasFDerivAt.comp z
      (hG.differentiable (by simp) z).hasFDerivAt
    have he := hd.unique ((hasFDerivAt_id z).congr_of_eventuallyEq
      (Eventually.of_forall fun y => hFG y))
    have hi : Injective (fderiv ℝ G z) := LeftInverse.injective
      (g := fderiv ℝ (rayStretch σ a L) (G z)) fun v => DFunLike.congr_fun he v
    exact ⟨hi, LinearMap.injective_iff_surjective.1 (show Injective (fderiv ℝ G z).toLinearMap
      from hi)⟩
  · rcases eq_or_ne (G z) 0 with h | h
    · simp [h]
    · rw [hlt _ h, ← hFn _ h, hFG]
      exact hz
  · have h0 : G 0 = 0 := hinj (by rw [hFG, hF0.self_of_nhds]; rfl)
    filter_upwards [hG.continuous.continuousAt.preimage_mem_nhds (h0.symm ▸ hF0)] with y hy
    change rayStretch σ a L (G y) = G y at hy
    rw [hFG] at hy
    exact hy.symm
  · obtain ⟨h1, h2⟩ := hδnear z hz
    have h0 : G z ≠ 0 := fun e => by
      rw [e, norm_zero] at h1
      norm_num at h1
      linarith
    conv_rhs => rw [← hFG z, hFn _ h0, stretchRadius, h2]
    ring

end Kirby.ExoticTrace
