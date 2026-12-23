/-
The continuous representatives of the sections of the half plane with marked points.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.QuasilinearMap
import Canon.Lemmas.FloerAnalysis.LP.MorreyLimit
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Estimate

/-!
# Representatives of sections

The part of the half plane near a point, at half its scale, is convex, its area is comparable to the
square of the scale, and the scale and the weight vary there by bounded factors.  So Morrey's
estimate bounds the values of a test map and their differences by the norm of its jet, with a
constant that depends on the slope of the weight alone.  Sections are limits of test maps, uniformly
with the weight, so that they have continuous representatives with the same bounds.

## Main results

* `ScaledHalfPlane.exists_representative`: the representative and its bounds.
* `ScaledHalfPlane.exists_jets`: for a weight bounded below the sections are jets in the sense of
  the quasilinear calculus.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
open KnotContact (upperHalf)
open FloerAnalysis

noncomputable section

namespace ScaledHalfPlane

variable {d : ℕ} {X : Finset ℂ} {M : ℝ} {w : ℂ → ℝ} {F : ℝ → Submodule ℝ (Fin d → ℂ)}
  {z : ℂ}

/-- The part of the half plane about a point at half the scale. -/
def nearby (X : Finset ℂ) (z : ℂ) : Set ℂ :=
  upperHalf ∩ Metric.closedBall z (scale X z / 2)

theorem convex_nearby : Convex ℝ (nearby X z) :=
  convex_upperHalf.inter (convex_closedBall _ _)

theorem measurableSet_nearby : MeasurableSet (nearby X z) :=
  measurableSet_upperHalf.inter measurableSet_closedBall

theorem nearby_subset (hX : IsMarking X) (hz : z ∈ upperHalf \ X) :
    nearby X z ⊆ upperHalf \ X := fun y hy => ⟨hy.1, fun hyX => by
  have h1 := scale_le (z := z) hyX fun h => hz.2 (h ▸ hyX)
  have h2 := mem_closedBall_iff_norm'.1 hy.2
  linarith [scale_pos hX.1 (z := z) hz.2]⟩

/-- The scale and the weight vary by bounded factors. -/
theorem scale_nearby (hX : IsMarking X) (hz : z ∈ upperHalf \ X) {y : ℂ} (hy : y ∈ nearby X z) :
    scale X z / 2 ≤ scale X y ∧ scale X y ≤ 2 * scale X z := by
  have h := abs_sub_le_iff.1 (abs_scale_sub_le hX.1 hz.2 (nearby_subset hX hz hy).2)
  have h2 := mem_closedBall_iff_norm'.1 hy.2
  have h3 := scale_pos hX.1 (z := z) hz.2
  exact ⟨by linarith, by linarith⟩

theorem IsWeight.le_mul_nearby (hX : IsMarking X) (hw : IsWeight X M w) (hz : z ∈ upperHalf \ X)
    {y : ℂ} (hy : y ∈ nearby X z) : w z ≤ Real.exp |M| * w y := by
  have hy' := nearby_subset hX hz hy
  have h := (hw.rpow (-1)).le_mul hX hz hy.1 (mem_closedBall_iff_norm.1 hy.2)
  rw [abs_neg, abs_one, one_mul, Real.rpow_neg_one, Real.rpow_neg_one] at h
  have h1 := hw.pos z hz
  have h2 := hw.pos y hy'
  rw [← div_eq_mul_inv, le_div_iff₀ h1, inv_mul_le_iff₀ h2, mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (le_abs_self M)) h2.le)

/-- Norms over a small part of the half plane in terms of those for the marked points. -/
theorem eLpNorm_nearby_le (hX : IsMarking X) (hw : IsWeight X M w) (hz : z ∈ upperHalf \ X)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℂ → E) :
    eLpNorm g 4 (volume.restrict (nearby X z)) ≤
      ENNReal.ofReal (2 * √(scale X z) * Real.exp |M| / w z) * eLpNorm g 4 (area X w) := by
  rw [eLpNorm_area hX hw]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ 4).trans (mul_le_mul_right
    (eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl)) _)
  filter_upwards [ae_restrict_mem measurableSet_nearby] with y hy
  have hy' := nearby_subset hX hz hy
  have h1 := hw.pos z hz
  have h2 := hw.pos y hy'
  have h3 := scale_pos hX.1 (z := z) hz.2
  have h4 := Real.sqrt_pos.2 (scale_pos hX.1 (z := y) hy'.2)
  have h5 : √(scale X y) ≤ 2 * √(scale X z) := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith [(scale_nearby hX hz hy).2])
  have h6 := hw.le_mul_nearby hX hz hy
  rw [norm_smul, Real.norm_of_nonneg (mul_pos h2 (inv_pos.2 h4)).le, ← mul_assoc]
  refine le_mul_of_one_le_left (norm_nonneg _) ?_
  rw [div_mul_eq_mul_div, one_le_div h1]
  calc w z ≤ Real.exp |M| * w y := h6
    _ = √(scale X y) * Real.exp |M| * (w y * (√(scale X y))⁻¹) := by
      field_simp
    _ ≤ 2 * √(scale X z) * Real.exp |M| * (w y * (√(scale X y))⁻¹) := by gcongr

/-- The small parts of the half plane are as large as the scale says. -/
theorem volume_nearby_rpow_le (hX : IsMarking X) (hz : z ∈ upperHalf \ X) :
    volume (nearby X z) ≠ 0 ∧
      volume (nearby X z) ^ (-(1 / (4 : ℝ≥0∞).toReal)) ≤ ENNReal.ofReal (2 / √(scale X z)) := by
  have hr := scale_pos hX.1 (z := z) hz.2
  set r := scale X z
  have hsub : Metric.ball (z + (r / 4 : ℝ) * Complex.I) (r / 4) ⊆ nearby X z := fun y hy => by
    rw [mem_ball_iff_norm] at hy
    refine ⟨?_, mem_closedBall_iff_norm.2 ?_⟩
    · have h := (abs_le.1 ((Complex.abs_im_le_norm _).trans hy.le)).1
      have hz' : 0 ≤ z.im := hz.1
      simp at h
      show 0 ≤ y.im
      linarith
    · have h : y - z = (y - (z + (r / 4 : ℝ) * Complex.I)) + (r / 4 : ℝ) * Complex.I := by ring
      rw [h]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
  have hle : ENNReal.ofReal ((r / 4) ^ 2) ≤ volume (nearby X z) := by
    refine le_trans ?_ (measure_mono hsub)
    rw [Complex.volume_ball, ENNReal.ofReal_pow (by positivity)]
    exact le_mul_of_one_le_right' (by
      rw [← ENNReal.coe_one, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_one,
        NNReal.coe_real_pi]
      linarith [Real.pi_gt_three])
  refine ⟨(lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by positivity)) hle).ne', ?_⟩
  have h4 : ENNReal.ofReal (√r / 2) ≤ volume (nearby X z) ^ (1 / (4 : ℝ≥0∞).toReal) := by
    refine le_of_eq_of_le ?_ (ENNReal.rpow_le_rpow hle (by positivity))
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    congr 1
    have h : (r / 4) ^ 2 = (√r / 2) ^ 4 := by
      rw [div_pow (√r), show √r ^ 4 = (√r ^ 2) ^ 2 by ring, Real.sq_sqrt hr.le]
      ring
    rw [h, one_div, ENNReal.toReal_ofNat]
    exact (Real.pow_rpow_inv_natCast (n := 4) (by positivity) (by norm_num)).symm
  rw [ENNReal.rpow_neg]
  refine (ENNReal.inv_le_inv.2 h4).trans_eq ?_
  rw [← ENNReal.ofReal_inv_of_pos (by positivity), inv_div]

/-- The derivative of a map in terms of its scaled jet. -/
theorem norm_fderivWithin_le (hX : IsMarking X) (v : ℂ → Fin d → ℂ) (hz : z ∈ upperHalf \ X) :
    scale X z * ‖fderivWithin ℝ v upperHalf z‖ ≤ 2 * ‖jet X v z‖ := by
  have hr := scale_pos hX.1 (z := z) hz.2
  rw [← le_div_iff₀' hr]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
  have he : fderivWithin ℝ v upperHalf z e = e.re • fderivWithin ℝ v upperHalf z 1 +
      e.im • fderivWithin ℝ v upperHalf z Complex.I := by
    conv_lhs => rw [← Complex.re_add_im e]
    rw [map_add, ← map_smul, ← map_smul, Complex.real_smul, Complex.real_smul, mul_one]
  have h : ∀ a : ℝ, |a| ≤ ‖e‖ → ∀ b : Fin d → ℂ, ‖scale X z • b‖ ≤ ‖jet X v z‖ →
      ‖a • b‖ ≤ ‖jet X v z‖ / scale X z * ‖e‖ := fun a ha b hb => by
    rw [norm_smul, Real.norm_of_nonneg hr.le, ← le_div_iff₀' hr] at hb
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul hb ha (abs_nonneg _) (by positivity)
  have hj : ‖(jet X v z).2‖ ≤ ‖jet X v z‖ := norm_snd_le _
  rw [he]
  refine (norm_add_le_of_le
    (h _ (Complex.abs_re_le_norm e) _ ((norm_fst_le (jet X v z).2).trans hj))
    (h _ (Complex.abs_im_le_norm e) _ ((norm_snd_le (jet X v z).2).trans hj))).trans_eq ?_
  ring

/-- **Morrey at the scale**, for test maps. -/
theorem IsTest.norm_le_nearby (hX : IsMarking X) (hw : IsWeight X M w) {v : ℂ → Fin d → ℂ}
    (hv : IsTest X F v) {ζ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) 4 (area X w)}
    (hζ : ζ =ᵐ[area X w] jet X v) (hz : z ∈ upperHalf \ X) {y y' : ℂ} (hy : y ∈ nearby X z)
    (hy' : y' ∈ nearby X z) :
    w z * ‖v y‖ ≤ 36 * Real.exp |M| * ‖ζ‖ ∧
      w z * ‖v y' - v y‖ ≤ 128 * Real.exp |M| * √(‖y' - y‖ / scale X z) * ‖ζ‖ := by
  have hr := scale_pos hX.1 (z := z) hz.2
  set r := scale X z
  have hwz := hw.pos z hz
  set κ : ℝ := 2 * √r * Real.exp |M| / w z
  have hκ : 0 < κ := by positivity
  obtain ⟨h0, hvol⟩ := volume_nearby_rpow_le hX hz
  change _ ≤ ENNReal.ofReal (2 / √r) at hvol
  have hR : ∀ x ∈ nearby X z, ∀ y ∈ nearby X z, ‖y - x‖ ≤ r := fun x hx y hy => by
    have h1 := mem_closedBall_iff_norm.1 hx.2
    have h2 := mem_closedBall_iff_norm.1 hy.2
    have h3 := norm_sub_le_norm_sub_add_norm_sub y z x
    rw [norm_sub_rev z x] at h3
    linarith
  have hd : ∀ x ∈ nearby X z, HasFDerivWithinAt v (fderivWithin ℝ v upperHalf x) (nearby X z) x :=
    fun x hx => ((hv.contDiffOn.differentiableOn (by simp) x hx.1).hasFDerivWithinAt).mono
      inter_subset_left
  have hc : ContinuousOn (fderivWithin ℝ v upperHalf) (nearby X z) :=
    (hv.contDiffOn.continuousOn_fderivWithin uniqueDiffOn_upperHalf (by simp)).mono
      inter_subset_left
  have hJ : eLpNorm (jet X v) 4 (area X w) = ENNReal.ofReal ‖ζ‖ := by
    rw [← eLpNorm_congr_ae hζ, ofReal_norm, Lp.enorm_def]
  have hn1 : eLpNorm v 4 (volume.restrict (nearby X z)) ≤ ENNReal.ofReal (κ * ‖ζ‖) := by
    rw [ENNReal.ofReal_mul hκ.le, ← hJ]
    exact (eLpNorm_nearby_le hX hw hz v).trans (mul_le_mul_right
      (eLpNorm_mono fun x => norm_fst_le (jet X v x)) _)
  have hn2 : eLpNorm (fderivWithin ℝ v upperHalf) 4 (volume.restrict (nearby X z)) ≤
      ENNReal.ofReal (4 / r * (κ * ‖ζ‖)) := by
    have h : eLpNorm (fderivWithin ℝ v upperHalf) 4 (volume.restrict (nearby X z)) ≤
        ENNReal.ofReal (4 / r) * eLpNorm (jet X v) 4 (volume.restrict (nearby X z)) := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ 4
      filter_upwards [ae_restrict_mem measurableSet_nearby] with x hx
      have h1 := norm_fderivWithin_le hX v (nearby_subset hX hz hx)
      have h2 := (scale_nearby hX hz hx).1
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]
      nlinarith [norm_nonneg (fderivWithin ℝ v upperHalf x)]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hκ.le, ← hJ]
    exact h.trans (mul_le_mul_right (eLpNorm_nearby_le hX hw hz _) _)
  have h4 : (4 : ℝ≥0∞).toReal = 4 := ENNReal.toReal_ofNat 4
  have hrank : ((Module.finrank ℝ ℂ : ℕ) : ℝ) = 2 := by simp
  have hlt : (Module.finrank ℝ ℂ : ℝ) < (4 : ℝ≥0∞).toReal := by
    rw [h4, hrank]
    norm_num
  constructor
  · have h := (enorm_le_eLpNorm_morrey (μ := volume) (p := 4) convex_nearby measurableSet_nearby hR
      (by norm_num) (by norm_num) hlt h0 hd hc hy).trans (mul_le_mul' hvol
        (add_le_add hn1 (mul_le_mul_right hn2 _)))
    rw [h4, hrank, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    refine (mul_le_mul_of_nonneg_left h hwz.le).trans_eq ?_
    simp only [κ]
    field_simp
    ring
  · have h := (enorm_sub_le_eLpNorm_morrey (μ := volume) (p := 4) convex_nearby measurableSet_nearby
      hR (by norm_num) (by norm_num) hlt h0 hd hc hy hy').trans (mul_le_mul'
        (mul_le_mul_right hvol _) hn2)
    rw [h4, hrank, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity),
      show (2 / 4 : ℝ) = 1 / 2 by norm_num, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
    refine (mul_le_mul_of_nonneg_left h hwz.le).trans_eq ?_
    rw [Real.sqrt_div (norm_nonneg _)]
    simp only [κ]
    have hs : r = √r * √r := (Real.mul_self_sqrt hr.le).symm
    have hs' := Real.sqrt_pos.2 hr
    generalize √r = s at *
    rw [hs]
    field_simp
    ring

/-- The jets of test maps subtract. -/
theorem IsTest.ae_sub {v v' : ℂ → Fin d → ℂ} (hv : IsTest X F v) (hv' : IsTest X F v')
    {ζ ζ' : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) 4 (area X w)}
    (h : ζ =ᵐ[area X w] jet X v) (h' : ζ' =ᵐ[area X w] jet X v') :
    (ζ - ζ' : Lp _ 4 (area X w)) =ᵐ[area X w] jet X (v - v') := by
  filter_upwards [Lp.coeFn_sub ζ ζ', h, h', ae_mem_area X w] with z hs h h' hz
  rw [hs, Pi.sub_apply, h, h', sub_eq_add_neg v, ← neg_one_smul ℝ v',
    jet_add hv.contDiffOn (hv'.smul (-1)).contDiffOn hz.1, jet_smul hv'.contDiffOn _ hz.1,
    neg_one_smul, sub_eq_add_neg]

/-- **The representative** of a section: continuous off the marked points, with the right boundary
values, bounded by the norm over the weight, Hölder continuous at the scale, and small near infinity
and the marked points; the constant does not depend on the position of these. -/
theorem exists_representative (d N : ℕ) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : Finset ℂ) (w : ℂ → ℝ), IsMarking X → X.card ≤ N → IsWeight X M w →
      ∀ (F : ℝ → Submodule ℝ (Fin d → ℂ)) (ξ : sections X w F), ∃ v : ℂ → Fin d → ℂ,
        ContinuousOn v (upperHalf \ X) ∧ (∀ s : ℝ, (s : ℂ) ∉ X → v s ∈ F s) ∧
        (fun z => (ξ.1 z).1) =ᵐ[area X w] v ∧
        (∀ z ∈ upperHalf \ X, w z * ‖v z‖ ≤ C * ‖ξ‖) ∧
        (∀ z ∈ upperHalf \ X, ∀ z' ∈ upperHalf, ‖z' - z‖ ≤ scale X z / 4 →
          w z * ‖v z' - v z‖ ≤ C * √(‖z' - z‖ / scale X z) * ‖ξ‖) ∧
        ∀ ε > 0, ∃ K ⊆ upperHalf \ X, IsCompact K ∧ ∀ z ∈ upperHalf \ X, z ∉ K →
          w z * ‖v z‖ ≤ ε := by
  refine ⟨128 * Real.exp |M|, by positivity, fun X w hX _ hw F ξ => ?_⟩
  obtain ⟨ζ, hζ, hlim⟩ := mem_closure_iff_seq_limit.1 ξ.2
  choose v hv he using fun n => exists_isTest_of_mem_span (hζ n)
  have hmem : ∀ z ∈ upperHalf \ X, z ∈ nearby X z := fun z hz =>
    ⟨hz.1, Metric.mem_closedBall_self (half_pos (scale_pos hX.1 hz.2)).le⟩
  have hle : 36 * Real.exp |M| ≤ 128 * Real.exp |M| := by gcongr; norm_num
  have hsub : ∀ z ∈ upperHalf \ X, ∀ n m,
      w z * ‖v n z - v m z‖ ≤ 128 * Real.exp |M| * ‖ζ n - ζ m‖ := fun z hz n m =>
    (((hv n).sub (hv m)).norm_le_nearby hX hw ((hv n).ae_sub (hv m) (he n) (he m)) hz (hmem z hz)
      (hmem z hz)).1.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
  have hex : ∀ z, ∃ l, z ∈ upperHalf \ X → Tendsto (fun n => v n z) atTop (𝓝 l) := fun z => by
    by_cases hz : z ∈ upperHalf \ X
    · have hc : CauchySeq fun n => v n z := by
        refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
        have hwz := hw.pos z hz
        obtain ⟨n, hn⟩ := Metric.cauchySeq_iff'.1 hlim.cauchySeq (w z * ε / (128 * Real.exp |M|))
          (by positivity)
        refine ⟨n, fun m hm => ?_⟩
        have h1 := hn m hm
        rw [dist_eq_norm, lt_div_iff₀' (by positivity)] at h1
        rw [dist_eq_norm]
        exact lt_of_mul_lt_mul_left ((hsub z hz m n).trans_lt h1) hwz.le
      exact (cauchySeq_tendsto_of_complete hc).imp fun _ h _ => h
    · exact ⟨0, fun h => absurd h hz⟩
  choose u hu using hex
  have hu_sub : ∀ z ∈ upperHalf \ X, ∀ n,
      w z * ‖v n z - u z‖ ≤ 128 * Real.exp |M| * ‖ζ n - ξ‖ := fun z hz n =>
    le_of_tendsto_of_tendsto' ((tendsto_const_nhds.sub (hu z hz)).norm.const_mul _)
      ((tendsto_const_nhds.sub hlim).norm.const_mul _) fun m => hsub z hz n m
  have hnear : ∀ z ∈ upperHalf \ X, ∀ z' ∈ upperHalf, ‖z' - z‖ ≤ scale X z / 4 →
      z' ∈ nearby X z := fun z hz z' hz' h => ⟨hz', mem_closedBall_iff_norm.2
        (h.trans (by linarith [scale_pos hX.1 (z := z) hz.2]))⟩
  have hhold : ∀ z ∈ upperHalf \ X, ∀ z' ∈ upperHalf, ‖z' - z‖ ≤ scale X z / 4 →
      w z * ‖u z' - u z‖ ≤ 128 * Real.exp |M| * √(‖z' - z‖ / scale X z) * ‖ξ‖ :=
    fun z hz z' hz' h => by
      have hn := hnear z hz z' hz' h
      exact le_of_tendsto_of_tendsto' (((hu z' (nearby_subset hX hz hn)).sub
        (hu z hz)).norm.const_mul _) (hlim.norm.const_mul _) fun n =>
          ((hv n).norm_le_nearby hX hw (he n) hz (hmem z hz) hn).2
  refine ⟨u, fun z hz => ?_, fun s hs => ?_, ?_, fun z hz => ?_, hhold, fun ε hε => ?_⟩
  · have hr := scale_pos hX.1 (z := z) hz.2
    have hwz := hw.pos z hz
    have h0 : Tendsto (fun z' => 128 * Real.exp |M| * √(‖z' - z‖ / scale X z) * ‖ξ‖ / w z)
        (𝓝[upperHalf \ X] z) (𝓝 0) := by
      have h : Continuous fun z' =>
          128 * Real.exp |M| * √(‖z' - z‖ / scale X z) * ‖ξ‖ / w z := by fun_prop
      have h1 := h.continuousWithinAt (s := upperHalf \ X) (x := z)
      simpa [ContinuousWithinAt] using h1
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      ?_ h0)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.closedBall_mem_nhds z (half_pos (half_pos hr)))] with y h h'
    rw [le_div_iff₀' hwz]
    exact hhold z hz y h.1 ((mem_closedBall_iff_norm.1 h').trans (by linarith))
  · have hs' : (s : ℂ) ∈ upperHalf \ X := ⟨(Complex.ofReal_im s).ge, hs⟩
    exact (F s).closed_of_finiteDimensional.mem_of_tendsto (hu s hs')
      (.of_forall fun n => (hv n).boundary s)
  · obtain ⟨ns, hmono, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
    filter_upwards [hns, ae_all_iff.2 he, ae_mem_area X w] with z h1 h2 hz
    exact tendsto_nhds_unique ((continuous_fst.tendsto _).comp h1)
      (((hu z hz).comp hmono.tendsto_atTop).congr fun i => (congrArg Prod.fst (h2 (ns i))).symm)
  · exact le_of_tendsto_of_tendsto' ((hu z hz).norm.const_mul _) (hlim.norm.const_mul _) fun n =>
      ((hv n).norm_le_nearby hX hw (he n) hz (hmem z hz) (hmem z hz)).1.trans
        (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
  · obtain ⟨n, hn⟩ := ((hlim.sub_const (ξ : Lp _ 4 (area X w))).norm.const_mul
      (128 * Real.exp |M|)).eventually_le_const (by simpa using hε) |>.exists
    obtain ⟨K, hK, hKs, hK0⟩ := (hv n).support
    refine ⟨K, hKs, hK, fun z hz hzK => ?_⟩
    have h := (hu_sub z hz n).trans hn
    rwa [hK0 z hz.1 hzK, zero_sub, norm_neg] at h

/-- For a weight that is bounded below the sections are jets in the sense of the quasilinear
calculus. -/
theorem exists_jets (d N : ℕ) (M : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, ∀ (X : Finset ℂ) (w : ℂ → ℝ), IsMarking X → X.card ≤ N → IsWeight X M w →
      (∀ z ∈ upperHalf \ X, κ ≤ w z) → ∀ F : ℝ → Submodule ℝ (Fin d → ℂ),
      ∃ J : GLUB.Jets (area X w) 4 (Fin d → ℂ) (sections X w F), J.supConst ≤ C ∧
        ∀ ξ, (J.val ξ : ℂ → _) =ᵐ[area X w] (fun z => (ξ.1 z).1) ∧
          (J.ds ξ : ℂ → _) =ᵐ[area X w] (fun z => (ξ.1 z).2.1) ∧
          (J.dt ξ : ℂ → _) =ᵐ[area X w] (fun z => (ξ.1 z).2.2) := by
  obtain ⟨C, hC, h⟩ := exists_representative d N M
  refine ⟨C / κ, fun X w hX hN hw hwκ F => ?_⟩
  let E := Fin d → ℂ
  let T (L : E × E × E →L[ℝ] E) : sections X w F →L[ℝ] Lp E 4 (area X w) :=
    (L.compLpL 4 (area X w)).comp (sections X w F).subtypeL
  have hT : ∀ L ξ, T L ξ =ᵐ[area X w] fun z => L (ξ.1 z) := fun L ξ => L.coeFn_compLpL ξ.1
  refine ⟨⟨T (.fst ℝ E (E × E)), T ((ContinuousLinearMap.fst ℝ E E).comp (.snd ℝ E (E × E))),
    T ((ContinuousLinearMap.snd ℝ E E).comp (.snd ℝ E (E × E))), C / κ, by positivity,
    fun ξ => ?_⟩, le_rfl, fun ξ => ⟨hT _ ξ, hT _ ξ, hT _ ξ⟩⟩
  obtain ⟨v, -, -, hv, hb, -⟩ := h X w hX hN hw F ξ
  filter_upwards [hT (.fst ℝ E (E × E)) ξ, hv, ae_mem_area X w] with z h1 h2 hz
  rw [h1, div_mul_eq_mul_div, le_div_iff₀' hκ]
  refine le_trans (mul_le_mul_of_nonneg_right (hwκ z hz) (norm_nonneg _)) ?_
  exact (congrArg (fun x => w z * ‖x‖) h2).trans_le (hb z hz)

end ScaledHalfPlane

end
