/-
The functions of tail integrals of the weights of the spectral flow, by their transforms.
-/
import Canon.Lemmas.Analysis.TailIntegralTransform
import Canon.Lemmas.FurtherTheory.BandLimitedPart
import Canon.Lemmas.Quantum.Lattice.Weights

/-!
# The functions of tail integrals by their transforms

The function of tail integrals of a weight at a gap has the transform `i / ω` outside the gap.
Conversely an integrable function with this transform that decays faster than every inverse power is
almost everywhere the function of tail integrals of a weight with all moments.

* `FurtherTheory.integral_filter_mul_exp`: the transform, by parts.
* `FurtherTheory.exists_isWeight_moments`: weights with all moments exist.
* `FurtherTheory.exists_isWeight_ae_eq`: the converse.
* `FurtherTheory.IsTailFilter`, `FurtherTheory.isTailFilter_iff`: the functions with this decay.
-/

open MeasureTheory Filter Asymptotics Set Topology
open Quantum

namespace FurtherTheory

/-- The function of an integrable `w` has the transform `i (∫ w - ŵ) / ω` where it is integrable:
integration by parts, without a moment of `w`. -/
theorem integral_filter_mul_exp {w : ℝ → ℝ} (hw : Integrable w)
    (hW : Integrable (SpectralFlow.filter w)) {ω : ℝ} (hω : ω ≠ 0) :
    ∫ t, (SpectralFlow.filter w t : ℂ) * Complex.exp (Complex.I * ω * t) =
      Complex.I / ω * ((∫ t, w t : ℝ) -
        ∫ t, (w t : ℂ) * Complex.exp (Complex.I * ω * t)) := by
  set e : ℝ → ℂ := fun t => Complex.exp (Complex.I * ω * t) with he
  have hec : Continuous e := by fun_prop
  have hnorm : ∀ t, ‖e t‖ = 1 := fun t => by simp [he, Complex.norm_exp]
  have hint : ∀ {f : ℝ → ℝ}, Integrable f → Integrable fun t => (f t : ℂ) * e t := fun hf =>
    (hf.ofReal (𝕜 := ℂ)).mul_bdd hec.aestronglyMeasurable (.of_forall fun t => (hnorm t).le)
  have hI : Complex.I * (ω : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hω)
  -- positive times
  have hpos : ∫ t in Ioi (0 : ℝ), (SpectralFlow.filter w t : ℂ) * e t =
      ∫ u in Ioi (0 : ℝ), (w u : ℂ) * ((e u - 1) / (Complex.I * ω)) := by
    refine tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 (hint hW).integrableOn
      tendsto_id) ((tendsto_integral_tail_mul_exp hw hω).congr' ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    simp only [id_eq]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hT] at ht
    simp [SpectralFlow.filter, ht.1, he]
  -- negative times
  have hneg : ∫ t in Iic (0 : ℝ), (SpectralFlow.filter w t : ℂ) * e t =
      -∫ u in Iic (0 : ℝ), (w u : ℂ) * ((e u - 1) / -(Complex.I * ω)) := by
    have hlim := tendsto_integral_tail_mul_exp (w := fun u => w (-u)) hw.comp_neg (neg_ne_zero.2 hω)
    have h0 : ∫ u in Ioi (0 : ℝ), ((w (-u) : ℝ) : ℂ) *
        ((Complex.exp (Complex.I * ((-ω : ℝ) : ℂ) * u) - 1) / (Complex.I * ((-ω : ℝ) : ℂ))) =
        ∫ u in Iic (0 : ℝ), (w u : ℂ) * ((e u - 1) / -(Complex.I * ω)) := by
      rw [← neg_zero, ← integral_comp_neg_Ioi]
      simp [he]
    rw [h0] at hlim
    have hWn : Integrable fun t => (SpectralFlow.filter w (-t) : ℂ) * e (-t) := (hint hW).comp_neg
    rw [← neg_zero, ← integral_comp_neg_Ioi (0 : ℝ) fun t => (SpectralFlow.filter w t : ℂ) * e t,
      neg_zero]
    refine tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hWn.integrableOn
      tendsto_id) (hlim.neg.congr' ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    rw [← intervalIntegral.integral_neg, id_eq]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with t ht ht'
    rw [uIoc_of_le hT] at ht'
    have e1 : ∫ u in Ioi t, w (-u) = ∫ u in Iic (-t), w u := integral_comp_neg_Ioi t w
    simp [SpectralFlow.filter, ht'.1.not_ge, e1, he]
  rw [← intervalIntegral.integral_Iic_add_Ioi (hint hW).integrableOn (hint hW).integrableOn
    (b := (0 : ℝ)), hneg, hpos]
  have hg : Integrable fun u => (w u : ℂ) * ((e u - 1) / (Complex.I * ω)) := by
    have := ((hint hw).sub (hw.ofReal (𝕜 := ℂ))).div_const (Complex.I * ω)
    refine this.congr (.of_forall fun u => ?_)
    show ((w u : ℂ) * e u - (w u : ℂ)) / (Complex.I * ω) = _
    ring
  rw [← integral_neg]
  simp only [div_neg, mul_neg, neg_neg]
  rw [intervalIntegral.integral_Iic_add_Ioi hg.integrableOn hg.integrableOn,
    ← integral_complex_ofReal]
  have hsplit : (fun u => (w u : ℂ) * ((e u - 1) / (Complex.I * ω))) =
      fun u => ((w u : ℂ) * e u - (w u : ℂ)) * (Complex.I * ω)⁻¹ := funext fun u => by ring
  rw [hsplit, integral_mul_const,
    show (∫ u, ((w u : ℂ) * e u - (w u : ℂ))) = (∫ u, (w u : ℂ) * e u) - ∫ u, (w u : ℂ) from
      integral_sub (hint hw) (hw.ofReal (𝕜 := ℂ))]
  rw [← sub_eq_zero]
  field_simp
  ring_nf
  simp only [he]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The tail integrals of an integrable function are measurable. -/
theorem aestronglyMeasurable_filter {w : ℝ → ℝ} (hw : Integrable w) :
    AEStronglyMeasurable (SpectralFlow.filter w) volume := by
  refine AEStronglyMeasurable.congr (f := fun t => Set.piecewise (Set.Ici (0 : ℝ))
    (fun t => (∫ u, w u) - ∫ u in Set.Iic t, w u) (fun t => -∫ u in Set.Iic t, w u) t) ?_
    (.of_forall fun t => ?_)
  · have hc : Continuous fun t : ℝ => ∫ u in Set.Iic t, w u :=
      continuous_iff_continuousAt.2 fun x => by
        have h : (fun t : ℝ => ∫ u in Set.Iic t, w u) =
            fun t => (∫ u in Set.Iic (0 : ℝ), w u) + ∫ u in (0 : ℝ)..t, w u := funext fun t =>
          eq_add_of_sub_eq' (intervalIntegral.integral_Iic_sub_Iic hw.integrableOn hw.integrableOn)
        rw [h]
        exact (continuous_const.add (hw.continuous_primitive 0)).continuousAt
    exact (Measurable.piecewise measurableSet_Ici (continuous_const.sub hc).measurable
      hc.neg.measurable).aestronglyMeasurable
  · simp only [Set.piecewise, Set.mem_Ici, SpectralFlow.filter]
    split_ifs
    · rw [← Set.compl_Iic, setIntegral_compl measurableSet_Iic hw]
    · rfl

/-- A function that decays faster than every inverse power lies below a constant times one of them
outside some bounded set. -/
theorem exists_forall_abs_le_inv_pow {W : ℝ → ℝ} {n : ℕ}
    (h : W =O[cocompact ℝ] fun t => (|t| ^ n)⁻¹) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ t, r < |t| → |W t| ≤ C * (|t| ^ n)⁻¹ := by
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨K, hK, hKC⟩ := mem_cocompact.1 hC
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨|r| + 1, |C|, by positivity, abs_nonneg C, fun t ht => ?_⟩
  have := hKC (fun hmem => by
    have := hr hmem
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    linarith [le_abs_self r] : t ∉ K)
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_inv, abs_pow, abs_abs] at this
  exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))

/-- An integrable function that decays faster than every inverse power has all moments. -/
theorem integrable_pow_mul_of_isBigO {W : ℝ → ℝ} (hW : Integrable W)
    (h : ∀ n : ℕ, W =O[cocompact ℝ] fun t => (|t| ^ n)⁻¹) (k : ℕ) :
    Integrable fun t : ℝ => |t| ^ k * |W t| := by
  obtain ⟨r, C, hr, hC, hrC⟩ := exists_forall_abs_le_inv_pow (h (k + 2))
  refine Integrable.mono' ((hW.norm.const_mul ((r + 1) ^ k)).add
    (integrable_inv_one_add_sq.const_mul (C * (1 + (r ^ 2)⁻¹))))
    (((continuous_abs.pow k).aestronglyMeasurable).mul hW.aestronglyMeasurable.norm)
    (.of_forall fun t => ?_)
  simp only [Pi.add_apply, norm_mul, norm_pow, Real.norm_eq_abs, abs_abs]
  rcases le_or_gt |t| r with ht | ht
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    gcongr
    linarith
  · have ht0 : 0 < |t| := hr.trans ht
    refine le_add_of_nonneg_of_le (by positivity) ?_
    calc |t| ^ k * |W t| ≤ |t| ^ k * (C * (|t| ^ (k + 2))⁻¹) :=
          mul_le_mul_of_nonneg_left (hrC t ht) (by positivity)
      _ = C * (t ^ 2)⁻¹ := by rw [← sq_abs t]; field_simp; ring
      _ ≤ C * (1 + (r ^ 2)⁻¹) * (1 + t ^ 2)⁻¹ := by
          have h2 : r ^ 2 ≤ t ^ 2 := by rw [← sq_abs t]; gcongr
          have h3 : 0 < t ^ 2 := by rw [← sq_abs t]; positivity
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hC
          rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ h3 (by positivity)]
          have : 1 ≤ (r ^ 2)⁻¹ * t ^ 2 := by
            rwa [inv_mul_eq_div, one_le_div (by positivity)]
          linarith

/-- The tail integrals of a function with all moments are integrable and decay faster than every
inverse power. -/
theorem integrable_filter_of_moments {w : ℝ → ℝ} (hw : Integrable w)
    (hm : ∀ n : ℕ, Integrable fun t => |t| ^ n * |w t|) :
    Integrable (SpectralFlow.filter w) ∧
      ∀ n : ℕ, SpectralFlow.filter w =O[cocompact ℝ] fun t => (|t| ^ n)⁻¹ := by
  refine ⟨Integrable.mono' (integrable_inv_one_add_sq.const_mul
    ((∫ u, |u| ^ 0 * |w u|) + ∫ u, |u| ^ 2 * |w u|)) (aestronglyMeasurable_filter hw)
      (.of_forall fun t => ?_), fun n => IsBigO.of_bound (∫ u, |u| ^ n * |w u|) ?_⟩
  · have h0 := abs_pow_mul_filter_le hw 0 (hm 0) t
    have h2 := abs_pow_mul_filter_le hw 2 (hm 2) t
    rw [sq_abs] at h2
    rw [pow_zero, one_mul] at h0
    rw [Real.norm_eq_abs, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    nlinarith
  · filter_upwards [(tendsto_norm_cocompact_atTop (E := ℝ)).eventually (eventually_gt_atTop 0)]
      with t ht
    rw [Real.norm_eq_abs] at ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_pow, abs_abs, ← div_eq_mul_inv,
      le_div_iff₀' (pow_pos ht n)]
    exact abs_pow_mul_filter_le hw n (hm n) t

/-- The function `W` is almost everywhere the tail integrals of a weight at the gap `γ` and decays
faster than every inverse power. -/
abbrev IsTailFilter (γ : ℝ) (W : ℝ → ℝ) : Prop :=
  (∃ w, SpectralFlow.IsWeight γ w ∧ W =ᵐ[volume] SpectralFlow.filter w) ∧
    ∀ n : ℕ, W =O[cocompact ℝ] fun t => (|t| ^ n)⁻¹

variable {γ : ℝ} (hγ : 0 < γ)
include hγ

/-- The function of tail integrals of a weight has the transform `i / ω` outside the gap. -/
theorem integral_filter_mul_exp_of_isWeight {w : ℝ → ℝ} (hw : SpectralFlow.IsWeight γ w)
    (hW : Integrable (SpectralFlow.filter w)) {ω : ℝ} (hω : γ ≤ |ω|) :
    ∫ t, (SpectralFlow.filter w t : ℂ) * Complex.exp (Complex.I * ω * t) = Complex.I / ω := by
  have hω0 : ω ≠ 0 := fun e => by rw [e, abs_zero] at hω; linarith
  have hzero : ∫ t, (w t : ℂ) * Complex.exp (Complex.I * ω * t) = 0 := by
    rw [← hw.fourier_eq_zero (-ω) (by rwa [abs_neg])]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp
  rw [integral_filter_mul_exp hw.integrable hW hω0, hzero, hw.integral_eq_one]
  simp

/-- Every gap has a weight with all moments. -/
theorem exists_isWeight_moments : ∃ w : ℝ → ℝ, SpectralFlow.IsWeight γ w ∧
    ∀ n : ℕ, Integrable fun t => |t| ^ n * |w t| := by
  obtain ⟨w, hw, -, K, -, η, hη, hdec⟩ := SpectralFlow.exists_isWeight hγ
  exact ⟨w, hw, LatticeDynamics.integrable_pow_mul_of_abs_le_exp hη hw.integrable.aestronglyMeasurable
    fun t => SpectralFlow.exp_neg_mul_div_log_sq η |t| ▸ hdec t⟩

/-- **The converse.** An integrable function with transform `i / ω` outside the gap that decays
faster than every inverse power is almost everywhere the function of tail integrals of a weight with
all moments. -/
theorem exists_isWeight_ae_eq {W : ℝ → ℝ} (hW : Integrable W)
    (hdec : ∀ n : ℕ, W =O[cocompact ℝ] fun t => (|t| ^ n)⁻¹)
    (htr : ∀ ω : ℝ, γ ≤ |ω| →
      ∫ t, (W t : ℂ) * Complex.exp (Complex.I * ω * t) = Complex.I / ω) :
    ∃ w : ℝ → ℝ, SpectralFlow.IsWeight γ w ∧ (∀ n : ℕ, Integrable fun t => |t| ^ n * |w t|) ∧
      W =ᵐ[volume] SpectralFlow.filter w := by
  obtain ⟨w₀, hw₀, hm₀⟩ := exists_isWeight_moments hγ
  obtain ⟨hF, hFdec⟩ := integrable_filter_of_moments hw₀.integrable hm₀
  have hexp : ∀ {f : ℝ → ℝ}, Integrable f → ∀ ω : ℝ,
      Integrable fun t : ℝ => (f t : ℂ) * Complex.exp (Complex.I * ω * t) := fun hf ω =>
    (hf.ofReal (𝕜 := ℂ)).mul_bdd
      (by fun_prop : Continuous fun t : ℝ => Complex.exp (Complex.I * ω * t)).aestronglyMeasurable
      (.of_forall fun t => (by simp [Complex.norm_exp] : ‖Complex.exp (Complex.I * ω * t)‖ ≤ 1))
  obtain ⟨u, hu, hum, hu1, hu0, hae⟩ := exists_filter_eq_of_bandLimited hγ
    (g := fun t => SpectralFlow.filter w₀ t - W t) (hF.sub hW)
    (integrable_pow_mul_of_isBigO (hF.sub hW) fun n => (hFdec n).sub (hdec n)) fun ω hω => by
      simp only [Complex.ofReal_sub, sub_mul]
      rw [integral_sub (hexp hF ω) (hexp hW ω), integral_filter_mul_exp_of_isWeight hγ hw₀ hF hω,
        htr ω hω, sub_self]
  refine ⟨fun t => w₀ t - u t, ⟨hw₀.integrable.sub hu, ?_, fun ω hω => ?_⟩, fun n => ?_, ?_⟩
  · rw [integral_sub hw₀.integrable hu, hw₀.integral_eq_one, hu1, sub_zero]
  · have e : ∀ t : ℝ, Complex.exp (-(Complex.I * ω * t)) =
        Complex.exp (Complex.I * ((-ω : ℝ) : ℂ) * t) := fun t => by push_cast; ring_nf
    have h1 := hw₀.fourier_eq_zero ω hω
    simp only [e] at h1 ⊢
    simp only [Complex.ofReal_sub, sub_mul]
    rw [integral_sub (hexp hw₀.integrable _) (hexp hu _), h1, hu0 _ (by rwa [abs_neg]), sub_self]
  · refine Integrable.mono' ((hm₀ n).add (hum n))
      (((continuous_abs.pow n).aestronglyMeasurable).mul
        (hw₀.integrable.sub hu).aestronglyMeasurable.norm) (.of_forall fun t => ?_)
    simp only [Pi.add_apply, norm_mul, norm_pow, Real.norm_eq_abs, abs_abs]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
  · filter_upwards [hae] with t ht
    rw [filter_sub hw₀.integrable hu, ← ht, sub_sub_cancel]

/-- **The functions of tail integrals by their transforms.** Those that decay faster than every
inverse power are, up to null sets, the integrable functions with this decay and the transform
`i / ω` outside the gap. -/
theorem isTailFilter_iff {W : ℝ → ℝ} :
    IsTailFilter γ W ↔ Integrable W ∧ (∀ n : ℕ, W =O[cocompact ℝ] fun t => (|t| ^ n)⁻¹) ∧
      ∀ ω : ℝ, γ ≤ |ω| → ∫ t, (W t : ℂ) * Complex.exp (Complex.I * ω * t) = Complex.I / ω := by
  refine ⟨fun ⟨⟨w, hw, hae⟩, hdec⟩ => ?_, fun ⟨hW, hdec, htr⟩ => ?_⟩
  · have hF : Integrable (SpectralFlow.filter w) := by
      obtain ⟨r, C, hr, hC, hrC⟩ := exists_forall_abs_le_inv_pow (hdec 2)
      refine Integrable.mono' (integrable_inv_one_add_sq.const_mul
        ((1 + r ^ 2) * (∫ u, |w u|) + C * (1 + (r ^ 2)⁻¹)))
        (aestronglyMeasurable_filter hw.integrable) ?_
      filter_upwards [hae] with t ht
      have h0 := abs_pow_mul_filter_le hw.integrable 0 (by simpa using hw.integrable.abs) t
      simp only [pow_zero, one_mul] at h0
      have hI : 0 ≤ ∫ u, |w u| := integral_nonneg fun u => abs_nonneg _
      rw [Real.norm_eq_abs, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      rcases le_or_gt |t| r with htr | htr
      · have : t ^ 2 ≤ r ^ 2 := by rw [← sq_abs t]; gcongr
        have h1 : 0 ≤ C * (1 + (r ^ 2)⁻¹) := by positivity
        nlinarith [mul_le_mul h0 (add_le_add_right this 1) (by positivity) hI]
      · have h2 := hrC t htr
        rw [ht, sq_abs] at h2
        have h3 : 0 < t ^ 2 := by rw [← sq_abs t]; have := hr.trans htr; positivity
        have h4 : r ^ 2 ≤ t ^ 2 := by rw [← sq_abs t]; gcongr
        have h5 : (t ^ 2)⁻¹ ≤ (r ^ 2)⁻¹ := inv_anti₀ (by positivity) h4
        calc |SpectralFlow.filter w t| * (1 + t ^ 2) ≤ C * (t ^ 2)⁻¹ * (1 + t ^ 2) := by gcongr
          _ = C * (1 + (t ^ 2)⁻¹) := by
              rw [mul_assoc, mul_add, mul_one, inv_mul_cancel₀ h3.ne', add_comm]
          _ ≤ C * (1 + (r ^ 2)⁻¹) := by gcongr
          _ ≤ _ := le_add_of_nonneg_left (by positivity)
    refine ⟨hF.congr hae.symm, hdec, fun ω hω => ?_⟩
    rw [← integral_filter_mul_exp_of_isWeight hγ hw hF hω]
    exact integral_congr_ae (hae.mono fun t ht => by simp only [ht])
  · obtain ⟨w, hw, -, hae⟩ := exists_isWeight_ae_eq hγ hW hdec htr
    exact ⟨⟨w, hw, hae⟩, hdec⟩

/-- Every gap has such a function. -/
theorem exists_isTailFilter : ∃ W, IsTailFilter γ W := by
  obtain ⟨w, hw, hm⟩ := exists_isWeight_moments hγ
  exact ⟨_, ⟨w, hw, .rfl⟩, (integrable_filter_of_moments hw.integrable hm).2⟩

end FurtherTheory
