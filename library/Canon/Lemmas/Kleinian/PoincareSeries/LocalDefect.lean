/-
Holomorphic functions with little cancellation against a given one are almost multiples of it.
-/
import Canon.Lemmas.Kleinian.PoincareSeries.MeanValue
import Canon.Lemmas.StableMappingClass.Moduli.Charts.FamilyLimit.Averages
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Little cancellation forces proportionality

Fix a holomorphic `ψ` on a connected open set, not identically zero.  The defect of `f` at a
point is `‖f‖` less the component of `f` along `ψ`; it vanishes exactly where `f` is a
non-negative multiple of `ψ`.  If the integral of the defect is small against the integral norm,
then the masses of `f` on two compact sets are nearly in the ratio of those of `ψ`.

## Main results

* `Kleinian.PoincareSeries.eqOn_smul_of_defect_eq_zero`: no defect means a real multiple.
* `Kleinian.PoincareSeries.exists_massRatio_le`: the quantitative form.
-/

open MeasureTheory Metric Set Filter Topology
open scoped Real ComplexConjugate

noncomputable section

namespace Kleinian.PoincareSeries

/-- The defect of `f` against `ψ`: the norm of `f` less its component along `ψ`. -/
def defect (ψ f : ℂ → ℂ) (z : ℂ) : ℝ :=
  ‖f z‖ - (f z * conj (ψ z / (‖ψ z‖ : ℂ))).re

/-- The mass of `f` on a set. -/
def mass (f : ℂ → ℂ) (K : Set ℂ) : ℝ :=
  ∫ z in K, ‖f z‖

theorem norm_phase_le (ψ : ℂ → ℂ) (z : ℂ) : ‖conj (ψ z / (‖ψ z‖ : ℂ))‖ ≤ 1 := by
  rcases eq_or_ne (ψ z) 0 with h | h <;> simp [h]

theorem abs_re_mul_phase_le (ψ : ℂ → ℂ) (z w : ℂ) :
    |(w * conj (ψ z / (‖ψ z‖ : ℂ))).re| ≤ ‖w‖ :=
  (Complex.abs_re_le_norm _).trans <| (norm_mul_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (norm_phase_le ψ z))

/-- The defect is non-negative. -/
theorem defect_nonneg (ψ f : ℂ → ℂ) (z : ℂ) : 0 ≤ defect ψ f z :=
  sub_nonneg.2 ((le_abs_self _).trans (abs_re_mul_phase_le ψ z (f z)))

/-- The defect is at most twice the norm. -/
theorem defect_le (ψ f : ℂ → ℂ) (z : ℂ) : defect ψ f z ≤ 2 * ‖f z‖ := by
  have := abs_le.1 (abs_re_mul_phase_le ψ z (f z))
  unfold defect
  linarith

/-- The defect at a point is `2`-Lipschitz in the value of the function. -/
theorem abs_defect_sub_le (ψ f g : ℂ → ℂ) (z : ℂ) :
    |defect ψ f z - defect ψ g z| ≤ 2 * ‖f z - g z‖ := by
  have h1 := abs_le.1 (abs_norm_sub_norm_le (f z) (g z))
  have h2 := abs_le.1 (abs_re_mul_phase_le ψ z (f z - g z))
  rw [abs_le]
  simp only [defect, sub_mul, Complex.sub_re] at *
  constructor <;> linarith

variable {ψ f : ℂ → ℂ} {D K : Set ℂ}

theorem aestronglyMeasurable_defect (hD : IsOpen D) (hψ : ContinuousOn ψ D)
    (hf : ContinuousOn f D) : AEStronglyMeasurable (defect ψ f) (volume.restrict D) := by
  have h := hD.measurableSet
  have hp : AEMeasurable (fun z => ψ z / (‖ψ z‖ : ℂ)) (volume.restrict D) :=
    (hψ.aemeasurable h).div (Complex.continuous_ofReal.comp_continuousOn hψ.norm |>.aemeasurable h)
  exact ((hf.norm.aemeasurable h).sub (Complex.measurable_re.comp_aemeasurable
    ((hf.aemeasurable h).mul (Complex.continuous_conj.measurable.comp_aemeasurable hp)))).aestronglyMeasurable

theorem integrableOn_defect (hD : IsOpen D) (hψ : ContinuousOn ψ D) (hf : ContinuousOn f D)
    (hi : IntegrableOn (fun z => ‖f z‖) D) : IntegrableOn (defect ψ f) D :=
  (hi.const_mul 2).mono' (aestronglyMeasurable_defect hD hψ hf) (ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg (defect_nonneg ψ f z)]; exact defect_le ψ f z)

theorem setIntegral_defect_nonneg (ψ f : ℂ → ℂ) (K : Set ℂ) :
    0 ≤ ∫ z in K, defect ψ f z :=
  integral_nonneg fun z => defect_nonneg ψ f z

/-- Without defect `f` is one non-negative multiple of `ψ`. -/
theorem eqOn_smul_of_defect_eq_zero (hD : IsOpen D) (hDc : IsPreconnected D)
    (hψ : DifferentiableOn ℂ ψ D) (hf : DifferentiableOn ℂ f D) {c : ℂ} (hc : c ∈ D)
    (hψc : ψ c ≠ 0) (h0 : ∀ z ∈ D, ψ z ≠ 0 → defect ψ f z = 0) :
    ∃ t : ℝ, 0 ≤ t ∧ EqOn f (fun z => t * ψ z) D := by
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1
    (hψ.continuousOn.isOpen_inter_preimage hD isOpen_ne) c ⟨hc, hψc⟩
  set q : ℂ → ℂ := fun z => f z / ψ z
  have hreal : ∀ z ∈ ball c r, (q z).im = 0 ∧ 0 ≤ (q z).re := by
    intro z hz
    obtain ⟨hzD, hz0 : ψ z ≠ 0⟩ := hrW hz
    have h := h0 z hzD hz0
    rw [defect, sub_eq_zero] at h
    set v := f z * conj (ψ z / (‖ψ z‖ : ℂ)) with hv
    have hvn : ‖v‖ = ‖f z‖ := by simp [v, hz0]
    obtain ⟨-, hvim⟩ : 0 ≤ v.re ∧ v.im = 0 :=
      Complex.re_eq_norm.1 (h.symm.trans hvn.symm) |> fun h' => ⟨(Complex.nonneg_iff.1 h').1,
        (Complex.nonneg_iff.1 h').2.symm⟩
    have hqv : q z = v / (‖ψ z‖ : ℂ) := by
      have hn : ((‖ψ z‖ : ℂ)) ≠ 0 := by simpa using hz0
      simp only [q, v, map_div₀, Complex.conj_ofReal]
      field_simp
      rw [mul_assoc, Complex.mul_conj']
    rw [hqv, Complex.div_ofReal_im, Complex.div_ofReal_re, hvim, zero_div]
    exact ⟨rfl, div_nonneg (by rw [← h]; exact norm_nonneg _) (norm_nonneg _)⟩
  have hq : AnalyticOnNhd ℂ q (ball c r) :=
    ((hf.mono fun z hz => (hrW hz).1).div (hψ.mono fun z hz => (hrW hz).1)
      fun z hz => (hrW hz).2).analyticOnNhd isOpen_ball
  rcases hq.is_constant_or_isOpen (convex_ball c r).isPreconnected with ⟨w, hw⟩ | hopen
  · have hcb := mem_ball_self (x := c) hr
    refine ⟨w.re, hw c hcb ▸ (hreal c hcb).2, ?_⟩
    have hwr : (w.re : ℂ) = w := Complex.ext rfl (by simp [← hw c hcb, (hreal c hcb).1])
    refine (hf.analyticOnNhd hD).eqOn_of_preconnected_of_eventuallyEq
      ((hψ.const_mul (w.re : ℂ)).analyticOnNhd hD) hDc hc ?_
    filter_upwards [ball_mem_nhds c hr] with z hz
    rw [hwr, ← hw z hz]
    exact (div_mul_cancel₀ _ (hrW hz).2).symm
  · exfalso
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hopen _ Subset.rfl isOpen_ball) _
      ⟨c, mem_ball_self hr, rfl⟩
    obtain ⟨z, hz, hzq⟩ := hball (show q c + (ε / 2 : ℝ) * Complex.I ∈ ball (q c) ε by
      simp [abs_of_pos hε]; linarith)
    have := congrArg Complex.im hzq
    rw [(hreal z hz).1] at this
    simp [(hreal c (mem_ball_self hr)).1] at this
    linarith

/-- Masses converge under uniform convergence on a compact set. -/
theorem tendsto_setIntegral_of_lipschitz {α : Type*} {l : Filter α} {G : α → ℂ → ℂ} {g : ℂ → ℂ}
    {Φ : (ℂ → ℂ) → ℂ → ℝ} (hK : IsCompact K) (hu : TendstoUniformlyOn G g l K)
    (hΦ : ∀ f f' z, |Φ f z - Φ f' z| ≤ 2 * ‖f z - f' z‖)
    (hG : ∀ᶠ a in l, IntegrableOn (Φ (G a)) K) (hg : IntegrableOn (Φ g) K) :
    Tendsto (fun a => ∫ z in K, Φ (G a) z) l (𝓝 (∫ z in K, Φ g z)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := ε / (2 * (volume.real K + 1)) with hδ
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu δ (by positivity), hG] with a ha hia
  rw [dist_eq_norm, ← integral_sub hia hg]
  refine (norm_setIntegral_le_of_norm_le_const hK.measure_lt_top fun z hz => ?_).trans_lt
    (b := 2 * δ * volume.real K) ?_
  · rw [Real.norm_eq_abs]
    refine (hΦ _ _ z).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    rw [← dist_eq_norm, dist_comm]
    exact (ha z hz).le
  · have hV : (0 : ℝ) ≤ volume.real K := measureReal_nonneg
    rw [hδ, show 2 * (ε / (2 * (volume.real K + 1))) * volume.real K
      = ε * (volume.real K / (volume.real K + 1)) by field_simp]
    exact mul_lt_of_lt_one_right hε ((div_lt_one (by linarith)).2 (by linarith))

/-- Two compact sets: the mass ratios of a function of small defect differ by little. -/
theorem exists_massRatio_le (hD : IsOpen D) (hDc : IsPreconnected D)
    (hψ : DifferentiableOn ℂ ψ D) {K K' : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ D)
    (hK' : IsCompact K') (hKD' : K' ⊆ D) (hm : 0 < mass ψ K) (hm' : 0 < mass ψ K')
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℂ → ℂ, DifferentiableOn ℂ f D → IntegrableOn (fun z => ‖f z‖) D →
      |mass f K / mass ψ K - mass f K' / mass ψ K'| ≤
        ε * mass f D + C * ∫ z in D, defect ψ f z := by
  obtain ⟨c, hc, hψc⟩ : ∃ c ∈ D, ψ c ≠ 0 := by
    by_contra h
    push Not at h
    exact hm.ne' (setIntegral_eq_zero_of_forall_eq_zero fun z hz => by simp [h z (hKD hz)])
  by_contra h
  push Not at h
  choose F hFd hFi hF using fun k : ℕ => h k k.cast_nonneg
  have hpos : ∀ k, 0 < mass (F k) D := by
    intro k
    refine (integral_nonneg fun z => norm_nonneg _).lt_of_ne fun h0 => ?_
    have hzero : ∀ z ∈ D, F k z = 0 := by
      intro z hz
      obtain ⟨r, hr, -, A, hA⟩ := exists_locallyBounded hD hz
      simpa [show (∫ w in D, ‖F k w‖) = 0 from h0.symm] using hA _ (hFd k) (hFi k) z
        (mem_ball_self hr)
    have hz' : ∀ L ⊆ D, mass (F k) L = 0 := fun L hL =>
      setIntegral_eq_zero_of_forall_eq_zero fun z hz => by simp [hzero z (hL hz)]
    have := hF k
    simp [hz' K hKD, hz' K' hKD', hz' D Subset.rfl] at this
    exact this.not_ge (mul_nonneg k.cast_nonneg (setIntegral_defect_nonneg _ _ _))
  -- normalise to unit mass
  set G : ℕ → ℂ → ℂ := fun k z => ((mass (F k) D)⁻¹ : ℝ) * F k z with hG
  have hmassG : ∀ k L, mass (G k) L = (mass (F k) D)⁻¹ * mass (F k) L := fun k L => by
    rw [mass, hG]
    simp only [norm_mul, Complex.norm_real, norm_inv, Real.norm_of_nonneg (hpos k).le]
    rw [integral_const_mul]
    rfl
  have hdefG : ∀ k z, defect ψ (G k) z = (mass (F k) D)⁻¹ * defect ψ (F k) z := fun k z => by
    simp only [defect, hG, norm_mul, Complex.norm_real, norm_inv,
      Real.norm_of_nonneg (hpos k).le, mul_assoc, Complex.re_ofReal_mul]
    ring
  have hGd : ∀ k, DifferentiableOn ℂ (G k) D := fun k => (hFd k).const_mul _
  have hGi : ∀ k, IntegrableOn (fun z => ‖G k z‖) D := fun k => by
    simp only [hG, norm_mul]
    exact (hFi k).const_mul _
  have hG1 : ∀ k, mass (G k) D = 1 := fun k => by
    rw [hmassG, inv_mul_cancel₀ (hpos k).ne']
  have hineq : ∀ k : ℕ, ε + k * (∫ z in D, defect ψ (G k) z) <
      |mass (G k) K / mass ψ K - mass (G k) K' / mass ψ K'| := by
    intro k
    have h1 := hF k
    simp only [hdefG, integral_const_mul, hmassG]
    have hi : (0 : ℝ) < (mass (F k) D)⁻¹ := inv_pos.2 (hpos k)
    rw [mul_div_assoc, mul_div_assoc, ← mul_sub, abs_mul, abs_of_pos hi]
    calc ε + k * ((mass (F k) D)⁻¹ * ∫ z in D, defect ψ (F k) z)
        = (mass (F k) D)⁻¹ * (ε * mass (F k) D + k * ∫ z in D, defect ψ (F k) z) := by
          field_simp [(hpos k).ne']
      _ < _ := mul_lt_mul_of_pos_left h1 hi
  set B := (mass ψ K)⁻¹ + (mass ψ K')⁻¹
  have hsmall : ∀ k : ℕ, (k : ℝ) * (∫ z in D, defect ψ (G k) z) ≤ B := by
    intro k
    have hle : ∀ L ⊆ D, mass (G k) L ≤ 1 := fun L hL => (hG1 k) ▸
      setIntegral_mono_set (hGi k) (ae_of_all _ fun z => norm_nonneg _) hL.eventuallyLE
    have h0 : ∀ L, 0 ≤ mass (G k) L := fun L => integral_nonneg fun z => norm_nonneg _
    have : |mass (G k) K / mass ψ K - mass (G k) K' / mass ψ K'| ≤ B :=
      (abs_sub _ _).trans (add_le_add
        (by rw [abs_of_nonneg (div_nonneg (h0 K) hm.le), div_eq_mul_inv]
            exact mul_le_of_le_one_left (inv_pos.2 hm).le (hle K hKD))
        (by rw [abs_of_nonneg (div_nonneg (h0 K') hm'.le), div_eq_mul_inv]
            exact mul_le_of_le_one_left (inv_pos.2 hm').le (hle K' hKD')))
    linarith [hineq k]
  -- a limit along an ultrafilter
  let u : Ultrafilter ℕ := hyperfilter ℕ
  have hu : (u : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨hgd, hlim⟩ := StableMappingClass.Moduli.differentiableOn_limUnder_of_bounded u
    (G := G) hD fun z hz => by
      obtain ⟨r, hr, hsub, A, hA⟩ := exists_locallyBounded hD hz
      refine ⟨r, hr, A, Eventually.of_forall fun k => ⟨(hGd k).mono hsub, fun w hw => ?_⟩⟩
      simpa [show (∫ v in D, ‖G k v‖) = 1 from hG1 k] using hA _ (hGd k) (hGi k) w hw
  set g : ℂ → ℂ := fun z => limUnder (u : Filter ℕ) (fun a => G a z)
  have hgc := hgd.continuousOn
  have hintN : ∀ {L : Set ℂ}, IsCompact L → L ⊆ D → ∀ {f : ℂ → ℂ}, ContinuousOn f D →
      IntegrableOn (fun z => ‖f z‖) L := fun hL hLD _ hf =>
    ((continuous_norm.comp_continuousOn hf).mono hLD).integrableOn_compact hL
  have hmlim : ∀ L, IsCompact L → L ⊆ D →
      Tendsto (fun k => mass (G k) L) u (𝓝 (mass g L)) := fun L hL hLD =>
    tendsto_setIntegral_of_lipschitz (Φ := fun f z => ‖f z‖) hL (hlim L hLD hL)
      (fun f f' z => (abs_norm_sub_norm_le _ _).trans (le_mul_of_one_le_left (norm_nonneg _)
        one_le_two))
      (Eventually.of_forall fun k => hintN hL hLD (hGd k).continuousOn) (hintN hL hLD hgc)
  have hdef : ∀ z ∈ D, ψ z ≠ 0 → defect ψ g z = 0 := by
    intro z hz hz0
    obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1
      (hψ.continuousOn.isOpen_inter_preimage hD isOpen_ne) z ⟨hz, hz0⟩
    have hL : closedBall z (r / 2) ⊆ D ∩ ψ ⁻¹' {0}ᶜ :=
      (closedBall_subset_ball (half_lt_self hr)).trans hrW
    have hLD := hL.trans inter_subset_left
    have hLc := isCompact_closedBall z (r / 2)
    have hint : ∀ {f : ℂ → ℂ}, ContinuousOn f D →
        IntegrableOn (defect ψ f) (closedBall z (r / 2)) := fun hf =>
      ((hintN hLc hLD hf).const_mul 2).mono'
        ((aestronglyMeasurable_defect hD hψ.continuousOn hf).mono_set hLD)
        (ae_of_all _ fun w => by
          rw [Real.norm_of_nonneg (defect_nonneg ψ _ w)]; exact defect_le ψ _ w)
    have ht := tendsto_setIntegral_of_lipschitz (Φ := fun f => defect ψ f) hLc (hlim _ hLD hLc)
      (abs_defect_sub_le ψ) (Eventually.of_forall fun k => hint (hGd k).continuousOn) (hint hgc)
    have hzero : ∫ w in closedBall z (r / 2), defect ψ g w = 0 := by
      refine tendsto_nhds_unique ht (squeeze_zero'
        (Eventually.of_forall fun k => setIntegral_defect_nonneg _ _ _) ?_
        ((tendsto_const_div_atTop_nhds_zero_nat B).mono_left hu))
      filter_upwards [hu (eventually_gt_atTop 0)] with k hk
      rw [le_div_iff₀ (Nat.cast_pos.2 hk), mul_comm]
      exact le_trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set
        (integrableOn_defect hD hψ.continuousOn (hGd k).continuousOn (hGi k))
        (ae_of_all _ fun w => defect_nonneg _ _ _) hLD.eventuallyLE) k.cast_nonneg) (hsmall k)
    have hcont : ContinuousOn (defect ψ g) (closedBall z (r / 2)) := by
      have hψc := hψ.continuousOn.mono hLD
      exact (hgc.mono hLD).norm.sub (Complex.continuous_re.comp_continuousOn
        ((hgc.mono hLD).mul (Complex.continuous_conj.comp_continuousOn (hψc.div
          (Complex.continuous_ofReal.comp_continuousOn hψc.norm)
          fun w hw => by simpa using (hL hw).2))))
    have hae : defect ψ g =ᵐ[volume.restrict (ball z (r / 2))] fun _ => (0 : ℝ) :=
      ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall
        ((integral_eq_zero_iff_of_nonneg (fun w => defect_nonneg _ _ _) (hint hgc)).1 hzero)
    exact Measure.eqOn_of_ae_eq hae (hcont.mono ball_subset_closedBall) continuousOn_const
      (by rw [isOpen_ball.interior_eq]; exact subset_closure) (mem_ball_self (half_pos hr))
  obtain ⟨t, ht, hgt⟩ := eqOn_smul_of_defect_eq_zero hD hDc hψ hgd hc hψc hdef
  have hgm : ∀ L, IsCompact L → L ⊆ D → mass g L = t * mass ψ L := fun L hL hLD => by
    rw [mass, mass, ← integral_const_mul]
    exact setIntegral_congr_fun hL.measurableSet fun z hz => by
      simp [hgt (hLD hz), abs_of_nonneg ht]
  have hlim0 : Tendsto (fun k => |mass (G k) K / mass ψ K - mass (G k) K' / mass ψ K'|) u
      (𝓝 0) := by
    have := (((hmlim K hK hKD).div_const (mass ψ K)).sub
      ((hmlim K' hK' hKD').div_const (mass ψ K'))).abs
    rwa [hgm K hK hKD, hgm K' hK' hKD', mul_div_assoc, mul_div_assoc, div_self hm.ne',
      div_self hm'.ne', sub_self, abs_zero] at this
  have hev := hlim0.eventually (gt_mem_nhds hε)
  obtain ⟨k, hk⟩ := hev.exists
  nlinarith [hineq k, setIntegral_defect_nonneg ψ (G k) D, (k.cast_nonneg : (0 : ℝ) ≤ k)]

end Kleinian.PoincareSeries
