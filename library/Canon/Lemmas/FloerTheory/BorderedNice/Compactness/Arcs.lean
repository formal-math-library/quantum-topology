/-
Short arcs about a point of the closed disc.
-/
import Canon.Lemmas.FloerTheory.BorderedNice.Compactness.Planar
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Short arcs

By length and area, among the circles about a point of the closed disc between two radii whose
ratio is large there is one on whose part in the disc a map of bounded energy varies little, with
no reference to the map beyond that bound.

## Main definitions

* `FloerTheory.BorderedNice.arcPoint`: a point of a circle about a point, counted from the centre.

## Main results

* `FloerTheory.BorderedNice.exists_short_arc`: the short arc.
-/

open Set MeasureTheory Filter Topology Metric
open scoped Real ENNReal

noncomputable section

namespace FloerTheory.BorderedNice

/-- The point at the angle `t` of the circle of radius `r` about `p`, counted from the direction
opposite to the unit vector `u`. -/
def arcPoint (p u : ℂ) (r t : ℝ) : ℂ :=
  p - u * (r * Complex.exp (t * Complex.I))

variable {p u : ℂ} {r : ℝ}

/-- Every point is its norm times a unit vector. -/
theorem exists_unit_eq_norm_mul (p : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ p = (‖p‖ : ℂ) * u :=
  ⟨Complex.exp (Complex.arg p * Complex.I), Complex.norm_exp_ofReal_mul_I _,
    (Complex.norm_mul_exp_arg_mul_I p).symm⟩

/-- The distance to the centre is the radius. -/
theorem dist_arcPoint (hu : ‖u‖ = 1) (hr : 0 ≤ r) (t : ℝ) : dist (arcPoint p u r t) p = r := by
  simp [arcPoint, hu, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr]

/-- The square of the norm. -/
theorem norm_arcPoint_sq (hu : ‖u‖ = 1) (hp : p = (‖p‖ : ℂ) * u) (r t : ℝ) :
    ‖arcPoint p u r t‖ ^ 2 = ‖p‖ ^ 2 + r ^ 2 - 2 * r * ‖p‖ * Real.cos t := by
  conv_lhs => rw [arcPoint, hp]
  rw [show (‖p‖ : ℂ) * u - u * (r * Complex.exp (t * Complex.I)) =
    u * ((‖p‖ : ℂ) - r * Complex.exp (t * Complex.I)) by ring, norm_mul, hu, one_mul,
    Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.exp_ofReal_mul_I_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.mul_im,
    Complex.exp_ofReal_mul_I_im, zero_sub, add_zero]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq t

/-- The first point lies in the disc. -/
theorem norm_arcPoint_zero_lt (hu : ‖u‖ = 1) (hp : p = (‖p‖ : ℂ) * u) (hp1 : ‖p‖ ≤ 1)
    (hr : 0 < r) (hr1 : r < 1) : ‖arcPoint p u r 0‖ < 1 := by
  have h := norm_arcPoint_sq hu hp r 0
  rw [Real.cos_zero] at h
  nlinarith [norm_nonneg (arcPoint p u r 0), norm_nonneg p]

/-- Before a point in the closed disc the circle is in the open disc. -/
theorem norm_arcPoint_lt_of_abs_lt (hu : ‖u‖ = 1) (hp : p = (‖p‖ : ℂ) * u)
    (hr : 0 < r) (hr1 : r < 1) {φ t : ℝ} (hφ : |φ| ≤ π) (ht : |t| < |φ|)
    (h : ‖arcPoint p u r φ‖ ≤ 1) : ‖arcPoint p u r t‖ < 1 := by
  rcases eq_or_lt_of_le (norm_nonneg p) with h0 | h0
  · have := norm_arcPoint_sq hu hp r t
    rw [← h0] at this
    nlinarith [norm_nonneg (arcPoint p u r t)]
  · have hcos : Real.cos φ < Real.cos t := by
      rw [← Real.cos_abs φ, ← Real.cos_abs t]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hφ ht
    nlinarith [norm_arcPoint_sq hu hp r t, norm_arcPoint_sq hu hp r φ, norm_nonneg
      (arcPoint p u r t), norm_nonneg (arcPoint p u r φ), mul_pos hr h0]

/-- Every point of the circle is reached between `-π` and `π`. -/
theorem exists_arcPoint_eq (hu : ‖u‖ = 1) {z : ℂ} (hz : dist z p = r) :
    ∃ φ ∈ Icc (-π) π, arcPoint p u r φ = z := by
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  refine ⟨Complex.arg ((p - z) / u), ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, ?_⟩
  have hr : r = ‖(p - z) / u‖ := by rw [norm_div, hu, div_one, ← hz, dist_eq_norm, norm_sub_rev]
  rw [arcPoint, hr, Complex.norm_mul_exp_arg_mul_I, mul_div_cancel₀ _ hu0, sub_sub_cancel]

/-- The circle is continuous in the angle. -/
theorem continuous_arcPoint (p u : ℂ) (r : ℝ) : Continuous (arcPoint p u r) := by
  unfold arcPoint
  fun_prop

/-- The velocity of the circle has the radius as norm. -/
theorem exists_hasDerivAt_arcPoint (hu : ‖u‖ = 1) (hr : 0 ≤ r) (t : ℝ) :
    ∃ v : ℂ, ‖v‖ = r ∧ HasDerivAt (arcPoint p u r) v t := by
  have h := (((((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp).const_mul
    (r : ℂ)).const_mul u).const_sub p
  refine ⟨_, ?_, h⟩
  simp [hu, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr]

/-- **A circle with little energy on it.**  If a density has integral at most `C`, some radius
between two with large ratio has its part of the integral, times the radius, at most `κ`. -/
theorem exists_radius_le {G : ℂ → ℝ≥0∞} (hG : Measurable G) (hu : ‖u‖ = 1) {C κ ρ : ℝ}
    (hC : 0 ≤ C) (hκ : 0 < κ) (hρ : 0 < ρ) (hint : ∫⁻ z, G z ≤ ENNReal.ofReal C) :
    ∃ r ∈ Ioo (ρ * Real.exp (-((C + 1) / κ))) ρ,
      ENNReal.ofReal r * (ENNReal.ofReal r * ∫⁻ t in Ioo (-π) π, G (arcPoint p u r t)) ≤
        ENNReal.ofReal κ := by
  set δ := ρ * Real.exp (-((C + 1) / κ))
  have hδ : 0 < δ := by positivity
  have hδρ : δ < ρ := mul_lt_of_lt_one_right hρ (Real.exp_lt_one_iff.2 (by
    have : 0 < (C + 1) / κ := by positivity
    linarith))
  by_contra hno
  simp only [not_exists, not_and, not_le] at hno
  set h : ℝ → ℝ≥0∞ := fun r =>
    ENNReal.ofReal r * ∫⁻ t in Ioo (-π) π, G (arcPoint p u r t) with hdef
  have hlog : ENNReal.ofReal (C + 1) = ∫⁻ r in Ioo δ ρ, ENNReal.ofReal (κ / r) := by
    have hi : IntegrableOn (fun r : ℝ => κ / r) (Ioo δ ρ) :=
      ((continuousOn_const.div continuousOn_id fun r hr =>
        (hδ.trans_le hr.1).ne').integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun r hr => (div_pos hκ (hδ.trans hr.1)).le)),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδρ.le]
    simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul, integral_inv_of_pos hδ hρ]
    rw [show ρ * δ⁻¹ = Real.exp ((C + 1) / κ) by
      simp only [δ, mul_inv, ← Real.exp_neg, neg_neg]; field_simp, Real.log_exp]
    congr 1
    field_simp
  have hge : ENNReal.ofReal (C + 1) ≤ ∫⁻ r in Ioi (0 : ℝ), h r := by
    rw [hlog]
    refine (setLIntegral_mono' measurableSet_Ioo fun r hr => ?_).trans
      (lintegral_mono_set fun r hr => hδ.trans hr.1)
    have hr0 : 0 < r := hδ.trans hr.1
    rw [ENNReal.ofReal_div_of_pos hr0]
    exact ENNReal.div_le_of_le_mul (mul_comm (h r) _ ▸ (hno r hr).le)
  have hpolar : ∫⁻ z, G z = ∫⁻ r in Ioi (0 : ℝ), h r := by
    have hrot : ∫⁻ z, G (p - u * z) = ∫⁻ z, G z := by
      rw [← lintegral_sub_left_eq_self G p]
      exact (rotation ⟨u, mem_sphere_zero_iff_norm.2 hu⟩).measurePreserving.lintegral_comp
        (hG.comp (measurable_const.sub measurable_id))
    rw [← hrot, ← Complex.lintegral_comp_polarCoord_symm, show polarCoord.target =
      Ioi (0 : ℝ) ×ˢ Ioo (-π) π from rfl, Measure.volume_eq_prod, setLIntegral_prod]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
      simp only [hdef]
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
      simp only [smul_eq_mul, Complex.polarCoord_symm_apply, arcPoint, Complex.exp_mul_I,
        Complex.ofReal_cos, Complex.ofReal_sin]
    · refine (Measurable.mul measurable_fst.ennreal_ofReal (hG.comp ?_)).aemeasurable
      simp only [Complex.polarCoord_symm_apply]
      fun_prop
  rw [← hpolar] at hge
  have := (ENNReal.ofReal_le_ofReal_iff hC).1 (hge.trans hint)
  linarith

/-- **The short arc.**  For every bound `C` on the energy near a point and every `η`, there is a
circle about the point, between radii depending on them alone, on whose part in the disc the map
stays within `η` of its value at the first point. -/
theorem exists_short_arc {C ρ η : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 < η) :
    ∃ δ ∈ Ioo 0 ρ, ∀ f : ℂ → ℂ, ContDiffOn ℝ 1 f (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ f z Complex.I - Complex.I * fderiv ℝ f z 1‖ ≤
        1 / 4 * ‖fderiv ℝ f z 1‖) →
      ∀ p u : ℂ, ‖u‖ = 1 → p = (‖p‖ : ℂ) * u →
      ∫⁻ z in ball (0 : ℂ) 1 ∩ ball p ρ, ENNReal.ofReal (‖fderiv ℝ f z 1‖ ^ 2) ≤
        ENNReal.ofReal C →
      ∃ r ∈ Ioo δ ρ, ∀ φ ∈ Icc (-π) π, ‖arcPoint p u r φ‖ < 1 →
        ‖f (arcPoint p u r φ) - f (arcPoint p u r 0)‖ ≤ η := by
  set θ := η / (4 * π) with hθdef
  set κ := η ^ 2 / (18 * π) with hκdef
  have hπ := Real.pi_pos
  have hθ : 0 < θ := by positivity
  have hκ : 0 < κ := by positivity
  have hexp : Real.exp (-((C + 1) / κ)) < 1 := Real.exp_lt_one_iff.2 (by
    have : 0 < (C + 1) / κ := by positivity
    linarith)
  refine ⟨ρ * Real.exp (-((C + 1) / κ)), ⟨by positivity, mul_lt_of_lt_one_right hρ hexp⟩,
    fun f hf hA p u hu hp hE => ?_⟩
  set Ω : Set ℂ := ball 0 1
  set G : ℂ → ℝ≥0∞ :=
    (Ω ∩ ball p ρ).indicator fun z => ENNReal.ofReal (‖fderiv ℝ f z 1‖ ^ 2)
  have hGm : Measurable G := ((measurable_fderiv_apply_const ℝ f 1).norm.pow_const
    2).ennreal_ofReal.indicator (isOpen_ball.inter isOpen_ball).measurableSet
  obtain ⟨r, hr, hle⟩ := exists_radius_le hGm hu (p := p) hC hκ hρ
    (by rwa [lintegral_indicator (isOpen_ball.inter isOpen_ball).measurableSet])
  refine ⟨r, hr, fun φ hφ hφD => ?_⟩
  have hr0 : 0 < r := lt_trans (by positivity) hr.1
  have hr1 : r < 1 := hr.2.trans_le hρ1
  have hφπ : |φ| ≤ π := abs_le.2 hφ
  set γ := arcPoint p u r
  have hD : ∀ t, |t| ≤ |φ| → γ t ∈ Ω := fun t ht => by
    rw [mem_ball_zero_iff]
    rcases ht.lt_or_eq with h | h
    · exact norm_arcPoint_lt_of_abs_lt hu hp hr0 hr1 hφπ h hφD.le
    · rcases abs_eq_abs.1 h with rfl | rfl
      · exact hφD
      · have h1 := norm_arcPoint_sq hu hp r (-φ)
        rw [Real.cos_neg, ← norm_arcPoint_sq hu hp r φ] at h1
        rwa [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1]
  -- the length of a piece of the arc
  have hlen : ∀ a b, a ≤ b → (∀ t ∈ Icc a b, |t| ≤ |φ|) →
      ‖f (γ b) - f (γ a)‖ ≤ η := by
    intro a b hab hsub
    have hI : ∀ t ∈ Icc a b, γ t ∈ Ω := fun t ht => hD t (hsub t ht)
    have hγ : ContDiff ℝ 1 γ := by
      show ContDiff ℝ 1 fun t : ℝ => p - u * (r * Complex.exp (t * Complex.I))
      exact contDiff_const.sub (contDiff_const.mul (contDiff_const.mul
        ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp)))
    have hbound : ∀ t ∈ Ioo a b, ‖deriv (f ∘ γ) t‖ₑ ≤
        ENNReal.ofReal θ + ENNReal.ofReal (9 * r / (4 * θ)) *
          (ENNReal.ofReal r * G (γ t)) := by
      intro t ht
      have htD := hI t (Ioo_subset_Icc_self ht)
      obtain ⟨v, hv, hγv⟩ := exists_hasDerivAt_arcPoint (p := p) hu hr0.le t
      have hfd : HasFDerivAt f (fderiv ℝ f (γ t)) (γ t) :=
        ((hf.contDiffAt (isOpen_ball.mem_nhds htD)).differentiableAt one_ne_zero).hasFDerivAt
      have hball : γ t ∈ ball p ρ := mem_ball.2 ((dist_arcPoint hu hr0.le t).trans_lt hr.2)
      have hfγ : HasDerivAt (f ∘ γ) (fderiv ℝ f (γ t) v) t := hfd.comp_hasDerivAt t hγv
      rw [hfγ.deriv, ← ofReal_norm,
        show G (γ t) = ENNReal.ofReal (‖fderiv ℝ f (γ t) 1‖ ^ 2) from
          indicator_of_mem (show γ t ∈ Ω ∩ ball p ρ from ⟨htD, hball⟩) _,
        ← ENNReal.ofReal_mul hr0.le, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add hθ.le (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((norm_apply_le_three_mul (hA _ htD) v).trans ?_)
      rw [hv]
      set X := ‖fderiv ℝ f (γ t) 1‖
      rw [show θ + 9 * r / (4 * θ) * (r * X ^ 2) = (4 * θ ^ 2 + 9 * r ^ 2 * X ^ 2) / (4 * θ) by
        field_simp, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (2 * θ - 3 * r * X)]
    have hab' : Ioo a b ⊆ Ioo (-π) π := fun t ht => by
      have h1 := (abs_le.1 ((hsub a ⟨le_rfl, hab⟩).trans hφπ)).1
      have h2 := (abs_le.1 ((hsub b ⟨hab, le_rfl⟩).trans hφπ)).2
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h := enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc
      (hf.comp hγ.contDiffOn fun t ht => hI t ht) hab
    rw [← restrict_Ioo_eq_restrict_Icc] at h
    have h2 : ‖f (γ b) - f (γ a)‖ₑ ≤ ENNReal.ofReal η := by
      refine h.trans ((setLIntegral_mono' measurableSet_Ioo hbound).trans
        ((lintegral_mono_set hab').trans ?_))
      rw [lintegral_add_left measurable_const, setLIntegral_const,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc ENNReal.ofReal θ * volume (Ioo (-π) π) + ENNReal.ofReal (9 * r / (4 * θ)) *
            (ENNReal.ofReal r * ∫⁻ t in Ioo (-π) π, G (γ t))
          = ENNReal.ofReal θ * ENNReal.ofReal (π - -π) + ENNReal.ofReal (9 / (4 * θ)) *
            (ENNReal.ofReal r * (ENNReal.ofReal r * ∫⁻ t in Ioo (-π) π, G (γ t))) := by
            rw [Real.volume_Ioo, show 9 * r / (4 * θ) = 9 / (4 * θ) * r by ring,
              ENNReal.ofReal_mul (by positivity), mul_assoc]
        _ ≤ ENNReal.ofReal θ * ENNReal.ofReal (π - -π) + ENNReal.ofReal (9 / (4 * θ)) *
            ENNReal.ofReal κ := by gcongr
        _ = ENNReal.ofReal η := by
            rw [← ENNReal.ofReal_mul hθ.le, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by nlinarith) (by positivity)]
            congr 1
            rw [hθdef, hκdef]
            field_simp
            ring
    rw [← ofReal_norm] at h2
    exact (ENNReal.ofReal_le_ofReal_iff hη.le).1 h2
  rcases le_total 0 φ with h | h
  · exact hlen 0 φ h fun t ht => by rw [abs_of_nonneg ht.1, abs_of_nonneg h]; exact ht.2
  · rw [norm_sub_rev]
    exact hlen φ 0 h fun t ht => by rw [abs_of_nonpos ht.2, abs_of_nonpos h]; linarith [ht.1]

end FloerTheory.BorderedNice
