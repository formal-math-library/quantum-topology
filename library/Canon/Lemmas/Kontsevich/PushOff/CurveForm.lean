/-
The forms of the pairs of points of two curves over a string of a string link.
-/
import Canon.Lemmas.Kontsevich.PushOff.EdgePairing
import Canon.Lemmas.Kontsevich.PushOff.Telescope

/-!
# The forms of the pairs of points of two curves over a string

Two plane curves `ζ` and `ξ` over the parameters of a string of a string link have points `z` and
`w` at every point of an edge of a string picture. This file sums the integrals of
`d(z - w) / (z - w)`, with signs, over the pairs of edges of the string: the imaginary part of the
sum is half of the limit of the Gauss double integral of the two curves for stretched heights, and
the real part vanishes if the curves have the same distance at both ends.

## Main definitions

* `Kontsevich.PushOff.curveForm`: the form of a pair of edges.

## Main results

* `Kontsevich.PushOff.tendsto_arcPairing`: the limit of the Gauss double integral.
* `Kontsevich.PushOff.re_sum_integral_curveForm`: the real part of the sum.
* `Kontsevich.PushOff.sum_integral_curveForm_of_lt`: the sum vanishes if one curve lies on one side
  of the other.
-/

noncomputable section

namespace Kontsevich.PushOff

open Milnor Milnor.StringPicture Set Filter Topology MeasureTheory

variable {m : ℕ} {M : StringPicture m} {T : TangleB m 0} {a b : Fin M.c → ℝ}

/-- The signed form `d(z - w) / (z - w)` of the point `z` of the plane curve `ζ` on the edge `q.1`
and the point `w` of the plane curve `ξ` on the edge `q.2`, as a function of the height. -/
def curveForm (M : StringPicture m) (T : TangleB m 0) (a b : Fin M.c → ℝ) (ζ ξ : ℝ → ℂ)
    (q : Fin M.c × Fin M.c) : ℝ → ℂ :=
  indicator {t | M.Alive q.1 t ∧ M.Alive q.2 t} fun t => M.dir q.1 * M.dir q.2 *
    ((edgeSlope M T a b ζ q.1 t - edgeSlope M T a b ξ q.2 t) /
      (ζ (edgeClamp M T a b q.1 t) - ξ (edgeClamp M T a b q.2 t)))

theorem curveForm_of_alive (ζ ξ : ℝ → ℂ) {q : Fin M.c × Fin M.c} {t : ℝ} (h1 : M.Alive q.1 t)
    (h2 : M.Alive q.2 t) : curveForm M T a b ζ ξ q t = M.dir q.1 * M.dir q.2 *
      ((edgeSlope M T a b ζ q.1 t - edgeSlope M T a b ξ q.2 t) /
        (ζ (edgeParam M T a b q.1 t) - ξ (edgeParam M T a b q.2 t))) := by
  rw [curveForm, indicator_of_mem (show t ∈ {t | M.Alive q.1 t ∧ M.Alive q.2 t} from ⟨h1, h2⟩),
    edgeClamp_of_alive h1, edgeClamp_of_alive h2]

theorem curveForm_of_not_alive (ζ ξ : ℝ → ℂ) {q : Fin M.c × Fin M.c} {t : ℝ}
    (ht : ¬ (M.Alive q.1 t ∧ M.Alive q.2 t)) : curveForm M T a b ζ ξ q t = 0 :=
  indicator_of_notMem (s := {t | M.Alive q.1 t ∧ M.Alive q.2 t}) ht _

theorem measurableSet_alive (q : Fin M.c × Fin M.c) :
    MeasurableSet {t | M.Alive q.1 t ∧ M.Alive q.2 t} :=
  (measurableSet_Ioo (a := M.lo q.1) (b := M.hi q.1)).inter measurableSet_Ioo

/-- The common heights of two edges. -/
theorem ae_eq_inter_Icc (q : Fin M.c × Fin M.c) : {t | M.Alive q.1 t ∧ M.Alive q.2 t} =ᵐ[volume]
    (Icc (M.lo q.1) (M.hi q.1) ∩ Icc (M.lo q.2) (M.hi q.2) : Set ℝ) :=
  (Ioo_ae_eq_Icc (a := M.lo q.1) (b := M.hi q.1)).inter Ioo_ae_eq_Icc

theorem ne_edgeClamp (hP : M.PresentsBy T a b) {i : Fin m} {ζ ξ : ℝ → ℂ}
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, T.arcHeight i s = T.arcHeight i t → ζ s ≠ ξ t)
    {q : Fin M.c × Fin M.c} (h1 : M.strand q.1 = i) (h2 : M.strand q.2 = i) {t : ℝ}
    (ht : t ∈ Icc (M.lo q.1) (M.hi q.1) ∩ Icc (M.lo q.2) (M.hi q.2)) :
    ζ (edgeClamp M T a b q.1 t) ≠ ξ (edgeClamp M T a b q.2 t) := by
  have h3 := arcHeight_edgeClamp hP ht.1
  have h4 := arcHeight_edgeClamp hP ht.2
  rw [h1] at h3
  rw [h2] at h4
  exact hne _ (edgeClamp_mem hP _ t) _ (edgeClamp_mem hP _ t) (h3.trans h4.symm)

/-- The form of two curves that do not meet is integrable. -/
theorem integrable_curveForm (hP : M.PresentsBy T a b) {i : Fin m} {ζ ξ : ℝ → ℂ}
    (hζ : ContDiff ℝ 1 ζ) (hξ : ContDiff ℝ 1 ξ)
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, T.arcHeight i s = T.arcHeight i t → ζ s ≠ ξ t)
    {q : Fin M.c × Fin M.c} (h1 : M.strand q.1 = i) (h2 : M.strand q.2 = i) :
    Integrable (curveForm M T a b ζ ξ q) := by
  rw [curveForm, integrable_indicator_iff (measurableSet_alive q)]
  refine IntegrableOn.congr_set_ae ?_ (ae_eq_inter_Icc q)
  refine Integrable.const_mul ?_ _
  simp only [div_eq_mul_inv]
  refine IntegrableOn.mul_continuousOn (((integrableOn_edgeSlope hP hζ q.1).mono_set
    inter_subset_left).sub ((integrableOn_edgeSlope hP hξ q.2).mono_set inter_subset_right)) ?_
    (isCompact_Icc.inter isCompact_Icc)
  exact ((hζ.continuous.comp (continuous_edgeClamp hP q.1)).sub
    (hξ.continuous.comp (continuous_edgeClamp hP q.2))).continuousOn.inv₀ fun t ht =>
      sub_ne_zero.2 (ne_edgeClamp hP hne h1 h2 ht)

/-- **The limit of the Gauss double integral of two curves over a string** for stretched heights, as
a sum over the pairs of edges. -/
theorem tendsto_arcPairing (hP : M.PresentsBy T a b) (hmono : Monotone M.strand)
    (hsurj : Function.Surjective M.strand) (i : Fin m) {ζ ξ : ℝ → ℂ} (hζ : ContDiff ℝ 1 ζ)
    (hξ : ContDiff ℝ 1 ξ) (hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      T.arcHeight i s = T.arcHeight i t → ζ s ≠ ξ t) :
    Tendsto (fun S => GaussLinking.arcPairing (stringCurve T i ζ S) (stringCurve T i ξ S)) atTop
      (𝓝 (2 * (∑ q with M.strand q.1 = i ∧ M.strand q.2 = i,
        ∫ t, curveForm M T a b ζ ξ q t).im)) := by
  convert tendsto_arcPairing_stringCurve hP hmono hsurj i hζ hξ hne using 2
  rw [Complex.im_sum, Finset.mul_sum, ← Finset.sum_product', ← Finset.filter_product,
    Finset.univ_product_univ]
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hq
  have h3 : (∫ t, curveForm M T a b ζ ξ q t).im = ∫ t, (curveForm M T a b ζ ξ q t).im :=
    (integral_im (integrable_curveForm hP hζ hξ hne h1 h2)).symm
  rw [h3, mul_left_comm, ← integral_const_mul (edgeSign M q.1 * edgeSign M q.2),
    ← setIntegral_congr_set (ae_eq_inter_Icc q), ← integral_indicator (measurableSet_alive q)]
  congr 2
  funext t
  by_cases ht : t ∈ {t | M.Alive q.1 t ∧ M.Alive q.2 t}
  · rw [curveForm, indicator_of_mem ht, indicator_of_mem ht, ← ofReal_edgeSign, ← ofReal_edgeSign,
      ← Complex.ofReal_mul, Complex.im_ofReal_mul]
  · rw [curveForm, indicator_of_notMem ht, indicator_of_notMem ht, Complex.zero_im]

/-- The derivative of a plane curve over a string along an edge with respect to the height. -/
theorem hasDerivAt_comp_edgeParam (hP : M.PresentsBy T a b) {ζ : ℝ → ℂ} (hζ : ContDiff ℝ 1 ζ)
    {e : Fin M.c} {t : ℝ} (ht : M.Alive e t) :
    HasDerivAt (fun t => ζ (edgeParam M T a b e t)) (edgeSlope M T a b ζ e t) t := by
  have h := HasDerivAt.scomp t (hζ.differentiable one_ne_zero _).hasDerivAt
    (hasDerivAt_edgeParam hP ht)
  rwa [Complex.real_smul, Complex.ofReal_inv, ← div_eq_inv_mul] at h

variable {h : ℝ} {p : Fin m → ℂ}

/-- **The sum vanishes if one curve lies on one side of the other** and the two curves have the same
difference at both ends. -/
theorem sum_integral_curveForm_of_lt (hP : M.PresentsBy T a b) (hM : M.IsMorseLike h p)
    (hh : 0 < h) (i : Fin m) {ζ ξ : ℝ → ℂ} (hζ : ContDiff ℝ 1 ζ) (hξ : ContDiff ℝ 1 ξ)
    (hlt : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (ζ s).im < (ξ t).im)
    (hends : ζ 0 - ξ 0 = ζ 1 - ξ 1) :
    ∑ q with M.strand q.1 = i ∧ M.strand q.2 = i, ∫ t, curveForm M T a b ζ ξ q t = 0 := by
  have hslit : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      Complex.I * (ζ s - ξ t) ∈ Complex.slitPlane := fun s hs t ht => Or.inl (by
    have := hlt s hs t ht
    simp
    linarith)
  refine (sum_integral_eq_sub hP hM hh i (G := fun s t => Complex.log (Complex.I * (ζ s - ξ t)))
    ?_ (fun q h1 h2 => integrable_curveForm hP hζ hξ
      (fun s hs t ht _ h => (hlt s hs t ht).ne (by rw [h])) h1 h2)
    (fun q t ht => curveForm_of_not_alive ζ ξ ht) fun q t _ _ ht1 ht2 => ?_).trans
    (by rw [hends, sub_self])
  · refine ContinuousOn.clog ?_ fun q hq => hslit _ hq.1 _ hq.2
    exact (continuous_const.mul ((hζ.continuous.comp continuous_fst).sub
      (hξ.continuous.comp continuous_snd))).continuousOn
  · rw [curveForm_of_alive ζ ξ ht1 ht2]
    refine HasDerivAt.const_mul _ ?_
    have h3 := (((hasDerivAt_comp_edgeParam hP hζ ht1).sub
      (hasDerivAt_comp_edgeParam hP hξ ht2)).const_mul Complex.I).clog_real
      (hslit _ (hP.mem_Icc_of_mem_Ioo (hP.edgeParam_mem ht1)) _
        (hP.mem_Icc_of_mem_Ioo (hP.edgeParam_mem ht2)))
    rwa [mul_div_mul_left _ _ Complex.I_ne_zero] at h3

theorem hasDerivAt_log_normSq {w : ℝ → ℂ} {w' : ℂ} {t : ℝ} (hw : HasDerivAt w w' t)
    (h0 : w t ≠ 0) : HasDerivAt (fun t => Real.log (Complex.normSq (w t)) / 2) (w' / w t).re t := by
  have h1 : HasDerivAt (fun t => (w t).re) w'.re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hw
  have h2 : HasDerivAt (fun t => (w t).im) w'.im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hw
  have h3 := (((h1.mul h1).add (h2.mul h2)).log
    (show _ ≠ (0 : ℝ) from (Complex.normSq_pos.2 h0).ne')).div_const 2
  refine h3.congr_deriv ?_
  rw [Complex.div_re, ← add_div]
  change (w'.re * (w t).re + (w t).re * w'.re + (w'.im * (w t).im + (w t).im * w'.im)) /
    Complex.normSq (w t) / 2 = _
  ring

/-- **The real part of the sum vanishes** if the two curves have the same distance at both ends. -/
theorem re_sum_integral_curveForm (hP : M.PresentsBy T a b) (hM : M.IsMorseLike h p)
    (hh : 0 < h) (i : Fin m) {ζ ξ : ℝ → ℂ} (hζ : ContDiff ℝ 1 ζ) (hξ : ContDiff ℝ 1 ξ)
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, T.arcHeight i s = T.arcHeight i t → ζ s ≠ ξ t)
    (hends : ‖ζ 0 - ξ 0‖ = ‖ζ 1 - ξ 1‖) :
    (∑ q with M.strand q.1 = i ∧ M.strand q.2 = i, ∫ t, curveForm M T a b ζ ξ q t).re = 0 := by
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      0 < Complex.normSq (ζ s - ξ t) + (T.arcHeight i s - T.arcHeight i t) ^ 2 :=
    fun s hs t ht => by
      rcases eq_or_ne (T.arcHeight i s) (T.arcHeight i t) with h | h
      · have := Complex.normSq_pos.2 (sub_ne_zero.2 (hne s hs t ht h))
        positivity
      · have h1 := Complex.normSq_nonneg (ζ s - ξ t)
        have h2 := sub_ne_zero.2 h
        positivity
  have hhc := (TangleB.contDiff_arcHeight T i).continuous
  have key := sum_integral_eq_sub hP hM hh i
    (G := fun s t => ((Real.log (Complex.normSq (ζ s - ξ t) +
      (T.arcHeight i s - T.arcHeight i t) ^ 2) / 2 : ℝ) : ℂ))
    (φ := fun q t => ((curveForm M T a b ζ ξ q t).re : ℂ)) ?_
    (fun q h1 h2 => (integrable_curveForm hP hζ hξ hne h1 h2).re.ofReal)
    (fun q t ht => by rw [curveForm_of_not_alive ζ ξ ht]; rfl) fun q t h1 h2 ht1 ht2 => ?_
  · simp only [sub_self, Complex.normSq_eq_norm_sq, hends] at key
    rw [Complex.re_sum, ← Complex.ofReal_inj, Complex.ofReal_sum, Complex.ofReal_zero, ← key]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hq
    have h3 : (∫ t, curveForm M T a b ζ ξ q t).re = ∫ t, (curveForm M T a b ζ ξ q t).re :=
      (integral_re (integrable_curveForm hP hζ hξ hne h1 h2)).symm
    rw [h3, integral_complex_ofReal]
  · refine Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.div_const
      (ContinuousOn.log ?_ fun q hq => (hpos _ hq.1 _ hq.2).ne') 2)
    exact ((Complex.continuous_normSq.comp ((hζ.continuous.comp continuous_fst).sub
      (hξ.continuous.comp continuous_snd))).add (((hhc.comp continuous_fst).sub
        (hhc.comp continuous_snd)).pow 2)).continuousOn
  · have h3 : ζ (edgeParam M T a b q.1 t) - ξ (edgeParam M T a b q.2 t) ≠ 0 := by
      have h4 := hP.arcHeight_edgeParam ht1
      have h5 := hP.arcHeight_edgeParam ht2
      rw [h1] at h4
      rw [h2] at h5
      exact sub_ne_zero.2 (hne _ (hP.mem_Icc_of_mem_Ioo (hP.edgeParam_mem ht1)) _
        (hP.mem_Icc_of_mem_Ioo (hP.edgeParam_mem ht2)) (h4.trans h5.symm))
    have h4 := (hasDerivAt_log_normSq ((hasDerivAt_comp_edgeParam hP hζ ht1).sub
      (hasDerivAt_comp_edgeParam hP hξ ht2)) h3).ofReal_comp.const_mul (M.dir q.1 * M.dir q.2)
    refine (h4.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioo_mem_nhds ht1.1 ht1.2, Ioo_mem_nhds ht2.1 ht2.2] with x hx1 hx2
      have h5 := hP.arcHeight_edgeParam hx1
      have h6 := hP.arcHeight_edgeParam hx2
      rw [h1] at h5
      rw [h2] at h6
      rw [h5, h6, sub_self, zero_pow two_ne_zero, add_zero]
      rfl
    · rw [curveForm_of_alive ζ ξ ht1 ht2, ← ofReal_edgeSign, ← ofReal_edgeSign,
        ← Complex.ofReal_mul, Complex.re_ofReal_mul, ← Complex.ofReal_mul]
      rfl

end Kontsevich.PushOff

end
