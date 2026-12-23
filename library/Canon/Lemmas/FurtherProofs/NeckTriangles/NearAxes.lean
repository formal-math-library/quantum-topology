/-
A function of small Dirichlet integral on the strip with edges near the cross stays near it.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.CrossValues
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Values near the cross for edges near the cross

The sum in the torus along a triangle of a long neck lifts to a function on the strip whose edges
lie on three curves near the two families of lines through the crossing.  If its Dirichlet integral
is small away from the real axis, the function is near these lines at every point about which it is
holomorphic.

## Main results

* `FurtherProofs.NeckTriangles.notMem_cell_of_dirichlet_le`: the statement.
-/

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology Real

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Pinch

/-- The cross function is not negative. -/
theorem crossFunction_nonneg (w : ℂ) : 0 ≤ crossFunction w :=
  mul_nonneg (by linarith [Real.cos_le_one w.re]) (by linarith [Real.cos_le_one w.im])

/-- The cross function is at most four. -/
theorem crossFunction_le_four (w : ℂ) : crossFunction w ≤ 4 := by
  have h1 := Real.neg_one_le_cos w.re
  have h2 := Real.neg_one_le_cos w.im
  have h3 := Real.cos_le_one w.re
  have h4 := Real.cos_le_one w.im
  unfold crossFunction
  nlinarith

/-- The square of the positive part is differentiable, with derivative twice the positive part. -/
theorem hasDerivAt_sq_posPart (x : ℝ) :
    HasDerivAt (fun y : ℝ => max y 0 ^ 2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [max_eq_right h.le, mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    rw [max_eq_right (le_of_lt hy), zero_pow two_ne_zero]
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO]
    simp only [max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      smul_zero]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun y : ℝ => y ^ 2) ?_ ?_
    · refine Asymptotics.isBigO_of_le _ fun y => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
      rcases le_total y 0 with h | h
      · rw [max_eq_right h]; nlinarith [sq_nonneg y]
      · rw [max_eq_left h]
    · simpa using (Asymptotics.isLittleO_pow_id (n := 2) one_lt_two (𝕜 := ℝ))
  · rw [max_eq_left h.le]
    have h2 := (hasDerivAt_pow 2 x)
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h2
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    rw [max_eq_left (le_of_lt hy)]

variable {F : ℝ × ℝ → ℂ} {P : Set (ℝ × ℝ)}

/-- The imaginary part of a number whose cross function is not small. -/
theorem lt_abs_im_of_lt_crossFunction {c : ℝ} {w : ℂ} (hw : c ^ 2 / 2 < crossFunction w) :
    c / 2 < |w.im| := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := w.im)
  have h2 := Real.neg_one_le_cos w.re
  have h3 := Real.cos_le_one w.im
  have h4 : crossFunction w ≤ 2 * (1 - Real.cos w.im) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  refine lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) ?_
  rw [sq_abs]
  nlinarith [sq_nonneg c]

/-- **Values near the cross.**  A function on the strip of bounded Dirichlet integral, small where
the function is away from the real axis, whose cross function is small on the edges and which is
holomorphic in the square of half side `r` about a point, has there no value in a cell. -/
theorem notMem_cell_of_dirichlet_le (hP : P.Countable) (hc : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ univ))
    (hd : ∀ q ∈ openStrip, q ∉ P → DifferentiableAt ℝ F q)
    {η : ℝ} (hη : 0 < η) (hηπ : η < π)
    (hedge : ∀ t : ℝ, crossFunction (F (0, t)) ≤ (1 - Real.cos η) ^ 2 / 2 ∧
      crossFunction (F (1, t)) ≤ (1 - Real.cos η) ^ 2 / 2)
    {D : ℝ} (hD0 : 0 ≤ D) (hD : ∫⁻ q in openStrip, ENNReal.ofReal (sqLength F q) ≤ ENNReal.ofReal D)
    (hDU : D < (2 * π - 2 * η) ^ 2) {E : ℝ} (hE0 : 0 ≤ E)
    (hE : ∫⁻ q in openStrip ∩ {q | (1 - Real.cos η) / 2 ≤ |(F q).im|},
      ENNReal.ofReal (sqLength F q) ≤ ENNReal.ofReal E)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hEr : 2 ^ 18 * E < r * (1 - Real.cos η) ^ 8)
    {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hol : ∀ q ∈ openStrip, q ∈ closedBall z r →
      DifferentiableAt ℂ (F ∘ Complex.equivRealProdCLM) (Complex.equivRealProdCLM.symm q)) :
    ∀ m n : ℤ, F z ∉ cell η m n := by
  intro m n hzU
  set e := Complex.equivRealProdCLM with he
  set ε : ℝ := (1 - Real.cos η) ^ 2 with hεdef
  have hcos : 0 < 1 - Real.cos η := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hηπ.le hη
    rw [Real.cos_zero] at this
    linarith
  have hε : 0 < ε := pow_pos hcos 2
  -- the cross function cut off below half its values in the cells
  set θ : ℝ → ℝ := fun x => max (x - ε / 2) 0 ^ 2 with hθ
  set G : ℝ × ℝ → ℝ := fun q => θ (crossFunction (F q)) with hG
  have hGd : ∀ w : ℂ, ∃ L : ℂ →L[ℝ] ℝ, HasFDerivAt (fun y => θ (crossFunction y)) L w ∧
      (∀ ξ, |L ξ| ≤ 32 * ‖ξ‖) ∧ (crossFunction w ≤ ε / 2 → L = 0) := by
    intro w
    obtain ⟨L, hL, hLb⟩ := hasFDerivAt_crossFunction w
    have h1 : HasDerivAt θ (2 * max (crossFunction w - ε / 2) 0) (crossFunction w) := by
      have := (hasDerivAt_sq_posPart (crossFunction w - ε / 2)).comp (crossFunction w)
        ((hasDerivAt_id (crossFunction w)).sub_const (ε / 2))
      simpa [hθ, Function.comp_def] using this
    refine ⟨_, h1.comp_hasFDerivAt w hL, fun ξ => ?_, fun hw => by
      rw [max_eq_right (by linarith), mul_zero, zero_smul]⟩
    have h4 : max (crossFunction w - ε / 2) 0 ≤ 4 :=
      max_le (by linarith [crossFunction_le_four w]) (by norm_num)
    have h0 : 0 ≤ max (crossFunction w - ε / 2) 0 := le_max_right _ _
    rw [smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by linarith)]
    nlinarith [hLb ξ, abs_nonneg (L ξ), norm_nonneg ξ]
  have hθ0 : ∀ x ≤ ε / 2, θ x = 0 := fun x hx => by
    simp only [hθ]
    rw [max_eq_right (by linarith), zero_pow two_ne_zero]
  set B : Set (ℝ × ℝ) := {q | (1 - Real.cos η) / 2 ≤ |(F q).im|} with hB
  have hGle : ∀ q ∈ openStrip, q ∉ P → fderiv ℝ G q (1, 0) ^ 2 + fderiv ℝ G q (0, 1) ^ 2 ≤
      B.indicator (fun q => 1024 * sqLength F q) q := by
    intro q hq hqP
    obtain ⟨L, hL, hLb, hL0⟩ := hGd (F q)
    rw [show fderiv ℝ G q = L.comp (fderiv ℝ F q) from
      (hL.comp q (hd q hq hqP).hasFDerivAt).fderiv]
    by_cases hqB : q ∈ B
    swap
    · rw [indicator_of_notMem hqB, hL0 (not_lt.1 fun h => hqB
        (lt_abs_im_of_lt_crossFunction h).le)]
      simp
    rw [indicator_of_mem hqB]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hLb (partialS F q)) 2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (hLb (partialT F q)) 2
    rw [sq_abs] at h1 h2
    simp only [ContinuousLinearMap.comp_apply, sqLength]
    linarith
  have hGE : ∫⁻ q in openStrip, ENNReal.ofReal
      (fderiv ℝ G q (1, 0) ^ 2 + fderiv ℝ G q (0, 1) ^ 2) ≤ ENNReal.ofReal (1024 * E) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1024)]
    have hPN : (volume : Measure (ℝ × ℝ)) P = 0 := by
      rw [Measure.volume_eq_prod]
      exact hP.measure_zero _
    have hOm : MeasurableSet openStrip := measurableSet_Ioo.prod MeasurableSet.univ
    refine (lintegral_mono_ae (g := B.indicator fun q => ENNReal.ofReal 1024 *
      ENNReal.ofReal (sqLength F q)) ?_).trans ((lintegral_indicator_le _ _).trans ?_)
    · filter_upwards [ae_restrict_mem hOm, measure_eq_zero_iff_ae_notMem.1
        ((Measure.absolutelyContinuous_of_le (Measure.restrict_le_self
          (μ := (volume : Measure (ℝ × ℝ))) (s := openStrip))) hPN)] with q hq hqP
      refine (ENNReal.ofReal_le_ofReal (hGle q hq hqP)).trans_eq ?_
      by_cases hqB : q ∈ B
      · rw [indicator_of_mem hqB, indicator_of_mem hqB, ENNReal.ofReal_mul (by norm_num)]
      · rw [indicator_of_notMem hqB, indicator_of_notMem hqB, ENNReal.ofReal_zero]
    · rw [Measure.restrict_restrict' hOm, inter_comm,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul' le_rfl hE
  -- values in a cell
  have hcell : ∀ q, F q ∈ cell η m n → ε ^ 2 / 4 ≤ |G q| := fun q hq => by
    have h := le_crossFunction_of_mem_cell hη.le hq
    refine le_trans ?_ (le_abs_self _)
    simp only [hG, hθ]
    rw [max_eq_left (by linarith)]
    nlinarith
  have hGc : ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ univ) :=
    (show Continuous fun y => θ (crossFunction y) by
      simp only [hθ]; unfold crossFunction; fun_prop).comp_continuousOn hc
  obtain ⟨Q, hQ, hzQ, hQsub, hQfr⟩ := exists_interior_frame hGc hP
    (fun q hq hqP => by
      obtain ⟨L, hL, -⟩ := hGd (F q)
      exact (hL.comp q (hd q hq hqP).hasFDerivAt).differentiableAt)
    (fun t => hθ0 _ (hedge t).1) (fun t => hθ0 _ (hedge t).2) hGE (by positivity)
    (show 0 < ε ^ 2 / 4 by positivity) hr hr1 (by
      have h8 : (1 - Real.cos η) ^ 8 = ε ^ 4 := by rw [hεdef]; ring
      rw [h8] at hEr
      have : (ε ^ 2 / 4) ^ 2 = ε ^ 4 / 16 := by ring
      rw [this]
      linarith) hz (hcell z hzU)
  have hQint : interior Q ⊆ openStrip := fun q hq => by
    have := interior_mono (hQsub.trans inter_subset_right) hq
    rw [interior_prod_eq, interior_Icc, interior_univ] at this
    exact this
  -- the frame in the complex coordinate
  set f : ℂ → ℂ := F ∘ e with hf
  have hint : interior (e.toHomeomorph ⁻¹' Q) = e ⁻¹' interior Q :=
    (e.toHomeomorph.preimage_interior Q).symm
  have hfc : ContinuousOn f (e.toHomeomorph ⁻¹' Q) :=
    hc.comp e.continuous.continuousOn fun w hw => (hQsub hw).2
  refine notMem_of_lintegral_det_lt (e.toHomeomorph.isCompact_preimage.2 hQ) hfc
    ((isOpen_Ioo.reProdIm isOpen_Ioo)) (((convex_Ioo _ _).linear_preimage Complex.reLm).inter
      ((convex_Ioo _ _).linear_preimage Complex.imLm)).isPreconnected
    (fun w hw hwi hwU => ?_) (fun w hw _ => ?_) ?_ (z := e.symm z)
    (by simpa using interior_subset hzQ) (by simpa [hf, cell] using hzU)
  · exact (hcell (e w) hwU).not_gt (hQfr (e w) hw (fun h => hwi (hint ▸ h)))
  · filter_upwards [isOpen_interior.mem_nhds hw] with v hv
    rw [hint] at hv
    simpa using hol (e v) (hQint hv) (hQsub (interior_subset hv)).1
  · have hvol : volume (cell η m n) = ENNReal.ofReal ((2 * π - 2 * η) ^ 2) := by
      rw [show cell η m n = Complex.measurableEquivRealProd ⁻¹'
          (Ioo (2 * π * m + η) (2 * π * (m + 1) - η) ×ˢ
            Ioo (2 * π * n + η) (2 * π * (n + 1) - η)) from rfl,
        Complex.volume_preserving_equiv_real_prod.measure_preimage
          (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet, Measure.volume_eq_prod,
        Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
        ← ENNReal.ofReal_mul (by linarith)]
      congr 1
      ring
    refine (lt_of_le_of_lt (le_trans ?_ hD)
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hD0).2 hDU)).trans_eq hvol.symm
    rw [hint, ← Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding _ openStrip]
    refine (setLIntegral_mono' (isOpen_interior.preimage e.continuous).measurableSet
      fun w _ => ENNReal.ofReal_le_ofReal ?_).trans (lintegral_mono_set (preimage_mono hQint))
    rw [det_eq_im_conj_mul, hf, ContinuousLinearEquiv.comp_right_fderiv]
    refine le_trans (le_of_eq ?_) (abs_jacobian_le F (e w))
    simp [jacobian, e, Complex.mul_im, Complex.equivRealProdCLM_apply]
    ring_nf

end FurtherProofs.NeckTriangles

end
