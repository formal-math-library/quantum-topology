/-
Limits at the ends of triangles read in the coordinates of the ends of rectangles.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.CornerChart
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.Coordinates
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.EndReparam
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.Setting

/-!
# Limits at the ends of rectangles

Deep at the puncture the coordinate of the rectangle is that of the middle corner of a triangle
moved by `log 2 / π`, up to an error with limit zero, so a limit at the middle corner is one in the
coordinate of the rectangle.  A limit at an end with its derivatives gives the limits of the value
and of the derivative in the filters of the ends of rectangles.

## Main results

* `FloerTheory.RectangleSigns.exists_cornerCoordinate_cornerInv`: the two coordinates.
* `FloerTheory.RectangleSigns.endLimit_comp_cornerInv`: the limit at the puncture.
* `FloerTheory.RectangleSigns.tendsto_of_endLimit`: the limits in the filters.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Complex HeegaardFloer
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation
open FarFloer
open FarFloer.ContactIndependence (triangleStrip cornerPoint cornerCoordinate)
open FarFloer.Signs (cornerShift cornerCoordinate_eq_add_cornerShift endLimit_log_one_add
  endLimit_inv_halfPlanePoint cornerPoint_cornerCoordinate cornerCoordinate_mem cornerZone
  cornerZone_subset)

noncomputable section

namespace FloerTheory.RectangleSigns

/-- **The coordinates at the puncture**: far below zero the coordinate of the middle corner of the
point with coordinate `w` at the puncture is `w` moved by `-log 2 / π` up to an error with limit
zero. -/
theorem exists_cornerCoordinate_cornerInv : ∃ e : ℝ × ℝ → ℝ × ℝ, ∃ T : ℝ,
    EndLimit e (fun _ => 0) (-1) ∧ ∀ w ∈ strip, T ≤ -w.2 →
      holoMap (cornerInv 0) w ∈ triangleStrip ∧
      cornerCoordinate (holoMap (cornerInv 0) w) = w + (0, -(Real.log 2 / π)) + e w ∧
      cornerCoordinate (holoMap (cornerInv 0) w) ∈ strip ∧
      cornerPoint (cornerCoordinate (holoMap (cornerInv 0) w)) = holoMap (cornerInv 0) w := by
  refine ⟨fun w => equivRealProdCLM
      (Complex.log (1 + (-1 / 2) * (ContactIndependence.halfPlanePoint w)⁻¹) / (I * π)),
    2, endLimit_log_one_add endLimit_inv_halfPlanePoint _, fun w hw ht => ?_⟩
  obtain ⟨hP, hc, -⟩ := cornerInv_point hw.1 (show w.2 < 0 by linarith)
  set P := holoMap (cornerInv 0) w
  have hdeep : (cornerCoord P).2 < -1 := by rw [hc]; linarith
  have hs : P.1 < 1 / 2 := (cornerZone_subset le_rfl (show P ∈ cornerZone 1 from ⟨hP, hdeep⟩)).1
  refine ⟨hP, ?_, (cornerCoordinate_mem hP hs).1, cornerPoint_cornerCoordinate hP hs⟩
  rw [cornerCoordinate_eq_add_cornerShift hP hdeep, hc, add_assoc]
  congr 1
  set u := (ContactIndependence.halfPlanePoint w)⁻¹ with hu
  have hE : ContactIndependence.halfPlanePoint P = 1 - u := by
    have hne : cexp (-(π * I * equivRealProdCLM.symm w)) ≠ 1 := fun h => by
      have := congrArg (‖·‖) h
      simp [Complex.norm_exp, equivRealProdCLM_symm_apply] at this
      linarith
    have h1 := cornerExp_cornerInv (c := (0 : ℝ)) hne
    have e1 : cornerExp 0 (cornerInv 0 (equivRealProdCLM.symm w)) =
        ContactIndependence.halfPlanePoint P := by
      rw [cornerExp, ContactIndependence.halfPlanePoint]
      congr 1
      simp [P, holoMap]
      linear_combination (π * I) * (Complex.re_add_im (cornerInv 0
        (equivRealProdCLM.symm w))).symm
    rw [← e1, h1, hu, ContactIndependence.halfPlanePoint, ← Complex.exp_neg]
    congr 2
    simp [equivRealProdCLM_symm_apply]
    ring
  have hu2 : ‖-1 / 2 * u‖ < 1 := by
    rw [norm_mul, hu, norm_inv, ContactIndependence.norm_halfPlanePoint, ← Real.exp_neg, neg_neg]
    have : Real.exp (π * w.2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
    norm_num
    linarith
  have hne : 1 + -1 / 2 * u ≠ 0 := fun h => by
    rw [show -1 / 2 * u = -1 by linear_combination h] at hu2
    norm_num at hu2
  have hlog : Complex.log (1 + ContactIndependence.halfPlanePoint P) =
      ((Real.log 2 : ℝ) : ℂ) + Complex.log (1 + -1 / 2 * u) := by
    rw [hE, show 1 + (1 - u) = ((2 : ℝ) : ℂ) * (1 + -1 / 2 * u) by push_cast; ring,
      Complex.log_ofReal_mul two_pos hne]
  simp only [cornerShift, hlog]
  ext <;> simp [equivRealProdCLM_apply, div_mul_eq_div_div, Complex.div_I, hu, -Complex.ofNat_log]
  all_goals ring

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The limit at the puncture.** -/
theorem endLimit_comp_cornerInv {f : ℝ × ℝ → V} {l : ℝ → V}
    (h : EndLimit (f ∘ cornerPoint) l (-1)) :
    EndLimit (f ∘ holoMap (cornerInv 0)) l (-1) := by
  obtain ⟨e, T, he, hT⟩ := exists_cornerCoordinate_cornerInv
  refine ((h.comp_near (η := 1) (σ := -1) he (v := (0, -(Real.log 2 / π)))
    (fun s hs => by simpa using hs) (T₀ := T) (Φ := cornerCoordinate ∘ holoMap (cornerInv 0))
    fun w hw ht => ?_).congr (T₀ := T) fun w hw ht => ?_).congr_limit fun s _ => by simp
  · obtain ⟨-, e₁, e₂, -⟩ := hT w hw (by simpa using ht)
    exact ⟨by simpa using e₁, e₂⟩
  · obtain ⟨-, -, -, e₃⟩ := hT w hw (by simpa using ht)
    simp only [Function.comp_apply, e₃]

/-- **The limits in the filter of an end.** -/
theorem tendsto_of_endLimit {f : ℝ × ℝ → V} {l : ℝ → V} {σ : ℤˣ} (h : EndLimit f l σ)
    (hl : ContDiff ℝ 1 l) {lf : Filter ℝ}
    (hlf : Tendsto (fun t => ((σ : ℤ) : ℝ) * t) lf atTop) {s : ℝ} :
    Tendsto f ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ lf) (𝓝 (l s)) ∧
      Tendsto (fderivWithin ℝ f strip) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ lf)
        (𝓝 ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv l s))) := by
  set F : Filter (ℝ × ℝ) := (𝓝[Icc (0 : ℝ) 1] s) ×ˢ lf
  have hfst : Tendsto Prod.fst F (𝓝 s) := tendsto_fst.mono_right nhdsWithin_le_nhds
  have hhi : Tendsto (fun w : ℝ × ℝ => ((σ : ℤ) : ℝ) * w.2) F atTop := hlf.comp tendsto_snd
  have hstrip : ∀ᶠ w in F, w ∈ strip :=
    ((eventually_mem_nhdsWithin (a := s) (s := Icc (0 : ℝ) 1)).prod_inl lf).mono
      fun w hw => ⟨hw, mem_univ _⟩
  have habs : Tendsto (fun w : ℝ × ℝ => |w.2|) F atTop := by
    refine tendsto_atTop_mono (fun w => ?_) hhi
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [le_abs_self, neg_le_abs]
  have hzero : ∀ n : ℕ, Tendsto (fun w => iteratedFDerivWithin ℝ n
      (fun q => f q - l q.1) strip w) F (𝓝 0) := fun n => by
    obtain ⟨δ, hδ, C, R, hC⟩ := h.convergesAtEnd n
    refine squeeze_zero_norm' (a := fun w : ℝ × ℝ => |C| * Real.exp (-δ * |w.2|)) ?_ ?_
    · filter_upwards [hstrip, hhi.eventually_ge_atTop R] with w hw hR
      exact (hC w hw hR).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_nonneg _))
    · simpa using ((Real.tendsto_exp_atBot.comp
        (habs.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul |C|)
  constructor
  · have h0 : Tendsto (fun w => f w - l w.1) F (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2
        (by simpa [norm_iteratedFDerivWithin_zero] using (hzero 0).norm)
    simpa using h0.add ((hl.continuous.tendsto s).comp hfst)
  · have h1 : Tendsto (fderivWithin ℝ (fun q => f q - l q.1) strip) F (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.2
        (Tendsto.congr' ?_ (tendsto_zero_iff_norm_tendsto_zero.1 (hzero 1)))
      filter_upwards [hstrip] with w hw
      rw [← norm_iteratedFDerivWithin_one _ (TR.uniqueDiffOn_strip w hw)]
    have hd : ∀ w : ℝ × ℝ, HasFDerivAt (fun q : ℝ × ℝ => l q.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv l w.1)) w := fun w => by
      refine ((hl.differentiable (by simp) w.1).hasDerivAt.hasFDerivAt.comp w
        hasFDerivAt_fst).congr_fderiv ?_
      ext <;> simp
    have h2 : Tendsto (fun w : ℝ × ℝ => (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv l w.1)) F
        (𝓝 ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv l s))) :=
      ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) V
        (ContinuousLinearMap.fst ℝ ℝ ℝ)).continuous.comp
        (hl.continuous_deriv le_rfl)).tendsto s |>.comp hfst
    obtain ⟨T, -, -, -, hb, -⟩ := h.exists_bounds
    refine Tendsto.congr' ?_ (zero_add ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv l s)) ▸
      h1.add h2)
    filter_upwards [hstrip, hhi.eventually_ge_atTop (T + 1)] with w hw hT
    have hf : DifferentiableWithinAt ℝ f strip w := by
      have hm : FloerAnalysis.Transverse.endMap σ w ∈ halfStrip T := by
        refine ⟨(Transverse.endMap_mem_strip σ hw).1, ?_⟩
        show T ≤ (Transverse.endMap σ w).2
        rw [Transverse.endMap_apply]
        linarith
      have := ((hb.1.differentiableOn (by simp)) _ hm).comp w
        (Transverse.endMap σ).toContinuousLinearEquiv.differentiableAt.differentiableWithinAt
        (s := strip ∩ {q | T < ((σ : ℤ) : ℝ) * q.2}) fun q hq =>
          ⟨(Transverse.endMap_mem_strip σ hq.1).1, by
            show T ≤ (Transverse.endMap σ q).2
            rw [Transverse.endMap_apply]
            exact le_of_lt hq.2⟩
      refine ((this.congr (f₁ := f) (fun q _ => by simp [Transverse.endMap_endMap])
        (by simp [Transverse.endMap_endMap]))).mono_of_mem_nhdsWithin ?_
      exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
        ((isOpen_lt continuous_const (by fun_prop)).mem_nhds (show T < _ by linarith)))
    rw [fderivWithin_fun_sub (TR.uniqueDiffOn_strip w hw) hf
      (hd w).differentiableAt.differentiableWithinAt,
      (hd w).hasFDerivWithinAt.fderivWithin (TR.uniqueDiffOn_strip w hw),
      sub_add_cancel]

end FloerTheory.RectangleSigns

end
