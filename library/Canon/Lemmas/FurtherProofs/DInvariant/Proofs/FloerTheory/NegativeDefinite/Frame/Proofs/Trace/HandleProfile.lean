import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.BordismPresentation.Signature.Proofs.FourBound.BandFoot
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.CobordismMaps.TraceMaps

/-!
# Profiles of a two-handle in a saddle box

A point `(u, v)` of the handle `D² × D²` off the cocore and the core has two names, on the two
sides of a saddle box: the side point of `(u / |u|, |u| v)` and the exchanged one of
`(v / |v|, |v| u)`.  The point `handleBox (u, v)` of the box lies on the orbit of both, and flowed
for the time `-log (1 - |v|²)` the core disc and the cocore fill up the orbits of the saddle.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.handleBox`: the point of the box.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.highCoord`: the coordinates near the outer
  side of the handle.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_handleBox_eq`: the orbits between
  the sides are reached.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.injective_fderiv_handleFlow`,
  `injective_mfderiv_highCoord`. -/

open Set Filter Function

open Canon (circleDir exchangeCircles)

open Canon.FlowHandle (boxFlow boxDomain boxFlow_apply)

open Canon.BorromeanTubes (squeeze)

open Canon.RokhlinTrace (handleTube handleChart)

open FurtherProofs.DInvariant.BordismPresentation.Signature (sidePoint squeezeScale
  squeezeScale_pos squeeze_one)

open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

attribute [local instance] finrank_real_complex_fact'

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

/-! ### The point of the box -/

/-- The factor which puts a point of the handle on the orbit of its two side points. -/
def handleScale (p : ℂ × ℂ) : ℝ := √((1 + ‖p.2‖ ^ 2) / (1 + ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2))

/-- The point of the box at a point of the handle. -/
def handleBox (p : ℂ × ℂ) : ℂ × ℂ := (handleScale p • p.1, squeeze 1 p.2)

/-- The factor is positive. -/
theorem handleScale_pos (p : ℂ × ℂ) : 0 < handleScale p := Real.sqrt_pos.2 (by positivity)

/-- The factor is one on the rim of the core disc. -/
theorem handleScale_eq_one {p : ℂ × ℂ} (h : ‖p.1‖ = 1) : handleScale p = 1 := by
  rw [handleScale, h, one_pow, one_mul, div_self (by positivity), Real.sqrt_one]

/-- On the rim of the core disc the point of the box is the side point. -/
theorem handleBox_coe (z : Circle) (v : ℂ) : handleBox ((z : ℂ), v) = sidePoint (z, v) :=
  Prod.ext (by
    simp [handleBox, handleScale_eq_one (p := ((z : ℂ), v)) (Circle.norm_coe z), sidePoint]) rfl

/-- The first coordinate in the box stays in the unit disc. -/
theorem norm_handleBox_fst_le {p : ℂ × ℂ} (h : ‖p.1‖ ≤ 1) : ‖(handleBox p).1‖ ≤ 1 := by
  have hs : (‖(handleBox p).1‖) ^ 2 ≤ 1 := by
    rw [handleBox, norm_smul, Real.norm_of_nonneg (handleScale_pos p).le, mul_pow, handleScale,
      Real.sq_sqrt (by positivity), div_mul_eq_mul_div, div_le_one (by positivity)]
    nlinarith [norm_nonneg p.1]
  nlinarith [norm_nonneg (handleBox p).1]

/-- The handle lies in the box. -/
theorem handleBox_mem {p : ℂ × ℂ} (h : ‖p.1‖ ≤ 1) : handleBox p ∈ (boxDomain : Set (ℂ × ℂ)) :=
  ⟨(norm_handleBox_fst_le h).trans_lt one_lt_two,
    (Canon.BorromeanTubes.norm_squeeze_lt one_pos _).trans one_lt_two⟩

/-- A point of the handle whose cylinder height is not above the top is on the rim of the core
disc. -/
theorem norm_fst_eq_one_of_le {p : ℂ × ℂ} (hu : ‖p.1‖ ≤ 1) (hv : ‖p.2‖ < 1)
    (h : 1 - ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 ≤ ‖(handleBox p).1‖ * (1 - ‖p.2‖ ^ 2)) : ‖p.1‖ = 1 := by
  have h1 : 0 < 1 - ‖p.2‖ ^ 2 := by nlinarith [norm_nonneg p.2]
  have h2 := mul_le_of_le_one_left h1.le (norm_handleBox_fst_le hu)
  rcases eq_or_ne ‖p.2‖ 0 with h0 | h0
  · -- there the factor is one
    have hs : handleScale p = 1 := by simp [handleScale, h0]
    rw [handleBox, norm_smul, hs, h0] at h
    norm_num at h
    exact le_antisymm hu h
  · refine le_antisymm hu (not_lt.1 fun hlt => ?_)
    have : ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 < 1 * ‖p.2‖ ^ 2 :=
      mul_lt_mul_of_pos_right (by nlinarith [norm_nonneg p.1]) (by positivity)
    linarith

/-- The direction times the length. -/
theorem norm_smul_circleDir {a : ℂ} (h : a ≠ 0) : ‖a‖⁻¹ • a = (circleDir a : ℂ) := by
  rw [Canon.circleDir_coe h, Complex.real_smul, Complex.ofReal_inv]

/-- Flowed to the outer side the point of the box is the exchanged side point. -/
theorem boxFlow_handleBox_high {p : ℂ × ℂ} (hv : p.2 ≠ 0) :
    boxFlow (-Real.log ‖squeeze 1 p.2‖) (handleBox p) =
      (sidePoint (circleDir p.2, (‖p.2‖ : ℂ) * p.1)).swap := by
  have hn : ‖squeeze 1 p.2‖ = squeezeScale ‖p.2‖ * ‖p.2‖ := by
    rw [squeeze_one, norm_smul, Real.norm_of_nonneg (squeezeScale_pos _).le]
  have hpos : 0 < ‖squeeze 1 p.2‖ :=
    hn ▸ mul_pos (squeezeScale_pos _) (norm_pos_iff.2 hv)
  have hmul : ‖(‖p.2‖ : ℂ) * p.1‖ = ‖p.2‖ * ‖p.1‖ := by
    rw [norm_mul, Complex.norm_real, norm_norm]
  simp only [boxFlow_apply, neg_neg, Real.exp_log hpos, Real.exp_neg, handleBox, sidePoint,
    Prod.swap_prod_mk]
  refine Prod.ext ?_ ?_ <;> dsimp only
  · rw [squeeze_one ((‖p.2‖ : ℂ) * p.1), hmul, ← Complex.real_smul, smul_smul, smul_smul, hn]
    congr 1
    rw [squeezeScale, squeezeScale, handleScale, Real.sqrt_div (by positivity), mul_pow,
      mul_comm (‖p.2‖ ^ 2) (‖p.1‖ ^ 2)]
    have : √(1 + ‖p.2‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have : √(1 + ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    field_simp
  · refine Eq.trans ?_ (norm_smul_circleDir hv)
    rw [hn, squeeze_one, smul_smul, mul_inv, mul_comm _ (squeezeScale _), ← mul_assoc,
      mul_inv_cancel₀ (squeezeScale_pos _).ne', one_mul]

/-- Flowed to the inner side the point of the box is the side point. -/
theorem boxFlow_handleBox_low {p : ℂ × ℂ} (hu : p.1 ≠ 0) :
    boxFlow (Real.log ‖(handleBox p).1‖) (handleBox p) =
      sidePoint (circleDir p.1, (‖p.1‖ : ℂ) * p.2) := by
  have hn : ‖(handleBox p).1‖ = handleScale p * ‖p.1‖ := by
    rw [handleBox, norm_smul, Real.norm_of_nonneg (handleScale_pos p).le]
  have hpos : 0 < ‖(handleBox p).1‖ :=
    hn ▸ mul_pos (handleScale_pos p) (norm_pos_iff.2 hu)
  have hmul : ‖(‖p.1‖ : ℂ) * p.2‖ = ‖p.1‖ * ‖p.2‖ := by
    rw [norm_mul, Complex.norm_real, norm_norm]
  simp only [boxFlow_apply, Real.exp_log hpos, Real.exp_neg]
  refine Prod.ext ?_ ?_
  · show _ • handleScale p • p.1 = ((circleDir p.1 : Circle) : ℂ)
    rw [hn, smul_smul, mul_inv, mul_comm _ (handleScale p), ← mul_assoc,
      mul_inv_cancel₀ (handleScale_pos p).ne', one_mul, norm_smul_circleDir hu]
  · show _ • squeeze 1 p.2 = squeeze 1 ((‖p.1‖ : ℂ) * p.2)
    rw [squeeze_one p.2, squeeze_one ((‖p.1‖ : ℂ) * p.2), hmul, ← Complex.real_smul, smul_smul,
      smul_smul, hn]
    congr 1
    rw [squeezeScale, squeezeScale, handleScale, Real.sqrt_div (by positivity), mul_pow]
    have : √(1 + ‖p.2‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have : √(1 + ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    field_simp

/-- The two names of a point of the handle are exchanged. -/
theorem exchangeCircles_handleTube {p : ℂ × ℂ} (hu : p.1 ≠ 0) (hv : p.2 ≠ 0) :
    exchangeCircles (circleDir p.1, (‖p.1‖ : ℂ) * p.2) =
      (circleDir p.2, (‖p.2‖ : ℂ) * p.1) := by
  have hn : 0 < ‖p.1‖ := norm_pos_iff.2 hu
  refine Prod.ext (Circle.ext ?_) ?_
  · show ((Circle.exp ((‖p.1‖ : ℂ) * p.2).arg : Circle) : ℂ) = _
    rw [Complex.arg_real_mul _ hn, ← norm_smul_circleDir hv, Circle.coe_exp, eq_inv_smul_iff₀
      (norm_ne_zero_iff.2 hv), Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
  · show (‖(‖p.1‖ : ℂ) * p.2‖ : ℂ) * (circleDir p.1 : ℂ) = _
    rw [norm_mul, Complex.norm_real, norm_norm, Canon.circleDir_coe hu, Complex.ofReal_mul]
    have : (‖p.1‖ : ℂ) ≠ 0 := by simpa using hu
    field_simp

/-! ### The orbits filled by the handle -/

/-- The radial profile of the cocore increases. -/
theorem mul_squeezeScale_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    a * squeezeScale a < b * squeezeScale b := by
  rw [squeezeScale, squeezeScale, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_lt_div_iff₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 (by positivity))]
  refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (ha.trans hab.le) (Real.sqrt_nonneg _)) ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  nlinarith

/-- The radial profile of the cocore, moved along the orbits, increases. -/
theorem strictMonoOn_stretch :
    StrictMonoOn (fun r : ℝ => r * squeezeScale r / (1 - r ^ 2)) (Ico 0 1) := by
  intro a ha b hb hab
  have hb2 : 0 < 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
  have ha2 : 0 < 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  exact (div_lt_div_of_pos_right (mul_squeezeScale_lt ha.1 hab) ha2).trans_le
    (div_le_div_of_nonneg_left (mul_nonneg hb.1 (squeezeScale_pos b).le) hb2
      (by nlinarith [ha.1]))

/-- The cocore, moved along the orbits, is injective. -/
theorem injOn_stretch : InjOn (fun v : ℂ => (1 - ‖v‖ ^ 2)⁻¹ • squeeze 1 v) (Metric.ball 0 1) := by
  intro v hv w hw h
  rw [mem_ball_zero_iff] at hv hw
  have hc : ∀ x : ℂ, ‖x‖ < 1 → 0 < (1 - ‖x‖ ^ 2)⁻¹ * squeezeScale ‖x‖ := fun x hx =>
    mul_pos (inv_pos.2 (by nlinarith [norm_nonneg x])) (squeezeScale_pos _)
  simp only [squeeze_one, smul_smul] at h
  have hn := congrArg norm h
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (hc v hv).le, Real.norm_of_nonneg (hc w hw).le]
    at hn
  have he : ‖v‖ = ‖w‖ := strictMonoOn_stretch.injOn ⟨norm_nonneg v, hv⟩ ⟨norm_nonneg w, hw⟩
    (by simp only [div_eq_mul_inv]; linarith)
  rw [he] at h
  exact smul_right_injective ℂ (hc w hw).ne' h

/-- The cocore, moved along the orbits, fills the plane. -/
theorem exists_stretch_eq (x : ℂ) : ∃ v : ℂ, ‖v‖ < 1 ∧ (1 - ‖v‖ ^ 2)⁻¹ • squeeze 1 v = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, by simp, by simp [Canon.BorromeanTubes.squeeze_zero]⟩
  obtain ⟨r, ⟨hr0, hr1⟩, hr⟩ : ∃ r ∈ Icc (0 : ℝ) 1, r * squeezeScale r - ‖x‖ * (1 - r ^ 2) = 0 := by
    have hc : Continuous fun r : ℝ => r * squeezeScale r - ‖x‖ * (1 - r ^ 2) := by
      refine (continuous_id.mul ?_).sub (by fun_prop)
      exact Continuous.inv₀ (by fun_prop) fun r => (Real.sqrt_pos.2 (by positivity)).ne'
    refine intermediate_value_Icc zero_le_one hc.continuousOn ⟨?_, ?_⟩
    · simp
    · simpa using (squeezeScale_pos 1).le
  have hlt : r < 1 := lt_of_le_of_ne hr1 fun e => by
    subst e
    linarith [squeezeScale_pos 1]
  have hn : ‖(r / ‖x‖) • x‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (norm_ne_zero_iff.2 hx)]
  refine ⟨(r / ‖x‖) • x, hn.trans_lt hlt, ?_⟩
  have h2 : (1 - r ^ 2) ≠ 0 := by nlinarith
  rw [squeeze_one, hn, smul_smul, smul_smul,
    show (1 - r ^ 2)⁻¹ * squeezeScale r * (r / ‖x‖) = 1 by
      field_simp
      linarith, one_smul]

/-- An orbit from the inner side which passes above the top of the cylinder meets the handle. -/
theorem exists_handleBox_eq (z : Circle) {w : ℂ} {d : ℝ}
    (hd : 1 < Real.exp d * (1 - ‖w‖ ^ 2)) :
    ∃ p : ℂ × ℂ, ‖p.1‖ ≤ 1 ∧ ‖p.2‖ < 1 ∧
      boxFlow (d + Real.log (1 - ‖p.2‖ ^ 2)) (sidePoint (z, w)) = handleBox p := by
  obtain ⟨V, hV, hVe⟩ := exists_stretch_eq (Real.exp d • squeeze 1 w)
  have hpos : 0 < 1 - ‖V‖ ^ 2 := by nlinarith [norm_nonneg V]
  set a := Real.exp (-d) / (1 - ‖V‖ ^ 2) with ha
  have ha0 : 0 < a := div_pos (Real.exp_pos _) hpos
  rw [inv_smul_eq_iff₀ hpos.ne', smul_smul] at hVe
  clear_value a
  have hsq : squeeze 1 V = a⁻¹ • squeeze 1 w := by
    rw [hVe, ha, inv_div, Real.exp_neg, div_inv_eq_mul]
  have ha1 : a ≤ 1 := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 : ‖squeeze 1 V‖ ≤ ‖squeeze 1 w‖ := by
      rw [hsq, norm_smul, norm_inv, Real.norm_of_nonneg ha0.le]
      exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hlt.le)
    have h2 : ‖V‖ ≤ ‖w‖ := by
      by_contra h3
      rw [not_le] at h3
      have h4 := mul_squeezeScale_lt (norm_nonneg w) h3
      rw [squeeze_one, squeeze_one, norm_smul, norm_smul,
        Real.norm_of_nonneg (squeezeScale_pos _).le,
        Real.norm_of_nonneg (squeezeScale_pos _).le] at h1
      linarith
    have h5 : 1 - ‖w‖ ^ 2 ≤ 1 - ‖V‖ ^ 2 := by nlinarith [norm_nonneg V]
    rw [ha, lt_div_iff₀ hpos, one_mul, Real.exp_neg] at hlt
    have := mul_lt_mul_of_pos_left hlt (Real.exp_pos d)
    rw [mul_inv_cancel₀ (Real.exp_ne_zero d)] at this
    nlinarith [Real.exp_pos d]
  have hDd : 0 < 1 + ‖V‖ ^ 2 - a ^ 2 * ‖V‖ ^ 2 := by
    nlinarith [sq_nonneg ‖V‖, pow_le_one₀ (n := 2) ha0.le ha1]
  set ρ := a / √(1 + ‖V‖ ^ 2 - a ^ 2 * ‖V‖ ^ 2) with hρ
  clear_value ρ
  have hρ0 : 0 < ρ := hρ ▸ div_pos ha0 (Real.sqrt_pos.2 hDd)
  have hρ1 : ρ ≤ 1 := by
    rw [hρ, div_le_one (Real.sqrt_pos.2 hDd), Real.le_sqrt ha0.le hDd.le]
    nlinarith [sq_nonneg ‖V‖, pow_le_one₀ (n := 2) ha0.le ha1]
  have hnρ : ‖ρ • (z : ℂ)‖ = ρ := by
    rw [norm_smul, Real.norm_of_nonneg hρ0.le, Circle.norm_coe, mul_one]
  have hscale : handleScale (ρ • (z : ℂ), V) * ρ = a := by
    refine (pow_left_inj₀ (mul_pos (handleScale_pos _) hρ0).le ha0.le two_ne_zero).1 ?_
    rw [mul_pow, handleScale, Real.sq_sqrt (by positivity), hnρ, hρ, div_pow, Real.sq_sqrt hDd.le]
    dsimp only
    rw [show 1 + a ^ 2 / (1 + ‖V‖ ^ 2 - a ^ 2 * ‖V‖ ^ 2) * ‖V‖ ^ 2 =
      (1 + ‖V‖ ^ 2) / (1 + ‖V‖ ^ 2 - a ^ 2 * ‖V‖ ^ 2) by field_simp; ring]
    field_simp
    exact div_self (by nlinarith)
  refine ⟨(ρ • (z : ℂ), V), hnρ.trans_le hρ1, hV, ?_⟩
  simp only [boxFlow_apply, sidePoint, handleBox, smul_smul, hscale]
  refine Prod.ext ?_ ?_
  · show _ • (z : ℂ) = a • (z : ℂ)
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hpos, ha, div_eq_mul_inv]
  · show _ • squeeze 1 w = squeeze 1 V
    rw [hVe, Real.exp_add, Real.exp_log hpos, mul_comm]

/-! ### Smoothness and immersion -/

/-- The point of the box depends smoothly. -/
theorem contDiff_handleBox : ContDiff ℝ ∞ handleBox := by
  have h : ContDiff ℝ ∞ handleScale := by
    refine ((contDiff_const.add (contDiff_snd.norm_sq ℝ)).div (contDiff_const.add
      ((contDiff_fst.norm_sq ℝ).mul (contDiff_snd.norm_sq ℝ))) fun p => ?_).sqrt fun p => ?_
    · exact (by positivity : (0 : ℝ) < 1 + ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2).ne'
    · exact (by positivity : (0 : ℝ) < (1 + ‖p.2‖ ^ 2) / (1 + ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2)).ne'
  exact (h.smul contDiff_fst).prodMk (((Canon.BorromeanTubes.isLocalDiffeomorph_squeeze
    one_ne_zero).contMDiff.contDiff).comp contDiff_snd)

/-- A radial map with positive radial derivative is an immersion. -/
theorem eq_zero_of_fderiv_radial {γ : ℝ → ℝ} {d : ℝ} {u a : ℂ} (hγ : HasDerivAt γ d (‖u‖ ^ 2))
    (h0 : 0 < γ (‖u‖ ^ 2)) (h1 : 0 < γ (‖u‖ ^ 2) + 2 * d * ‖u‖ ^ 2)
    (h : fderiv ℝ (fun x : ℂ => γ (‖x‖ ^ 2) • x) u a = 0) : a = 0 := by
  have hs : HasFDerivAt (fun x : ℂ => γ (‖x‖ ^ 2) • x) _ u :=
    (hγ.comp_hasFDerivAt u (hasStrictFDerivAt_norm_sq u).hasFDerivAt).smul
      (hasFDerivAt_id (𝕜 := ℝ) u)
  rw [HasFDerivAt.fderiv hs] at h
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_eq_mul, nsmul_eq_mul,
    coe_innerSL_apply, comp_apply] at h
  have hi := congrArg (fun x => ⟪u, x⟫) h
  simp only [inner_add_right, inner_smul_right, inner_zero_right, real_inner_self_eq_norm_sq] at hi
  have hua : ⟪u, a⟫ = 0 := by
    refine (mul_eq_zero.1 (?_ : (γ (‖u‖ ^ 2) + 2 * d * ‖u‖ ^ 2) * ⟪u, a⟫ = 0)).resolve_left h1.ne'
    push_cast at hi ⊢
    linarith
  rw [hua] at h
  simpa [h0.ne'] using h

/-- The flow time from the level of `v₀` to that of `v`, along which the box is followed. -/
def flowShift (v₀ : ℂ) (v : ℂ) : ℝ := Real.log (1 - ‖v₀‖ ^ 2) - Real.log (1 - ‖v‖ ^ 2)

/-- The flowed point of the box depends smoothly below the outer side. -/
theorem contDiffAt_handleFlow (v₀ : ℂ) {p : ℂ × ℂ} (hp : ‖p.2‖ < 1) :
    ContDiffAt ℝ ∞ (fun q => boxFlow (flowShift v₀ q.2) (handleBox q)) p := by
  have hne : (1 : ℝ) - ‖p.2‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg p.2]
  have ht : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => flowShift v₀ q.2) p :=
    contDiffAt_const.sub ((contDiffAt_const.sub (contDiffAt_snd.norm_sq ℝ)).log hne)
  simp only [boxFlow_apply]
  exact (ht.neg.exp.smul contDiff_handleBox.fst.contDiffAt).prodMk
    (ht.exp.smul contDiff_handleBox.snd.contDiffAt)

/-- The flowed point of the box is an immersion below the outer side. -/
theorem injective_fderiv_handleFlow {p₀ : ℂ × ℂ} (hv : ‖p₀.2‖ < 1) :
    Injective (fderiv ℝ (fun q => boxFlow (flowShift p₀.2 q.2) (handleBox q)) p₀) := by
  obtain ⟨u₀, v₀⟩ := p₀
  set G := fun q : ℂ × ℂ => boxFlow (flowShift v₀ q.2) (handleBox q)
  set D := fderiv ℝ G (u₀, v₀)
  have hG : HasFDerivAt G D (u₀, v₀) :=
    ((contDiffAt_handleFlow v₀ hv).differentiableAt (by simp)).hasFDerivAt
  have hv2 : 0 < 1 - ‖v₀‖ ^ 2 := by
    have : ‖v₀‖ < 1 := hv
    nlinarith [norm_nonneg v₀]
  refine (injective_iff_map_eq_zero D).2 fun ⟨a, b⟩ hab => ?_
  -- the second coordinate is a radial map of the cocore
  set γ₂ : ℝ → ℝ := fun x => (1 - ‖v₀‖ ^ 2) / ((1 - x) * √(1 + x)) with hγ₂
  have hx : (0 : ℝ) ≤ ‖v₀‖ ^ 2 := sq_nonneg _
  have hsq : 0 < √(1 + ‖v₀‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  obtain ⟨d₂, hd₂, h₂⟩ : ∃ d, HasDerivAt γ₂ d (‖v₀‖ ^ 2) ∧
      0 < γ₂ (‖v₀‖ ^ 2) + 2 * d * ‖v₀‖ ^ 2 := by
    have hder := ((hasDerivAt_id (‖v₀‖ ^ 2)).const_sub 1).mul
      (((hasDerivAt_id (‖v₀‖ ^ 2)).const_add 1).sqrt (by simp; positivity))
    refine ⟨_, (hasDerivAt_const (‖v₀‖ ^ 2) (1 - ‖v₀‖ ^ 2)).div hder
      (mul_pos hv2 hsq).ne', ?_⟩
    simp only [hγ₂, id_eq]
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + ‖v₀‖ ^ 2 by positivity)
    generalize ‖v₀‖ ^ 2 = x at *
    generalize √(1 + x) = s at *
    field_simp
    nlinarith
  have hloc : ∀ᶠ q in 𝓝 (u₀, v₀), (G q).2 = γ₂ (‖q.2‖ ^ 2) • q.2 := by
    filter_upwards [(continuous_snd.norm.tendsto (u₀, v₀)).eventually_lt_const hv] with q hq
    have hq2 : 0 < 1 - ‖q.2‖ ^ 2 := by nlinarith [norm_nonneg q.2]
    simp only [G, boxFlow_apply, handleBox, flowShift, squeeze_one, smul_smul]
    rw [Real.exp_sub, Real.exp_log hv2, Real.exp_log hq2, squeezeScale, hγ₂]
    congr 1
    field_simp
  have hb : b = 0 := by
    refine eq_zero_of_fderiv_radial (u := v₀) hd₂ (div_pos hv2 (mul_pos hv2 hsq)) h₂ ?_
    have hf : DifferentiableAt ℝ (fun x : ℂ => γ₂ (‖x‖ ^ 2) • x) v₀ :=
      (hd₂.differentiableAt.comp v₀
        (contDiff_norm_sq (n := 1) ℝ).differentiable_one.differentiableAt).smul
          differentiableAt_id
    have h1 : HasFDerivAt (fun q : ℂ × ℂ => γ₂ (‖q.2‖ ^ 2) • q.2)
        ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp D) (u₀, v₀) :=
      hG.snd.congr_of_eventuallyEq (hloc.mono fun q hq => hq.symm)
    have h2 : HasFDerivAt (fun q : ℂ × ℂ => γ₂ (‖q.2‖ ^ 2) • q.2)
        ((fderiv ℝ (fun x : ℂ => γ₂ (‖x‖ ^ 2) • x) v₀).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))
        (u₀, v₀) := HasFDerivAt.comp (g := fun x : ℂ => γ₂ (‖x‖ ^ 2) • x)
          (f := fun q : ℂ × ℂ => q.2) (u₀, v₀) hf.hasFDerivAt hasFDerivAt_snd
    exact ((DFunLike.congr_fun (h1.unique h2) (a, b)).symm).trans (congrArg Prod.snd hab)
  subst hb
  -- at the level of the point the first coordinate is a radial map of the core disc
  set γ₁ : ℝ → ℝ := fun x => √((1 + ‖v₀‖ ^ 2) / (1 + x * ‖v₀‖ ^ 2)) with hγ₁
  obtain ⟨d₁, hd₁, h₁⟩ : ∃ d, HasDerivAt γ₁ d (‖u₀‖ ^ 2) ∧
      0 < γ₁ (‖u₀‖ ^ 2) + 2 * d * ‖u₀‖ ^ 2 := by
    have hpos : 0 < 1 + ‖u₀‖ ^ 2 * ‖v₀‖ ^ 2 := by positivity
    have hq : 0 < (1 + ‖v₀‖ ^ 2) / (1 + ‖u₀‖ ^ 2 * ‖v₀‖ ^ 2) := by positivity
    refine ⟨_, ((hasDerivAt_const (‖u₀‖ ^ 2) (1 + ‖v₀‖ ^ 2)).div
      (((hasDerivAt_id (‖u₀‖ ^ 2)).mul_const (‖v₀‖ ^ 2)).const_add 1) hpos.ne').sqrt hq.ne', ?_⟩
    simp only [hγ₁, id_eq]
    have hs := Real.sq_sqrt hq.le
    have hs0 : 0 < √((1 + ‖v₀‖ ^ 2) / (1 + ‖u₀‖ ^ 2 * ‖v₀‖ ^ 2)) := Real.sqrt_pos.2 hq
    generalize ‖u₀‖ ^ 2 = x at *
    generalize ‖v₀‖ ^ 2 = y at *
    generalize √((1 + y) / (1 + x * y)) = s at *
    rw [eq_div_iff hpos.ne'] at hs
    field_simp
    nlinarith
  have ha : a = 0 := by
    refine eq_zero_of_fderiv_radial (u := u₀) hd₁ (Real.sqrt_pos.2 (by positivity)) h₁ ?_
    have e : (fun x : ℂ => γ₁ (‖x‖ ^ 2) • x) = fun x => (G (x, v₀)).1 := funext fun x => by
      simp [G, boxFlow_apply, handleBox, flowShift, hγ₁, handleScale]
    have hd : HasFDerivAt (fun x => (G (x, v₀)).1) (((ContinuousLinearMap.fst ℝ ℂ ℂ).comp D).comp
        (ContinuousLinearMap.inl ℝ ℂ ℂ)) u₀ :=
      HasFDerivAt.comp (g := fun q => (G q).1) (f := fun x : ℂ => (x, v₀)) u₀ hG.fst
        (hasFDerivAt_prodMk_left u₀ v₀)
    rw [e, hd.fderiv]
    exact congrArg Prod.fst hab
  rw [ha]
  rfl

/-- The coordinates near the outer side: the exchanged tube point and the length of `v`. -/
def highCoord (p : ℂ × ℂ) : (Circle × ℂ) × ℝ := ((circleDir p.2, (‖p.2‖ : ℂ) * p.1), ‖p.2‖)

/-- The coordinates near the outer side are smooth. -/
theorem contMDiffAt_highCoord {p : ℂ × ℂ} (hp : p.2 ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (((𝓡 1).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℝ)) ∞ highCoord p := by
  have hn : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => ‖q.2‖) p := contDiffAt_snd.norm ℝ hp
  exact (((Canon.RokhlinTrace.contMDiffOn_circleDir.contMDiffAt
    (isOpen_compl_singleton.mem_nhds hp)).comp p contDiff_snd.contMDiff.contMDiffAt).prodMk
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp p hn).mul contDiffAt_fst).contMDiffAt).prodMk
        hn.contMDiffAt

/-- The coordinates near the outer side are an immersion. -/
theorem injective_mfderiv_highCoord {p : ℂ × ℂ} (hp : p.2 ≠ 0) :
    Injective (mfderiv 𝓘(ℝ, ℂ × ℂ) (((𝓡 1).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℝ)) highCoord p) := by
  let P : (Circle × ℂ) × ℝ → ℂ × ℂ := fun q => ((q.2 : ℂ)⁻¹ * q.1.2, (q.2 : ℂ) * q.1.1)
  have hn : (‖p.2‖ : ℂ) ≠ 0 := by simpa using hp
  have hP : MDifferentiableAt (((𝓡 1).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℂ) P (highCoord p) := by
    have hr : ContMDiffAt (((𝓡 1).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
        (fun q : (Circle × ℂ) × ℝ => (q.2 : ℂ)) (highCoord p) :=
      Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp _ contMDiffAt_snd
    have hz : ContMDiffAt (((𝓡 1).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
        (fun q : (Circle × ℂ) × ℝ => (q.1.1 : ℂ)) (highCoord p) :=
      (contMDiff_coe_sphere (n := 1)).contMDiffAt.comp _ (contMDiffAt_fst.comp _ contMDiffAt_fst)
    have hw : ContMDiffAt (((𝓡 1).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
        (fun q : (Circle × ℂ) × ℝ => q.1.2) (highCoord p) :=
      contMDiffAt_snd.comp (highCoord p) contMDiffAt_fst
    have hG : ContDiffAt ℝ ∞ (fun x : ℂ × ℂ × ℂ => (x.1⁻¹ * x.2.2, x.1 * x.2.1))
        ((((highCoord p).2 : ℂ), ((highCoord p).1.1 : ℂ), (highCoord p).1.2)) :=
      ((contDiffAt_fst.inv hn).mul contDiffAt_snd.snd).prodMk
        (contDiffAt_fst.mul contDiffAt_snd.fst)
    exact (hG.contMDiffAt.comp (highCoord p)
      (hr.prodMk_space (hz.prodMk_space hw))).mdifferentiableAt (by simp)
  refine Manifold.injective_mfderiv_of_comp_eventuallyEq
    ((contMDiffAt_highCoord hp).mdifferentiableAt (by simp)) hP
    (Φ := id) ((continuous_snd.tendsto p).eventually_ne hp |>.mono fun q hq => ?_) ?_
  · refine Prod.ext ?_ ?_
    · exact inv_mul_cancel_left₀ (by simpa [highCoord] using hq) _
    · show (‖q.2‖ : ℂ) * (circleDir q.2 : ℂ) = q.2
      rw [Canon.circleDir_coe hq, mul_inv_cancel_left₀ (by simpa using hq)]
  · rw [mfderiv_id]
    exact injective_id

/-- The radius in the collar of the outer side. -/
def highProfile (r : ℝ) : ℝ := (1 - r ^ 2) * √(1 + r ^ 2) / r

/-- The radius in the collar is positive below the outer side. -/
theorem highProfile_pos {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : 0 < highProfile r :=
  div_pos (mul_pos (by nlinarith) (Real.sqrt_pos.2 (by positivity))) h0

/-- The time of the flow in the radius of the collar. -/
theorem log_highProfile {v : ℂ} (h0 : v ≠ 0) (h1 : ‖v‖ < 1) :
    Real.log (highProfile ‖v‖) = Real.log (1 - ‖v‖ ^ 2) - Real.log ‖squeeze 1 v‖ := by
  have hn := norm_pos_iff.2 h0
  have h2 : 0 < 1 - ‖v‖ ^ 2 := by nlinarith
  rw [squeeze_one, norm_smul, Real.norm_of_nonneg (squeezeScale_pos _).le,
    ← Real.log_div h2.ne' (mul_pos (squeezeScale_pos _) hn).ne', highProfile, squeezeScale]
  congr 1
  field_simp

/-- The radius is smooth off zero and decreases through zero at the outer side. -/
theorem highProfile_spec : ContDiffAt ℝ ∞ highProfile 1 ∧ deriv highProfile 1 < 0 := by
  refine ⟨((contDiffAt_const.sub (contDiffAt_id.pow 2)).mul ((contDiffAt_const.add
    (contDiffAt_id.pow 2)).sqrt (by norm_num))).div contDiffAt_id one_ne_zero, ?_⟩
  have h : HasDerivAt highProfile _ 1 := (((hasDerivAt_pow 2 (1 : ℝ)).const_sub 1).mul
    (((hasDerivAt_pow 2 (1 : ℝ)).const_add 1).sqrt (by norm_num))).div (hasDerivAt_id (1 : ℝ))
      one_ne_zero
  rw [h.deriv]
  norm_num

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
