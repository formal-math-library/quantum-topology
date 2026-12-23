/-
Maps read in space through a chart, and the arcs of shifts.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.Family
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.MiddleShift

/-!
# Maps read in space and arcs of shifts

A map which near a point is a map into space followed by a chart has there the differential of
the composite.  A shift of the middle loop which does not vanish at the middle gives an arc.

## Main results

* `HandleCalculus.chart_comp_spec`
* `HandleCalculus.isArc_shiftArc`, `HandleCalculus.IsMiddleShift.exists_of_ne`
* `HandleCalculus.shiftArc_window`, `HandleCalculus.windowParam_middleTime`
-/

noncomputable section

open Set Function Filter Real
open scoped Manifold ContDiff Topology

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y]

/-- A map which near a point is space followed by a chart: its differential there. -/
theorem chart_comp_spec {χ : E3 → Y} {f : ℝ × ℂ → Y} {g : ℝ × ℂ → E3}
    {p : ℝ × ℂ} (hg : ContDiffAt ℝ ∞ g p) (hχ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ χ (g p))
    (he : f =ᶠ[𝓝 p] χ ∘ g) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f p ∧
      (∀ v, (⟨f p, mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) f p v⟩ : TangentBundle (𝓡 3) Y) =
        tangentMap (𝓡 3) (𝓡 3) χ (⟨g p, fderiv ℝ g p v⟩ : TangentBundle (𝓡 3) E3)) ∧
      (Injective (fderiv ℝ g p) →
        Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) f p)) := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have hgd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) g p :=
    (hg.differentiableAt (by simp)).mdifferentiableAt
  have hd : (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f p : ℝ × ℂ →L[ℝ] E3) =
      (mfderiv (𝓡 3) (𝓡 3) χ (g p) : E3 →L[ℝ] E3).comp (fderiv ℝ g p) := by
    rw [he.mfderiv_eq, mfderiv_comp p (hχ.mdifferentiableAt (by simp)) hgd, mfderiv_eq_fderiv]
    rfl
  refine ⟨(hχ.contMDiffAt.comp p hg.contMDiffAt).congr_of_eventuallyEq he,
    fun v => Bundle.TotalSpace.ext he.self_of_nhds (heq_of_eq ?_), fun h => ?_⟩
  · exact DFunLike.congr_fun hd v
  · rw [show (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f p : ℝ × ℂ →L[ℝ] E3) = _ from hd]
    show Bijective (⇑(mfderiv (𝓡 3) (𝓡 3) χ (g p)) ∘ ⇑(fderiv ℝ g p))
    exact ((hχ.mfderivToContinuousLinearEquiv (by simp)).bijective).comp ⟨h,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (fderiv ℝ g p).toLinearMap)
        (by simp [Module.finrank_prod, Complex.finrank_real_complex])).1 h⟩

/-- A shift at the representative of a parameter. -/
theorem IsMiddleShift.eq_rep {r : ℝ} {D : ℝ → ℝ} (hD : IsMiddleShift r D) (t : ℝ) (n : ℤ) :
    D (t + n * (2 * π)) = D t := hD.periodic.int_mul n t

/-- Within the window the time of the middle loop is the parameter. -/
theorem windowParam_middleTime {t : ℝ} {n : ℤ} (ht : t ∈ Ioc (-π) π)
    (h : Int.fract (middleTime (t + n * (2 * π))) ≤ 1 / 2) :
    windowParam (middleTime (t + n * (2 * π))) = 4 / π * t := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, Int.fract (middleTime (t + n * (2 * π))) = middleTime t + k := by
    refine ⟨n - ⌊middleTime (t + n * (2 * π))⌋, ?_⟩
    rw [Int.fract]
    simp only [middleTime]
    push_cast
    field_simp
    ring
  have h0 := Int.fract_nonneg (middleTime (t + n * (2 * π)))
  have hm : -(1 / 4) < middleTime t ∧ middleTime t ≤ 3 / 4 := by
    simp only [middleTime]
    constructor
    · have : -(1 / 2) < t / (2 * π) := by
        rw [lt_div_iff₀ two_pi_pos]; linarith [ht.1]
      linarith
    · have : t / (2 * π) ≤ 1 / 2 := by
        rw [div_le_iff₀ two_pi_pos]; linarith [ht.2]
      linarith
  rw [hk] at h h0
  obtain rfl : k = 0 := by
    rcases lt_trichotomy k 0 with h' | h' | h'
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h'
      linarith
    · exact h'
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h'
      linarith
  rw [windowParam, hk, middleTime]
  simp only [Int.cast_zero]
  field_simp
  ring

variable {r : ℝ} {D : ℝ → ℝ}

/-- In the window the arc of a shift is the shift over the middle line. -/
theorem shiftArc_window (hD : IsMiddleShift r D) {t : ℝ} (ht : t ∈ Ioc (-π) π) :
    shiftArc D (4 / π * t) = ⟨-(4 / π) * D t, 4 / π * t⟩ := by
  simp only [shiftArc, show π / 4 * (4 / π * t) = t by field_simp]
  rcases le_or_gt (1 / 10) |t| with h | h
  · rw [hD.eq_zero t ht h, zero_mul]
  · rw [Cerf.bump_eq_one, mul_one]
    rw [abs_mul, abs_of_pos (div_pos four_pos pi_pos), div_mul_eq_mul_div, div_le_iff₀ pi_pos]
    linarith [pi_gt_three]

/-- A shift which moves the middle point gives an arc. -/
theorem isArc_shiftArc (hD : IsMiddleShift r D) (hr : r ≤ 1 / 10) (h0 : D 0 ≠ 0) :
    IsArc (shiftArc D) := by
  have e : shiftArc D = fun y : ℝ => ((-(4 / π) * (D (π / 4 * y) * Cerf.bump y) : ℝ) : ℂ) +
      (y : ℂ) * Complex.I := by
    funext y
    apply Complex.ext <;> simp [shiftArc]
  have hc : ContDiff ℝ ∞ (shiftArc D) := by
    rw [e]
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
      ((hD.contDiff.comp (contDiff_const.mul contDiff_id)).mul Cerf.contDiff_bump))).add
      (Complex.ofRealCLM.contDiff.mul contDiff_const)
  refine ⟨hc, fun y hy => ?_, fun y => ?_, rfl, ?_, fun y hy => ?_⟩
  · rw [shiftArc, Cerf.bump_eq_zero (by linarith), mul_zero, mul_zero]
    apply Complex.ext <;> simp
  · have h : HasDerivAt (Complex.imCLM ∘ shiftArc D) (deriv (shiftArc D) y).im y :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (hc.differentiable (by simp) y).hasDerivAt
    rw [h.unique (hasDerivAt_id y)]
    exact one_pos
  · simp [shiftArc, Cerf.bump_eq_one (show |(0 : ℝ)| ≤ 1 by simp), h0, pi_ne_zero]
  · have hyt : π / 4 * y ∈ Ioc (-π) π := by
      constructor <;> nlinarith [pi_pos, (abs_lt.1 hy).1, (abs_lt.1 hy).2]
    have e2 : y = 4 / π * (π / 4 * y) := by field_simp
    rw [e2, shiftArc_window hD hyt, ← e2]
    rcases le_or_gt (1 / 10) |π / 4 * y| with h | h
    · rw [hD.eq_zero _ hyt h]
      rw [show (⟨-(4 / π) * 0, y⟩ : ℂ) = (y : ℂ) * Complex.I by apply Complex.ext <;> simp]
      simpa using hy
    · refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      have h1 : |4 / π| ≤ 4 / 3 := by
        rw [abs_of_pos (div_pos four_pos pi_pos), div_le_div_iff₀ pi_pos three_pos]
        linarith [pi_gt_three]
      simp only [abs_mul, abs_neg]
      have h2 : |y| < 1 := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < π / 4)] at h
        nlinarith [pi_gt_three, abs_nonneg y]
      nlinarith [hD.abs_le (π / 4 * y), abs_nonneg (D (π / 4 * y)), abs_nonneg (4 / π)]

/-- **A shift may be made to move the middle point** without changing it at given parameters off
the middle. -/
theorem IsMiddleShift.exists_of_ne (hD : IsMiddleShift r D) (hr : 0 < r) {c : ℝ} (hc : 0 < c) :
    ∃ D', IsMiddleShift r D' ∧ D' 0 ≠ 0 ∧ ∀ t ∈ Ioc (-π) π, c ≤ |t| → D' t = D t := by
  rcases ne_or_eq (D 0) 0 with h | h
  · exact ⟨D, hD, h, fun _ _ _ => rfl⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((hD.contDiff.continuous.tendsto' 0 0 h).eventually (Metric.ball_mem_nhds 0 (half_pos hr)))
  set κ := min (min c δ) (1 / 10)
  have hκ : 0 < κ := lt_min (lt_min hc hδ) (by norm_num)
  have hκ1 : κ ≤ 1 / 10 := min_le_right _ _
  set b : ℝ → ℝ := fun s => Cerf.periodize (fun q : ℝ × ℂ => Cerf.bump (q.1 / κ * 2)) (s, 0)
  have hsupp : ∀ t : ℝ, κ ≤ |t| → Cerf.bump (t / κ * 2) = 0 := fun t ht =>
    Cerf.bump_eq_zero (by
      rw [abs_mul, abs_div, abs_of_pos hκ, abs_two]
      have : 1 ≤ |t| / κ := (one_le_div hκ).2 ht
      linarith)
  have hb : ContDiff ℝ ∞ b :=
    (Cerf.contDiff_periodize (f := fun q : ℝ × ℂ => Cerf.bump (q.1 / κ * 2))
      (Cerf.contDiff_bump.comp ((contDiff_fst.div_const κ).mul contDiff_const))
      (show κ < π by linarith [pi_gt_three]) fun t _ ht => hsupp t ht).comp
      (contDiff_id.prodMk contDiff_const)
  have hbt : ∀ t ∈ Ioc (-π) π, b t = Cerf.bump (t / κ * 2) := fun t ht => by
    have := Cerf.periodize_eq (fun q : ℝ × ℂ => Cerf.bump (q.1 / κ * 2)) 0 ht 0
    simpa [b] using this
  have h0π : (0 : ℝ) ∈ Ioc (-π) π := ⟨by linarith [pi_pos], pi_pos.le⟩
  refine ⟨fun s => D s + r / 2 * b s, ⟨hD.contDiff.add (contDiff_const.mul hb), fun s => ?_,
    fun s => ?_, fun t ht h' => ?_⟩, ?_, fun t ht h' => ?_⟩
  · simp only [hD.periodic s, b, Cerf.periodize_add]
  · obtain ⟨t, n, ht, rfl⟩ := Cerf.exists_eq_add_int s
    have hbn : b (t + n * (2 * π)) = b t := by
      simp only [b, Cerf.periodize_eq _ n ht]
      exact (hbt t ht).symm
    simp only [hD.eq_rep, hbn, hbt t ht]
    rcases le_or_gt κ |t| with h' | h'
    · rw [hsupp t h', mul_zero, add_zero]
      exact hD.abs_le t
    · have h1 : |D t| < r / 2 := by
        simpa [Real.dist_eq] using hball (y := t)
          (by simpa [Real.dist_eq] using h'.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (half_pos hr), abs_of_nonneg (Cerf.bump_mem_Icc _).1]
      nlinarith [(Cerf.bump_mem_Icc (t / κ * 2)).2]
  · simp only [hD.eq_zero t ht h', hbt t ht, hsupp t (hκ1.trans h'), mul_zero, add_zero]
  · simp [h, hbt 0 h0π, Cerf.bump_eq_one, hr.ne']
  · simp only [hbt t ht, hsupp t (((min_le_left _ _).trans (min_le_left _ _)).trans h'), mul_zero,
      add_zero]

end HandleCalculus

end
