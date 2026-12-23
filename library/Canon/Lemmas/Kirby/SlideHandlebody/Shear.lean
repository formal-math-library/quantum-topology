/-
Shears of the coordinates about the discs of a rounded handle.
-/
import Canon.Lemmas.Analysis.FibrewiseInverse
import Canon.Lemmas.Kirby.SlideHandlebody.DiscPush
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Shears across the discs

A compactly supported function `G` of `(Re Z, u)` gives a compactly supported isotopy of the
coordinates `(Z, u)` that keeps `Re Z` and `u` and, for `|Im Z| ≤ 3`, ends by lowering `Im Z` by
`2 G`.  So it reflects a curve on the graph of `G` in the plane `Im Z = 0`, and keeps the
horizontal components of vectors there.

## Main results

* `Kirby.SlideHandlebody.exists_shearIsotopy`: the isotopy.
-/

open Set Metric Filter Function
open scoped ContDiff Topology

noncomputable section

namespace Kirby.SlideHandlebody

/-- The profile of a shear: one on `[-1, 1]`, zero outside `(-2, 2)`. -/
def shearProfile : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- A point of the coordinates from the three real ones `((t, Re Z, u), Im Z)`. -/
theorem contDiff_shearParam :
    ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => ((p.1, p.2.1.re, p.2.2), p.2.1.im) :=
  (contDiff_fst.prodMk ((Complex.reCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).prodMk
    (contDiff_snd.comp contDiff_snd))).prodMk
    (Complex.imCLM.contDiff.comp (contDiff_fst.comp contDiff_snd))

/-- **Shears.**  For a compactly supported function `G` of `(Re Z, u)` there is a compactly
supported isotopy that keeps `Re Z` and `u`, moves nothing over the zeros of `G` and, for
`|Im Z| ≤ 3`, ends with `Im Z ↦ Im Z - 2 G`. -/
theorem exists_shearIsotopy {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (hs : HasCompactSupport G) :
    ∃ I : DiscIsotopy,
      (∀ t Z u, (I.toFun t (Z, u)).1.re = Z.re ∧ (I.toFun t (Z, u)).2 = u) ∧
      (∀ t Z u, G (Z.re, u) = 0 → I.toFun t (Z, u) = (Z, u)) ∧
      (∀ Z u, |Z.im| ≤ 3 →
        I.toFun 1 (Z, u) = (⟨Z.re, Z.im - 2 * G (Z.re, u)⟩, u)) ∧
      ∀ p ∈ I.support, (p.1.re, p.2) ∈ tsupport G := by
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hG.continuous
  have hbd : HasCompactSupport (deriv shearProfile) := shearProfile.hasCompactSupport.deriv
  obtain ⟨C, hC⟩ := hbd.exists_bound_of_continuous
    ((contDiff_infty_iff_deriv.1 shearProfile.contDiff).2.continuous)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set R : ℝ := 3 + 2 * M * C + 1 with hR
  have hMC : 0 ≤ 2 * M * C := by positivity
  have hR0 : 0 < R := by linarith
  set amp : ℝ × ℝ × ℝ → ℝ := fun p => 2 * Real.smoothTransition p.1 * G p.2 with hamp
  have hamps : ContDiff ℝ ∞ amp := (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp contDiff_fst)).mul (hG.comp contDiff_snd)
  have hampM : ∀ p, |amp p| ≤ 2 * M := fun p => by
    rw [hamp, abs_mul, abs_mul, abs_two, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    nlinarith [Real.smoothTransition.le_one p.1, Real.smoothTransition.nonneg p.1,
      abs_nonneg (G p.2), (Real.norm_eq_abs _).symm.trans_le (hM p.2)]
  set f : (ℝ × ℝ × ℝ) × ℝ → ℝ := fun x => x.2 - amp x.1 * shearProfile (x.2 / R) with hf
  have hfs : ContDiff ℝ ∞ f := contDiff_snd.sub
    ((hamps.comp contDiff_fst).mul (shearProfile.contDiff.comp (contDiff_snd.div_const R)))
  have hfd : ∀ p y, 0 < deriv (fun y => f (p, y)) y := fun p y => by
    have hd : HasDerivAt (fun y => f (p, y))
        (1 - amp p * (deriv shearProfile (y / R) * (1 / R))) y := by
      have hs1 : HasDerivAt (fun y => shearProfile (y / R))
          (deriv shearProfile (y / R) * (1 / R)) y :=
        (((shearProfile.contDiff (n := 1)).differentiable (by simp)) _).hasDerivAt.comp y
          ((hasDerivAt_id' y).div_const R)
      exact (hasDerivAt_id' y).sub (hs1.const_mul (amp p))
    rw [hd.deriv]
    have h1 : |amp p * deriv shearProfile (y / R)| ≤ 2 * M * C := by
      rw [abs_mul]
      exact mul_le_mul (hampM p) ((Real.norm_eq_abs _).symm.trans_le (hC _)) (abs_nonneg _)
        (by linarith)
    have h2 : amp p * (deriv shearProfile (y / R) * (1 / R)) < 1 := by
      rw [← mul_assoc, ← mul_div_assoc, mul_one, div_lt_one hR0]
      linarith [le_abs_self (amp p * deriv shearProfile (y / R))]
    linarith
  have hfar : ∀ p y, 2 * R ≤ |y| → f (p, y) = y := fun p y hy => by
    have h0 : shearProfile (y / R) = 0 := shearProfile.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hR0, le_div_iff₀ hR0]
      exact hy)
    simp [hf, h0]
  have hsurj : ∀ p, Surjective fun y => f (p, y) := fun p v => by
    rcases le_or_gt (2 * R) |v| with hv | hv
    · exact ⟨v, hfar p v hv⟩
    · have hc : Continuous fun y => f (p, y) := hfs.continuous.comp (by fun_prop)
      obtain ⟨y, -, hy⟩ := intermediate_value_Icc (show -(2 * R) ≤ 2 * R by linarith)
        hc.continuousOn (show v ∈ Icc (f (p, -(2 * R))) (f (p, 2 * R)) by
          rw [hfar p _ (by rw [abs_neg, abs_of_nonneg (by linarith)]),
            hfar p _ (by rw [abs_of_nonneg (by linarith)])]
          exact ⟨(abs_lt.1 hv).1.le, (abs_lt.1 hv).2.le⟩)
      exact ⟨y, hy⟩
  obtain ⟨Φ, hΦ, hΦl, hΦr⟩ := Real.exists_contDiff_fibrewise_inverse hfs hfd hsurj
  have hzero : ∀ t Z (u : ℝ), amp (t, Z, u) = 0 →
      ∀ y, f ((t, Z, u), y) = y ∧ Φ ((t, Z, u), y) = y := fun t Z u h y => by
    have e : f ((t, Z, u), y) = y := by simp [hf, h]
    refine ⟨e, ?_⟩
    conv_lhs => rw [← e]
    exact hΦl _ _
  let mk : ((ℝ × ℝ × ℝ) × ℝ → ℝ) → ℝ → ℂ × ℝ → ℂ × ℝ := fun g t x =>
    (⟨x.1.re, g ((t, x.1.re, x.2), x.1.im)⟩, x.2)
  have hmk : ∀ g, ContDiff ℝ ∞ g → ContDiff ℝ ∞ (uncurry (mk g)) := fun g hg => by
    refine ContDiff.prodMk ?_ (contDiff_snd.comp contDiff_snd)
    exact Complex.equivRealProdCLM.symm.contDiff.comp
      ((Complex.reCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).prodMk
        (hg.comp contDiff_shearParam))
  refine ⟨
    { toFun := mk f
      invFun := mk Φ
      support := (fun y : (ℝ × ℝ) × ℝ => ((⟨y.1.1, y.2⟩ : ℂ), y.1.2)) ''
        (tsupport G ×ˢ Icc (-(2 * R)) (2 * R))
      contDiff := hmk f hfs
      contDiff_inv := hmk Φ hΦ
      left_inv := fun t x => ?_
      right_inv := fun t x => ?_
      zero := fun x => ?_
      isCompact_support := ?_
      eq_self := fun t x hx => ?_ }, fun t Z u => ⟨rfl, rfl⟩, fun t Z u h => ?_, fun Z u h => ?_,
    ?_⟩
  · refine Prod.ext (Complex.ext rfl ?_) rfl
    exact hΦl _ _
  · refine Prod.ext (Complex.ext rfl ?_) rfl
    exact hΦr _ _
  · refine Prod.ext (Complex.ext rfl ?_) rfl
    exact (hzero 0 _ _ (by simp [hamp, Real.smoothTransition.zero]) _).1
  · refine (hs.prod isCompact_Icc).image ?_
    exact (Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
      (continuous_snd.comp continuous_fst)
  · refine Prod.ext (Complex.ext rfl ?_) rfl
    show f ((t, x.1.re, x.2), x.1.im) = x.1.im
    by_cases hy : 2 * R ≤ |x.1.im|
    · exact hfar _ _ hy
    refine (hzero _ _ _ ?_ _).1
    have hGx : G (x.1.re, x.2) = 0 := image_eq_zero_of_notMem_tsupport fun hmem =>
      hx ⟨((x.1.re, x.2), x.1.im), ⟨hmem, abs_le.1 (le_of_not_ge hy)⟩, rfl⟩
    simp [hamp, hGx]
  · refine Prod.ext (Complex.ext rfl ?_) rfl
    exact (hzero t _ _ (by simp [hamp, h]) _).1
  · refine Prod.ext (Complex.ext rfl ?_) rfl
    show f ((1, Z.re, u), Z.im) = Z.im - 2 * G (Z.re, u)
    have h1 : shearProfile (Z.im / R) = 1 := shearProfile.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos hR0, div_le_iff₀ hR0]
      show |Z.im| ≤ 1 * R
      linarith)
    simp [hf, hamp, h1, Real.smoothTransition.one]
  · rintro _ ⟨y, hy, rfl⟩
    exact hy.1

end Kirby.SlideHandlebody

end
