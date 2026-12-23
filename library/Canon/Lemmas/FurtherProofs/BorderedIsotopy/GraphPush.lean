/-
Vertical pushes of the real line onto graphs.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.DiscComplement
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Vertical pushes of the real line

The real line of the plane is pushed onto the graph of a smooth function with compact support by
diffeomorphisms which move every point on its vertical line and have compact support.

## Main results

* `BorderedFloer.Isotopy.exists_graphPush`.
-/

open scoped ContDiff Topology
open Set Filter Function

noncomputable section

namespace BorderedFloer.Isotopy

/-- A bump on the line with small derivative. -/
private theorem exists_flatBump {ε : ℝ} (hε : 0 < ε) : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
    HasCompactSupport χ ∧ χ 0 = 1 ∧ ∀ y, |deriv χ y| < ε := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb : ContDiff ℝ ∞ b := b.contDiff
  obtain ⟨B, hB⟩ := b.hasCompactSupport.deriv.exists_bound_of_continuous
    (hb.continuous_deriv (by simp))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set c : ℝ := ε / (B + 1)
  have hc : 0 < c := by positivity
  refine ⟨fun y => b (c * y), hb.comp (contDiff_const.mul contDiff_id),
    b.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft₀ c hc.ne'),
    by simpa using b.one_of_mem_closedBall (by simp [b]), fun y => ?_⟩
  have h : HasDerivAt (fun y => b (c * y)) (deriv b (c * y) * (c * 1)) y :=
    ((hb.differentiable (by simp) _).hasDerivAt).comp y ((hasDerivAt_id y).const_mul c)
  rw [h.deriv, mul_one, abs_mul, abs_of_pos hc]
  calc |deriv b (c * y)| * c ≤ B * c := by
        gcongr
        exact hB _
    _ < (B + 1) * c := by nlinarith
    _ = ε := by simp only [c]; field_simp

/-- Off a large interval a function with compact support vanishes. -/
private theorem exists_eq_zero {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    ∃ R, ∀ x, R < |x| → f x = 0 := by
  obtain ⟨R, hR⟩ := hf.isBounded.subset_closedBall 0
  refine ⟨R, fun x hx => ?_⟩
  by_contra h
  have := hR (subset_tsupport f h)
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
  exact this.not_gt hx

/-- **The vertical push of the real line onto a graph.** -/
theorem exists_graphPush {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ (Φ : ℝ → ℂ → ℂ) (m : ℝ), 1 < m ∧ (∀ x, |f x| < m) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℂ => Φ p.1 p.2) ∧ (∀ t, Bijective (Φ t)) ∧
      (∀ t z, Bijective (fderiv ℝ (Φ t) z)) ∧ (∀ t, ∀ z ∉ box m, Φ t z = z) ∧ Φ 0 = id ∧
      (∀ t z, (Φ t z).re = z.re) ∧
      ∀ t (x : ℝ), Φ t x = x + (Real.smoothTransition t * f x : ℝ) * Complex.I := by
  obtain ⟨F, hF⟩ := hc.exists_bound_of_continuous hf.continuous
  simp only [Real.norm_eq_abs] at hF
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF 0)
  obtain ⟨χ, hχ, hχc, hχ0, hχd⟩ := exists_flatBump (ε := 1 / (F + 1)) (by positivity)
  obtain ⟨R, hR⟩ := exists_eq_zero hc
  obtain ⟨Y, hY⟩ := exists_eq_zero hχc
  set s : ℝ → ℝ → ℝ := fun t x => Real.smoothTransition t * f x
  have hs : ∀ t x, |s t x| ≤ F := fun t x => by
    rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg t)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one t)).trans (hF x)
  have hpos : ∀ t x y, 0 < 1 + s t x * deriv χ y := fun t x y => by
    have h1 : |s t x * deriv χ y| < 1 := by
      rw [abs_mul]
      calc |s t x| * |deriv χ y| ≤ F * |deriv χ y| := by gcongr; exact hs t x
        _ ≤ F * (1 / (F + 1)) := by gcongr; exact (hχd y).le
        _ < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith
    linarith [(abs_lt.1 h1).1]
  have hline : ∀ t x y, HasDerivAt (fun y => y + s t x * χ y) (1 + s t x * deriv χ y) y :=
    fun t x y => (hasDerivAt_id y).add
      (((hχ.differentiable (by simp) y).hasDerivAt).const_mul (s t x))
  set Φ : ℝ → ℂ → ℂ := fun t z => ⟨z.re, z.im + s t z.re * χ z.im⟩ with hΦ
  have hsm : ContDiff ℝ ∞ fun p : ℝ × ℂ => Φ p.1 p.2 := by
    have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
    have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
    exact Complex.equivRealProdCLM.symm.contDiff.comp (hre.prodMk (him.add
      (((Real.smoothTransition.contDiff.comp contDiff_fst).mul (hf.comp hre)).mul (hχ.comp him))))
  set m : ℝ := max (F + 1) (max R (max Y 1)) + 1
  have hmF : F < m := by linarith [le_max_left (F + 1) (max R (max Y 1))]
  have hmR : R < m := by
    linarith [(le_max_left R (max Y 1)).trans (le_max_right (F + 1) (max R (max Y 1)))]
  have hm1 : Y < m ∧ 1 < m := by
    have h := (le_max_right R (max Y 1)).trans (le_max_right (F + 1) (max R (max Y 1)))
    exact ⟨by linarith [le_max_left Y 1], by linarith [le_max_right Y 1]⟩
  refine ⟨Φ, m, hm1.2, fun x => (hF x).trans_lt hmF, hsm, fun t => ⟨fun z w h => ?_, fun w => ?_⟩,
    fun t z => ?_, fun t z hz => ?_, ?_, fun t z => rfl, fun t x => ?_⟩
  · obtain ⟨e0, e1⟩ := Complex.ext_iff.1 h
    replace e0 : z.re = w.re := e0
    replace e1 : z.im + s t z.re * χ z.im = w.im + s t w.re * χ w.im := e1
    rw [e0] at e1
    exact Complex.ext e0 ((strictMono_of_deriv_pos fun y => ((hline t w.re y).deriv).symm ▸
      hpos t w.re y).injective e1)
  · obtain ⟨y, hy⟩ := Continuous.surjective (f := fun y => y + s t w.re * χ y)
      (continuous_id.add (continuous_const.mul hχ.continuous))
      (tendsto_id.congr' ((eventually_gt_atTop Y).mono fun y hy => by
        simp [hY y (hy.trans_le (le_abs_self y))]))
      (tendsto_id.congr' ((eventually_lt_atBot (-Y)).mono fun y hy => by
        simp [hY y ((lt_neg.1 hy).trans_le (neg_le_abs y))])) w.im
    exact ⟨⟨w.re, y⟩, Complex.ext rfl hy⟩
  · set D := fderiv ℝ (Φ t) z
    have hd : HasFDerivAt (Φ t) D z :=
      ((hsm.comp ((contDiff_const (c := t)).prodMk contDiff_id)).differentiable (by simp)
        z).hasFDerivAt
    have hi : Injective D := (injective_iff_map_eq_zero D.toLinearMap).2 fun u hu => by
      replace hu : D u = 0 := hu
      have hl := hd.hasLineDerivAt u
      rw [hu] at hl
      have hre : HasDerivAt (fun r : ℝ => (z + r • u).re) u.re 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u.re).const_add z.re
      have h0 : u.re = 0 := by
        have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
        exact hre.unique (by simpa [Function.comp_def, hΦ] using h)
      have him : HasDerivAt (fun r : ℝ => (z + r • u).im + s t z.re * χ (z + r • u).im)
          ((1 + s t z.re * deriv χ z.im) * (1 * u.im)) 0 := by
        have := (hline t z.re z.im).comp_of_eq (0 : ℝ)
          (((hasDerivAt_id (0 : ℝ)).mul_const u.im).const_add z.im) (by simp)
        simpa [Function.comp_def] using this
      have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
      have h1 := him.unique (by simpa [Function.comp_def, hΦ, h0] using h)
      have h2 : u.im = 0 := by
        simpa using (mul_eq_zero.1 h1).resolve_left (hpos t z.re z.im).ne'
      exact Complex.ext h0 h2
    exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  · have : s t z.re * χ z.im = 0 := by
      by_cases h : |z.re| ≤ m
      · rw [hY z.im (hm1.1.trans (not_le.1 fun h' => hz ⟨h, h'⟩)), mul_zero]
      · simp [s, hR z.re (hmR.trans (not_le.1 h))]
    exact Complex.ext rfl (by simp [hΦ, this])
  · exact funext fun z => Complex.ext rfl (by simp [hΦ, s, Real.smoothTransition.zero])
  · apply Complex.ext <;> simp [hΦ, s, hχ0]

end BorderedFloer.Isotopy
