/-
The planar map that prolongs half of a band by a narrow strip.
-/
import Canon.Lemmas.Clasper.HopfClasp.Calculus

/-!
# Prolonging half a band

The half band `2 ≤ Re ζ ≤ 13/5`, `|Im ζ| ≤ 21/10` of the standard model is stretched to a whole band
followed by a strip, which soon becomes narrow and ends at `Re ζ = 21/5`.

## Main definitions

* `FurtherTheory.ClasperFusion.halfBand`: half of the standard band.
* `FurtherTheory.ClasperFusion.prolong η`: the map; its strip has `η` times the width of the band.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace FurtherTheory.ClasperFusion

/-- The half of the standard band next to the standard disc. -/
def halfBand : Set (ℝ × ℂ) := {p | p.1 = 0 ∧ 2 ≤ p.2.re ∧ p.2.re ≤ 13 / 5 ∧ |p.2.im| ≤ 21 / 10}

/-- The abscissa after the stretch: the half band becomes as long as a band and a strip. -/
def stretch (x : ℝ) : ℝ := x + 8 / 5 * Real.smoothTransition (5 * x - 11)

/-- The relative width of the strip at an abscissa. -/
def stripWidth (η x : ℝ) : ℝ := 1 - (1 - η) * Real.smoothTransition ((x - 16 / 5) / η)

/-- The map that prolongs half of a band: first it is stretched, then its end is made narrow. -/
def prolong (η : ℝ) : ℝ × ℂ → ℝ × ℂ :=
  Clasper.updIm (fun p => stripWidth η p.2.re * p.2.im) ∘ Clasper.updRe fun p => stretch p.2.re

variable {η : ℝ}

theorem prolong_fst (p : ℝ × ℂ) : (prolong η p).1 = p.1 := rfl

theorem prolong_re (p : ℝ × ℂ) : (prolong η p).2.re = stretch p.2.re := by
  simp [prolong, Clasper.updIm, Clasper.updRe]

theorem prolong_im (p : ℝ × ℂ) :
    (prolong η p).2.im = stripWidth η (stretch p.2.re) * p.2.im := by
  simp [prolong, Clasper.updIm, Clasper.updRe]

theorem le_stretch_sub {x y : ℝ} (h : x ≤ y) : y - x ≤ stretch y - stretch x := by
  have := Real.smoothTransition.monotone (by linarith : 5 * x - 11 ≤ 5 * y - 11)
  unfold stretch
  linarith

theorem strictMono_stretch : StrictMono stretch := fun x y h => by
  linarith [le_stretch_sub h.le]

theorem stretch_of_le {x : ℝ} (h : x ≤ 11 / 5) : stretch x = x := by
  rw [stretch, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

theorem stretch_of_ge {x : ℝ} (h : 12 / 5 ≤ x) : stretch x = x + 8 / 5 := by
  rw [stretch, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem stripWidth_le (hη : η ≤ 1) (x : ℝ) : stripWidth η x ≤ 1 := by
  have := mul_nonneg (sub_nonneg.2 hη) (Real.smoothTransition.nonneg ((x - 16 / 5) / η))
  unfold stripWidth
  linarith

theorem le_stripWidth (hη : η ≤ 1) (x : ℝ) : η ≤ stripWidth η x := by
  have := mul_le_of_le_one_right (sub_nonneg.2 hη)
    (Real.smoothTransition.le_one ((x - 16 / 5) / η))
  unfold stripWidth
  linarith

theorem stripWidth_of_le (hη : 0 < η) {x : ℝ} (h : x ≤ 16 / 5) : stripWidth η x = 1 := by
  rw [stripWidth, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (by linarith) hη.le), mul_zero, sub_zero]

theorem stripWidth_of_ge (hη : 0 < η) {x : ℝ} (h : 16 / 5 + η ≤ x) : stripWidth η x = η := by
  rw [stripWidth, Real.smoothTransition.one_of_one_le ((one_le_div hη).2 (by linarith))]
  ring

/-- The map is smooth with positive Jacobian. -/
theorem smoothPosAt_prolong (hη : 0 < η) (hη1 : η ≤ 1) (p : ℝ × ℂ) :
    Clasper.SmoothPosAt (prolong η) p := by
  have hre : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℂ => stretch q.2.re :=
    hre.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul hre).sub contDiff_const)))
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℂ => stripWidth η q.2.re * q.2.im :=
    (contDiff_const.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((hre.sub contDiff_const).div_const η)))).mul him
  refine Clasper.SmoothPosAt.comp (Clasper.smoothPosAt_updIm hη h2.contDiffAt ?_)
    (Clasper.smoothPosAt_updRe one_pos h1.contDiffAt ?_)
  · filter_upwards [self_mem_nhdsWithin] with a ha
    have h3 := mul_le_mul_of_nonneg_right (le_stripWidth hη1
      (Clasper.updRe (fun p => stretch p.2.re) p).2.re) (le_of_lt ha)
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im]
    linarith
  · filter_upwards [self_mem_nhdsWithin] with a ha
    have h3 := le_stretch_sub (by linarith [le_of_lt (show 0 < a from ha)] : p.2.re ≤ p.2.re + a)
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith

/-- The map is injective. -/
theorem prolong_injective (hη : 0 < η) (hη1 : η ≤ 1) : Function.Injective (prolong η) := by
  intro p q h
  have h1 : (prolong η p).1 = (prolong η q).1 := by rw [h]
  have h2 := congrArg (fun z : ℝ × ℂ => z.2.re) h
  have h3 := congrArg (fun z : ℝ × ℂ => z.2.im) h
  simp only [prolong_re, prolong_im] at h2 h3
  have h4 := strictMono_stretch.injective h2
  rw [h4] at h3
  exact Prod.ext h1 (Complex.ext h4 (mul_left_cancel₀
    (hη.trans_le (le_stripWidth hη1 _)).ne' h3))

/-- The map is the identity on the first part of the half band. -/
theorem prolong_of_le (hη : 0 < η) {p : ℝ × ℂ} (h : p.2.re ≤ 11 / 5) : prolong η p = p := by
  refine Prod.ext rfl (Complex.ext ?_ ?_)
  · rw [prolong_re, stretch_of_le h]
  · rw [prolong_im, stretch_of_le h, stripWidth_of_le hη (by linarith), one_mul]

/-- The form of the map near the middle of the band. -/
theorem prolong_of_ge (hη : 0 < η) (hη1 : η ≤ 1 / 2) {p : ℝ × ℂ} (h : 12 / 5 ≤ p.2.re) :
    prolong η p = (p.1, ((p.2.re + 8 / 5 : ℝ) : ℂ) + ((η * p.2.im : ℝ) : ℂ) * Complex.I) := by
  refine Prod.ext rfl (Complex.ext ?_ ?_)
  · rw [prolong_re, stretch_of_ge h]
    simp
  · rw [prolong_im, stretch_of_ge h, stripWidth_of_ge hη (by linarith)]
    simp

/-- The half band goes to the band and the strip. -/
theorem prolong_mem (hη : 0 < η) (hη1 : η ≤ 1) {p : ℝ × ℂ} (hp : p ∈ halfBand) :
    prolong η p ∈ Clasper.stdBand ∨ (prolong η p).1 = 0 ∧ 16 / 5 < (prolong η p).2.re ∧
      (prolong η p).2.re ≤ 21 / 5 ∧ |(prolong η p).2.im| ≤ 21 / 10 ∧
      ((prolong η p).2.re ≤ 16 / 5 + η ∨ |(prolong η p).2.im| ≤ 21 / 10 * η) := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have e1 := le_stretch_sub h2
  have e2 := strictMono_stretch.monotone h3
  rw [stretch_of_le (by norm_num : (2 : ℝ) ≤ 11 / 5)] at e1
  rw [stretch_of_ge (by norm_num : (12 / 5 : ℝ) ≤ 13 / 5)] at e2
  have e3 : |(prolong η p).2.im| ≤ 21 / 10 := by
    rw [prolong_im, abs_mul, abs_of_pos (hη.trans_le (le_stripWidth hη1 _))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (stripWidth_le hη1 _)).trans h4
  rcases le_or_gt (stretch p.2.re) (16 / 5) with h | h
  · refine .inl ⟨h1, ?_, ?_, e3⟩
    · rw [prolong_re]
      linarith
    · rwa [prolong_re]
  · refine .inr ⟨h1, by rwa [prolong_re], by rw [prolong_re]; linarith, e3, ?_⟩
    rcases le_or_gt (stretch p.2.re) (16 / 5 + η) with h' | h'
    · exact .inl (by rwa [prolong_re])
    · refine .inr ?_
      rw [prolong_im, stripWidth_of_ge hη h'.le, abs_mul, abs_of_pos hη]
      nlinarith

/-- The band is covered by the half band. -/
theorem stdBand_subset_prolong (hη : 0 < η) : Clasper.stdBand ⊆ prolong η '' halfBand := by
  rintro q ⟨h1, h2, h3, h4⟩
  have hc : Continuous stretch :=
    continuous_id.add (continuous_const.mul (Real.smoothTransition.continuous.comp (by fun_prop)))
  obtain ⟨x, hx, hxq⟩ := intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 13 / 5) hc.continuousOn
    (show q.2.re ∈ Icc (stretch 2) (stretch (13 / 5)) from
      ⟨by rwa [stretch_of_le (by norm_num)], by rw [stretch_of_ge (by norm_num)]; linarith⟩)
  refine ⟨(q.1, ⟨x, q.2.im⟩), ⟨h1, hx.1, hx.2, h4⟩, Prod.ext rfl (Complex.ext ?_ ?_)⟩
  · rw [prolong_re]
    exact hxq
  · rw [prolong_im]
    show stripWidth η (stretch x) * q.2.im = q.2.im
    rw [hxq, stripWidth_of_le hη h3, one_mul]

end FurtherTheory.ClasperFusion
