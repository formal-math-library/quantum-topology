/-
A concentric band with its two circles identified is the flat torus.
-/
import Canon.Lemmas.FurtherTheory.SMoveTorus.Moebius
import Canon.Lemmas.Manifold.TorusMatrixCohomology
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The band as a torus

The band between the radii `k` and `1 / k`, `k = 2 - √3`, is carried to the torus `ℝ² / ℤ²` by the
logarithm of the radius, scaled to run from `-1/2` to `1/2`, and the angle in turns.  The two
circles are identified by the inversion in the unit circle and go to the line `x = 1/2`, the
negative real axis goes to the line `y = 1/2`.

## Main definitions

* `BordismPresentation.ModularFunctor.bandPoint`: the map.

## Main results

* `BordismPresentation.ModularFunctor.bandPoint_eq_iff`, `surjOn_bandPoint`.
* `BordismPresentation.ModularFunctor.bandPoint_mem_seam_iff`, `bandPoint_mem_segment_iff`.
-/

open Set
open scoped ComplexConjugate
open Manifold.FlatTorus

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The twice of the width of the band in logarithmic radius. -/
def bandWidth : ℝ :=
  -2 * Real.log bandRadius

theorem bandWidth_pos : 0 < bandWidth := by
  have := Real.log_neg bandRadius_pos bandRadius_lt_one
  rw [bandWidth]
  linarith

/-- The closed band. -/
def closedBand : Set ℂ :=
  {w | bandRadius ≤ ‖w‖ ∧ ‖w‖ ≤ bandRadius⁻¹}

theorem ne_zero_of_mem_closedBand {w : ℂ} (hw : w ∈ closedBand) : w ≠ 0 := fun h => by
  simpa [h] using bandRadius_pos.trans_le hw.1

/-- The point of the torus over a point of the band. -/
def bandPoint (w : ℂ) : Manifold.FlatTorus 2 :=
  proj (pt (Real.log ‖w‖ / bandWidth) (Complex.arg w / (2 * Real.pi)))

theorem abs_log_norm_le {w : ℂ} (hw : w ∈ closedBand) :
    |Real.log ‖w‖ / bandWidth| ≤ 1 / 2 := by
  rw [abs_div, abs_of_pos bandWidth_pos, div_le_iff₀ bandWidth_pos, abs_le]
  have h1 := Real.log_le_log bandRadius_pos hw.1
  have h2 := Real.log_le_log (bandRadius_pos.trans_le hw.1) hw.2
  rw [Real.log_inv] at h2
  constructor <;> simp only [bandWidth] <;> linarith

theorem log_norm_eq {w : ℂ} (hw : w ≠ 0) {s : ℝ} :
    Real.log ‖w‖ / bandWidth = s ↔ ‖w‖ = Real.exp (s * bandWidth) := by
  rw [div_eq_iff bandWidth_pos.ne']
  exact ⟨fun h => by rw [← h, Real.exp_log (norm_pos_iff.2 hw)], fun h => by rw [h, Real.log_exp]⟩

theorem exp_neg_half_bandWidth : Real.exp (-(1 / 2) * bandWidth) = bandRadius := by
  rw [bandWidth, show -(1 / 2 : ℝ) * (-2 * Real.log bandRadius) = Real.log bandRadius by ring,
    Real.exp_log bandRadius_pos]

theorem exp_half_bandWidth : Real.exp (1 / 2 * bandWidth) = bandRadius⁻¹ := by
  rw [← exp_neg_half_bandWidth, ← Real.exp_neg]
  ring_nf

/-- Inversion in the unit circle keeps the argument. -/
theorem arg_inv_conj (w : ℂ) : Complex.arg (conj w)⁻¹ = Complex.arg w := by
  rw [← map_inv₀, Complex.arg_conj, Complex.arg_inv]
  by_cases h : Complex.arg w = Real.pi <;> simp [h]
  · intro h'
    exact absurd h' (by
      have := Complex.neg_pi_lt_arg w
      linarith)

/-- Two points of the band have one image exactly when they are equal or are inverse points of the
two circles. -/
theorem bandPoint_eq_iff {w w' : ℂ} (hw : w ∈ closedBand) (hw' : w' ∈ closedBand) :
    bandPoint w = bandPoint w' ↔ w = w' ∨
      (‖w‖ = bandRadius ∨ ‖w'‖ = bandRadius) ∧ w' = (conj w)⁻¹ := by
  have hw0 := ne_zero_of_mem_closedBand hw
  have hw0' := ne_zero_of_mem_closedBand hw'
  constructor
  · intro h
    obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 h 0
    obtain ⟨m, hm⟩ := proj_eq_proj_iff.1 h 1
    simp only [pt_apply_zero, pt_apply_one] at hn hm
    have harg : Complex.arg w' = Complex.arg w := by
      have hp : Complex.arg w' - Complex.arg w = m * (2 * Real.pi) := by
        rw [← hm]
        field_simp
      have h1 := Complex.arg_mem_Ioc w
      have h2 := Complex.arg_mem_Ioc w'
      have hm1 : (-1 : ℝ) < m ∧ (m : ℝ) < 1 :=
        ⟨by nlinarith [Real.pi_pos, h1.2, h2.1], by nlinarith [Real.pi_pos, h1.1, h2.2]⟩
      have : m = 0 := by
        have : -1 < m ∧ m < 1 := ⟨by exact_mod_cast hm1.1, by exact_mod_cast hm1.2⟩
        omega
      simp [this] at hp
      linarith
    have ha := abs_le.1 (abs_log_norm_le hw)
    have hb := abs_le.1 (abs_log_norm_le hw')
    have hn' : n = -1 ∨ n = 0 ∨ n = 1 := by
      have : -1 ≤ n ∧ n ≤ 1 := ⟨by exact_mod_cast (by linarith : (-1 : ℝ) ≤ n),
        by exact_mod_cast (by linarith : (n : ℝ) ≤ 1)⟩
      omega
    rcases hn' with rfl | rfl | rfl <;> push_cast at hn
    · have e := (log_norm_eq hw0).1 (show _ = (1 / 2 : ℝ) by linarith)
      have e' := (log_norm_eq hw0').1 (show _ = (-(1 / 2) : ℝ) by linarith)
      rw [exp_half_bandWidth] at e
      rw [exp_neg_half_bandWidth] at e'
      refine Or.inr ⟨Or.inr e', Complex.ext_norm_arg ?_ (by rw [arg_inv_conj, harg])⟩
      rw [norm_inv, Complex.norm_conj, e, inv_inv, e']
    · refine Or.inl (Complex.ext_norm_arg ?_ harg.symm)
      have e := (log_norm_eq hw0).1 rfl
      rw [e, (log_norm_eq hw0').1 (show _ = Real.log ‖w‖ / bandWidth by linarith)]
    · have e := (log_norm_eq hw0).1 (show _ = (-(1 / 2) : ℝ) by linarith)
      have e' := (log_norm_eq hw0').1 (show _ = (1 / 2 : ℝ) by linarith)
      rw [exp_half_bandWidth] at e'
      rw [exp_neg_half_bandWidth] at e
      refine Or.inr ⟨Or.inl e, Complex.ext_norm_arg ?_ (by rw [arg_inv_conj, harg])⟩
      rw [norm_inv, Complex.norm_conj, e, e']
  · rintro (rfl | ⟨hb, rfl⟩)
    · rfl
    refine proj_eq_proj_iff.2 fun i => ?_
    fin_cases i
    · have hl : Real.log ‖(conj w)⁻¹‖ / bandWidth = -(Real.log ‖w‖ / bandWidth) := by
        rw [norm_inv, Complex.norm_conj, Real.log_inv, neg_div]
      rw [norm_inv, Complex.norm_conj] at hb
      rcases hb with hb | hb
      · have e := (log_norm_eq hw0).2 (hb.trans exp_neg_half_bandWidth.symm)
        exact ⟨1, by simp only [Fin.zero_eta, pt_apply_zero, hl, e]; norm_num⟩
      · have e := (log_norm_eq hw0).2 ((inv_eq_iff_eq_inv.1 hb).trans exp_half_bandWidth.symm)
        exact ⟨-1, by simp only [Fin.zero_eta, pt_apply_zero, hl, e]; norm_num⟩
    · exact ⟨0, by simp [pt_apply_one, arg_inv_conj]⟩

/-- Every point of the torus comes from the band. -/
theorem surjOn_bandPoint : SurjOn bandPoint closedBand univ := by
  intro q _
  set a : ℝ := lift q 0 with ha
  set b : ℝ := lift q 1 with hb
  have hmem : ∀ i, lift q i ∈ Ico (0 : ℝ) 1 := fun i => by
    simpa [Manifold.FlatTorus.lift] using (AddCircle.equivIco (1 : ℝ) 0 (q i)).2
  obtain ⟨x, n, hx, hxa⟩ : ∃ (x : ℝ) (n : ℤ), x ∈ Icc (-(1 / 2) : ℝ) (1 / 2) ∧ a - x = n := by
    rcases le_or_gt a (1 / 2) with h | h
    · exact ⟨a, 0, ⟨by linarith [(hmem 0).1], h⟩, by simp⟩
    · exact ⟨a - 1, 1, ⟨by linarith, by linarith [(hmem 0).2]⟩, by simp⟩
  obtain ⟨y, m, hy, hyb⟩ : ∃ (y : ℝ) (m : ℤ), y ∈ Ioc (-(1 / 2) : ℝ) (1 / 2) ∧ b - y = m := by
    rcases le_or_gt b (1 / 2) with h | h
    · exact ⟨b, 0, ⟨by linarith [(hmem 1).1], h⟩, by simp⟩
    · exact ⟨b - 1, 1, ⟨by linarith, by linarith [(hmem 1).2]⟩, by simp⟩
  set w : ℂ := Real.exp (x * bandWidth) *
    (Real.cos (2 * Real.pi * y) + Real.sin (2 * Real.pi * y) * Complex.I) with hw
  have harg : Complex.arg w = 2 * Real.pi * y := by
    rw [hw, Complex.ofReal_cos, Complex.ofReal_sin,
      Complex.arg_mul_cos_add_sin_mul_I (Real.exp_pos _)]
    exact ⟨by nlinarith [Real.pi_pos, hy.1], by nlinarith [Real.pi_pos, hy.2]⟩
  have hnorm : ‖w‖ = Real.exp (x * bandWidth) := by
    rw [hw, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Complex.ofReal_cos, Complex.ofReal_sin, Complex.norm_cos_add_sin_mul_I, mul_one]
  refine ⟨w, ⟨?_, ?_⟩, ?_⟩
  · rw [hnorm, ← exp_neg_half_bandWidth]
    exact Real.exp_le_exp.2 (by nlinarith [bandWidth_pos, hx.1])
  · rw [hnorm, ← exp_half_bandWidth]
    exact Real.exp_le_exp.2 (by nlinarith [bandWidth_pos, hx.2])
  · rw [← proj_lift q, bandPoint, harg, hnorm, Real.log_exp]
    refine proj_eq_proj_iff.2 fun i => ?_
    fin_cases i
    · exact ⟨n, by
        simp only [Fin.zero_eta, pt_apply_zero, mul_div_cancel_right₀ x bandWidth_pos.ne']
        exact hxa⟩
    · exact ⟨m, by simp only [Fin.mk_one, pt_apply_one]; field_simp; linarith⟩

/-- The map is continuous on the band. -/
theorem continuousOn_bandPoint : ContinuousOn bandPoint closedBand := by
  intro w hw
  have hw0 := ne_zero_of_mem_closedBand hw
  refine ContinuousAt.continuousWithinAt ?_
  refine continuousAt_pi.2 fun i => ?_
  fin_cases i
  · exact (AddCircle.continuous_mk' (1 : ℝ)).continuousAt.comp
      ((continuous_norm.continuousAt.log (norm_ne_zero_iff.2 hw0)).div_const _)
  · refine ((AddCircle.homeomorphAddCircle (2 * Real.pi) 1 Real.two_pi_pos.ne'
      one_ne_zero).continuous.continuousAt.comp (Complex.continuousAt_arg_coe_angle hw0)).congr
      (Filter.Eventually.of_forall fun z => ?_)
    show AddCircle.homeomorphAddCircle _ _ _ _ ((Complex.arg z : ℝ) : AddCircle (2 * Real.pi)) = _
    rw [AddCircle.homeomorphAddCircle_apply_mk]
    show _ = ((Complex.arg z / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))
    rw [mul_one, ← div_eq_mul_inv]

/-- The circle of radius `k` and its inverse go to the line `x = 1/2`, and only they. -/
theorem bandPoint_mem_seam_iff {w : ℂ} (hw : w ∈ closedBand) :
    (∃ y, bandPoint w = proj (pt (1 / 2) y)) ↔ ‖w‖ = bandRadius ∨ ‖w‖ = bandRadius⁻¹ := by
  have hw0 := ne_zero_of_mem_closedBand hw
  have ha := abs_le.1 (abs_log_norm_le hw)
  rw [← exp_half_bandWidth, ← exp_neg_half_bandWidth, ← log_norm_eq hw0, ← log_norm_eq hw0]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 hy 0
    simp only [pt_apply_zero] at hn
    have : 0 ≤ n ∧ n ≤ 1 := ⟨by exact_mod_cast (by linarith : (0 : ℝ) ≤ n),
      by exact_mod_cast (by linarith : (n : ℝ) ≤ 1)⟩
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · push_cast at hn
      exact Or.inr (by linarith)
    · push_cast at hn
      exact Or.inl (by linarith)
  · rintro (h | h) <;> refine ⟨Complex.arg w / (2 * Real.pi), proj_eq_proj_iff.2 fun i => ?_⟩ <;>
      fin_cases i
    exacts [⟨1, by simp [pt_apply_zero, h]; norm_num⟩, ⟨0, by simp [pt_apply_one]⟩,
      ⟨0, by simp [pt_apply_zero, h]⟩, ⟨0, by simp [pt_apply_one]⟩]

/-- The negative real axis goes to the line `y = 1/2`, and only it. -/
theorem bandPoint_mem_segment_iff (w : ℂ) :
    (∃ x, bandPoint w = proj (pt x (1 / 2))) ↔ w.re < 0 ∧ w.im = 0 := by
  rw [← Complex.arg_eq_pi_iff]
  have hp := Real.pi_pos
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 hx 1
    simp only [pt_apply_one] at hn
    have h := Complex.arg_mem_Ioc w
    have e : Complex.arg w = (1 - 2 * n) * Real.pi := by
      field_simp at hn
      linarith
    have : 0 ≤ n ∧ n < 1 := ⟨by
        have : (-1 : ℝ) < n := by nlinarith [h.2]
        have : (-1 : ℤ) < n := by exact_mod_cast this
        omega,
      by exact_mod_cast (by nlinarith [h.1] : (n : ℝ) < 1)⟩
    obtain rfl : n = 0 := by omega
    simpa using e
  · intro h
    refine ⟨Real.log ‖w‖ / bandWidth, proj_eq_proj_iff.2 fun i => ⟨0, ?_⟩⟩
    fin_cases i
    · simp [pt_apply_zero]
    · simp only [Fin.mk_one, pt_apply_one, h]
      field_simp
      simp

end BordismPresentation.ModularFunctor

end
