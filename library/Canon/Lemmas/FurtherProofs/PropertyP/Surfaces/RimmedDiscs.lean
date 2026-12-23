/-
The functions next to the marked points of a torus with a hole.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Pleat
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.BandParity

/-!
# The argument of a function next to the marked points

A function on the torus with a hole with values in the circle, which turns half around the circle at
each of the two marked points, is never `-1` off these points.  Its argument is a function as it is
needed for a pleated surface.

## Main results

* `FurtherProofs.PropertyP.isRimmed_arg`: the argument of such a function is rimmed.
* `FurtherProofs.PropertyP.IsRimmed.comp_neg_conj`: so is its composition with a reflection.
-/

open scoped ContDiff ComplexConjugate
open Set

noncomputable section

namespace FurtherProofs.PropertyP

/-! ### Discs around the marked points -/

variable {w z : ℂ}

/-- Each point of the plane lies in the disc up to a Gaussian integer. -/
theorem exists_sineDisc (z : ℂ) : ∃ (w : ℂ) (m n : ℤ), |w.re| ≤ 8 ∧ |w.im| ≤ 8 ∧
    z = sineDisc w + ⟨m, n⟩ := by
  have h1 : ∀ x : ℝ, ∃ (u : ℝ) (m : ℤ), |u| ≤ 8 ∧ x = Real.arcsin (u / 8) / Real.pi + m := by
    intro x
    refine ⟨8 * Real.sin (Real.pi * (x - round x)), round x, ?_, ?_⟩
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      linarith [Real.abs_sin_le_one (Real.pi * (x - round x))]
    · have h := abs_le.1 (abs_sub_round x)
      rw [mul_div_cancel_left₀ _ (by norm_num : (8 : ℝ) ≠ 0), Real.arcsin_sin
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]),
        mul_div_cancel_left₀ _ Real.pi_ne_zero]
      ring
  obtain ⟨u, m, hu, hx⟩ := h1 z.re
  obtain ⟨v, n, hv, hy⟩ := h1 z.im
  exact ⟨⟨u, v⟩, m, n, hu, hv, Complex.ext hx hy⟩

private theorem cos_arcsin_div (u : ℝ) (hu : |u| ≤ 8) :
    Real.cos (2 * Real.pi * (Real.arcsin (u / 8) / Real.pi)) = 1 - u ^ 2 / 32 := by
  rw [show 2 * Real.pi * (Real.arcsin (u / 8) / Real.pi) = 2 * Real.arcsin (u / 8) by
    field_simp, Real.cos_two_mul_eq_one_sub, Real.sin_arcsin]
  · ring
  · linarith [(abs_le.1 hu).1]
  · linarith [(abs_le.1 hu).2]

/-- The level next to the marked point `1 / 2`. -/
theorem saddleLevel_half_add (hre : |w.re| ≤ 8) (him : |w.im| ≤ 8) :
    saddleLevel (1 / 2 + sineDisc w) = ‖w‖ ^ 2 / 64 - 1 := by
  have h1 : 2 * Real.pi * (1 / 2 + sineDisc w : ℂ).re =
      2 * Real.pi * (Real.arcsin (w.re / 8) / Real.pi) + Real.pi := by
    simp [sineDisc]
    ring
  have h2 : (1 / 2 + sineDisc w : ℂ).im = Real.arcsin (w.im / 8) / Real.pi := by simp [sineDisc]
  rw [saddleLevel, h1, h2, Real.cos_add_pi, cos_arcsin_div _ hre, cos_arcsin_div _ him,
    Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The level next to the marked point `i / 2`. -/
theorem saddleLevel_I_add (hre : |w.re| ≤ 8) (him : |w.im| ≤ 8) :
    saddleLevel (Complex.I / 2 + sineDisc w) = 1 - ‖w‖ ^ 2 / 64 := by
  have h1 : 2 * Real.pi * (Complex.I / 2 + sineDisc w : ℂ).im =
      2 * Real.pi * (Real.arcsin (w.im / 8) / Real.pi) + Real.pi := by
    simp [sineDisc]
    ring
  have h2 : (Complex.I / 2 + sineDisc w : ℂ).re = Real.arcsin (w.re / 8) / Real.pi := by
    simp [sineDisc]
  rw [saddleLevel, h1, h2, Real.cos_add_pi, cos_arcsin_div _ hre, cos_arcsin_div _ him,
    Complex.sq_norm, Complex.normSq_apply]
  ring

/-! ### The argument of a crossing -/

private theorem arg_neg_exp {θ : ℝ} (h : 0 < θ) (h' : θ < Real.pi) :
    (-Complex.exp (θ * Complex.I)).arg = θ - Real.pi ∧
      (-Complex.exp (-θ * Complex.I)).arg = Real.pi - θ := by
  have h1 : ∀ x : ℝ, x ∈ Ioc (-Real.pi) Real.pi → (Complex.exp (x * Complex.I)).arg = x := by
    intro x hx
    rw [Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I hx]
  constructor
  · rw [← h1 (θ - Real.pi) ⟨by linarith, by linarith⟩]
    congr 1
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
  · rw [← h1 (Real.pi - θ) ⟨by linarith, by linarith⟩]
    congr 1
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, neg_mul,
      Complex.exp_neg, neg_div, one_div]

private theorem hadd_eq {f : ℂ → ℂ} (hadd : ∀ z ∈ markedPlane, ∀ m n : ℤ, f (z + ⟨m, n⟩) = f z)
    {z z' : ℂ} (hz : z ∈ markedPlane) {m n : ℤ} (h : z = z' + ⟨m, n⟩) : f z' = f z := by
  rw [← hadd z hz (-m) (-n), h, add_assoc, show (⟨m, n⟩ : ℂ) + ⟨(-m : ℤ), (-n : ℤ)⟩ = 0 by
    simp [Complex.ext_iff], add_zero]

private theorem rimAngle_eq {s r : ℝ} (hr : 0 ≤ r) (h : s = 1 - r ^ 2 / 64) :
    rimAngle s = Real.pi - 2 * Real.arctan (2 * r) := by
  rw [rimAngle, h, show 1 - (1 - r ^ 2 / 64) = (r / 8) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  congr 3
  ring

/-- **The argument of a function on the torus** which turns half around the circle next to the two
marked points. -/
theorem isRimmed_arg {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f markedPlane)
    (hf1 : ∀ z ∈ markedPlane, f z ∈ Complex.slitPlane)
    (hadd : ∀ z ∈ markedPlane, ∀ m n : ℤ, f (z + ⟨m, n⟩) = f z)
    (hw : ∀ w, w ≠ 0 → ‖w‖ < 1 →
      f (1 / 2 + sineDisc w) = -Complex.exp ((2 * Real.arctan (2 * ‖w‖) : ℝ) * Complex.I) ∧
      f (Complex.I / 2 + sineDisc w) =
        -Complex.exp (-(2 * Real.arctan (2 * ‖w‖) : ℝ) * Complex.I))
    (hoff : ∀ z ∈ markedPlane, (∃ w : ℂ, ∃ m n : ℤ, ‖w‖ < 1 ∧
      (z = 1 / 2 + sineDisc w + ⟨m, n⟩ ∨ z = Complex.I / 2 + sineDisc w + ⟨m, n⟩)) ∨
      |(f z).arg| < 1) : IsRimmed fun z => (f z).arg where
  contDiffOn := by
    have h1 : ContDiffOn ℝ ∞ (fun z => Complex.log (f z)) markedPlane := fun z hz =>
      ((Complex.contDiffAt_log (hf1 z hz)).restrict_scalars ℝ).comp_contDiffWithinAt z (hf z hz)
    exact (Complex.imCLM.contDiff.comp_contDiffOn h1).congr fun z _ => (Complex.log_im _).symm
  add_eq m n hz := by rw [hadd _ hz]
  eq_right {z} hz h := by
    obtain ⟨w, m, n, hre, him, hwz⟩ := exists_sineDisc (z - Complex.I / 2)
    have hwz : z = Complex.I / 2 + sineDisc w + ⟨m, n⟩ := by linear_combination hwz
    have hs := hwz ▸ (saddleLevel_add _ m n).trans (saddleLevel_I_add hre him)
    have hw1 : ‖w‖ < 1 := by nlinarith [norm_nonneg w]
    have hw0 : w ≠ 0 := by
      rintro rfl
      refine (hz.2 m n).2 (hwz.trans (Complex.ext ?_ ?_)) <;> simp [sineDisc, add_comm]
    have h1 : 0 < Real.arctan (2 * ‖w‖) := Real.arctan_pos.2 (by positivity)
    rw [← hadd_eq hadd hz hwz, (hw w hw0 hw1).2, (arg_neg_exp (by linarith)
      (by linarith [Real.arctan_lt_pi_div_two (2 * ‖w‖)])).2, rimAngle_eq (norm_nonneg w) hs]
  eq_left {z} hz h := by
    obtain ⟨w, m, n, hre, him, hwz⟩ := exists_sineDisc (z - 1 / 2)
    have hwz : z = 1 / 2 + sineDisc w + ⟨m, n⟩ := by linear_combination hwz
    have hs := hwz ▸ (saddleLevel_add _ m n).trans (saddleLevel_half_add hre him)
    have hw1 : ‖w‖ < 1 := by nlinarith [norm_nonneg w]
    have hw0 : w ≠ 0 := by
      rintro rfl
      refine (hz.2 m n).1 (hwz.trans (Complex.ext ?_ ?_)) <;> simp [sineDisc, add_comm]
    have h1 : 0 < Real.arctan (2 * ‖w‖) := Real.arctan_pos.2 (by positivity)
    rw [← hadd_eq hadd hz hwz, (hw w hw0 hw1).1, (arg_neg_exp (by linarith)
      (by linarith [Real.arctan_lt_pi_div_two (2 * ‖w‖)])).1,
      rimAngle_eq (norm_nonneg w) (by rw [hs]; ring), neg_sub]
  abs_lt {z} hz h := by
    refine (hoff z hz).resolve_left ?_
    rintro ⟨w, m, n, hw, hz | hz⟩
    · have h1 := Complex.abs_re_le_norm w
      have h2 := Complex.abs_im_le_norm w
      rw [hz, saddleLevel_add, saddleLevel_half_add (by linarith) (by linarith)] at h
      have h3 := (abs_le.1 h).1
      nlinarith [norm_nonneg w]
    · have h1 := Complex.abs_re_le_norm w
      have h2 := Complex.abs_im_le_norm w
      rw [hz, saddleLevel_add, saddleLevel_I_add (by linarith) (by linarith)] at h
      have h3 := (abs_le.1 h).2
      nlinarith [norm_nonneg w]

/-! ### The reflection -/

/-- The domain of the coordinates is periodic. -/
theorem add_mem_markedPlane (hz : z ∈ markedPlane) (m n : ℤ) : z + ⟨m, n⟩ ∈ markedPlane := by
  refine ⟨add_mem_holedPlane hz.1 m n, fun k l => ⟨fun h => ?_, fun h => ?_⟩⟩
  · refine (hz.2 (k - m) (l - n)).1 ((eq_sub_of_add_eq h).trans ?_)
    refine Complex.ext ?_ ?_ <;> simp
    ring
  · refine (hz.2 (k - m) (l - n)).2 ((eq_sub_of_add_eq h).trans ?_)
    refine Complex.ext ?_ ?_ <;> simp
    ring

private theorem neg_conj_add (z : ℂ) (m n : ℤ) :
    -conj (z + ⟨m, n⟩) = -conj z + ⟨(-m : ℤ), n⟩ := by
  refine Complex.ext ?_ ?_ <;> simp [add_comm]

private theorem neg_conj_neg_conj (z : ℂ) : -conj (-conj z) = z := by simp

/-- Reflected points have the same image in the torus if and only if the points have. -/
theorem exists_neg_conj_iff {z z' : ℂ} :
    (∃ m n : ℤ, -conj z' = -conj z + ⟨m, n⟩) ↔ ∃ m n : ℤ, z' = z + ⟨m, n⟩ := by
  constructor <;> rintro ⟨m, n, h⟩ <;> refine ⟨-m, n, ?_⟩
  · rw [← neg_conj_neg_conj z', h, neg_conj_add, neg_conj_neg_conj]
  · rw [h, neg_conj_add]

/-- The reflected function. -/
theorem IsRimmed.comp_neg_conj {c : ℂ → ℝ} (hc : IsRimmed c) : IsRimmed fun z => c (-conj z) := by
  have h1 : ∀ z, saddleLevel (-conj z) = saddleLevel z := fun z => by
    simp [saddleLevel]
  exact {
    contDiffOn := hc.contDiffOn.comp (Complex.conjCLE.contDiff.neg.contDiffOn)
      fun z hz => neg_conj_mem_markedPlane hz
    add_eq := fun m n hz => by
      rw [neg_conj_add, hc.add_eq _ _ (neg_conj_mem_markedPlane hz)]
    eq_right := fun {z} hz h => by
      rw [← h1 z] at h ⊢
      exact hc.eq_right (neg_conj_mem_markedPlane hz) h
    eq_left := fun {z} hz h => by
      rw [← h1 z] at h ⊢
      exact hc.eq_left (neg_conj_mem_markedPlane hz) h
    abs_lt := fun {z} hz h => hc.abs_lt (neg_conj_mem_markedPlane hz) (by rwa [h1]) }

end FurtherProofs.PropertyP
