/-
Coordinates of the unit ball in which parallels of the great circle bound parallel discs.
-/
import Canon.Lemmas.Lasagna.SphereSquare.Coordinates
import Canon.Lemmas.Knot.SphereTubeMap
import Canon.Lemmas.Manifold.SupportedFamily
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Parallel discs

The parallels `t ↦ (e^{it}, w) / √(1 + |w|²)` of the great circle bound disjoint discs in the unit
ball.  Rounding the cones over them at the origin gives coordinates `(ζ, w)` of `ℝ⁴`, in which these
discs are `|ζ| ≤ 1` and, from radius `1/2` on, `|ζ|` is the radius.

## Main definitions and results

* `FurtherNotions.discMap`: the coordinates.
* `FurtherNotions.discMap_polar`: the discs are cones near the sphere.
-/

open scoped ContDiff
open Lasagna.SphereSquare (complexCoords)
open Knot.SphereTube (tubeFun)

noncomputable section

namespace FurtherNotions

/-- The square `t` of a radius, rounded near zero so as to be positive. -/
def roundedSq (t : ℝ) : ℝ := 1 / 32 + (t - 1 / 32) * Real.smoothTransition (32 * t - 1)

theorem roundedSq_of_ge {t : ℝ} (ht : 1 / 16 ≤ t) : roundedSq t = t := by
  rw [roundedSq, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem le_roundedSq (t : ℝ) : 1 / 32 ≤ roundedSq t := by
  rw [roundedSq, le_add_iff_nonneg_right]
  rcases le_total t (1 / 32) with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  · exact mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)

theorem roundedSq_pos (t : ℝ) : 0 < roundedSq t := (by norm_num : (0 : ℝ) < 1 / 32).trans_le
  (le_roundedSq t)

theorem roundedSq_le {t : ℝ} (ht : t ≤ 1 / 16) : roundedSq t ≤ 1 / 16 := by
  rw [roundedSq]
  rcases le_total t (1 / 32) with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  · nlinarith [Real.smoothTransition.nonneg (32 * t - 1), Real.smoothTransition.le_one (32 * t - 1)]

theorem contDiff_roundedSq : ContDiff ℝ ∞ roundedSq :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

/-- The distance of the discs over a point of the plane, in the unit of their coordinates. -/
def discWidth (z : ℂ) : ℝ := √(roundedSq (‖z‖ ^ 2))

theorem discWidth_pos (z : ℂ) : 0 < discWidth z := Real.sqrt_pos.2 (roundedSq_pos _)

theorem discWidth_sq (z : ℂ) : discWidth z ^ 2 = roundedSq (‖z‖ ^ 2) :=
  Real.sq_sqrt (roundedSq_pos _).le

theorem discWidth_of_ge {z : ℂ} (hz : 1 / 16 ≤ ‖z‖ ^ 2) : discWidth z = ‖z‖ := by
  rw [discWidth, roundedSq_of_ge hz, Real.sqrt_sq (norm_nonneg z)]

theorem contDiff_discWidth : ContDiff ℝ ∞ discWidth :=
  (contDiff_roundedSq.comp (contDiff_norm_sq ℝ)).sqrt fun _ => (roundedSq_pos _).ne'

/-- The factor `√(1 + |w|²)`. -/
def discScale (w : ℂ) : ℝ := √(1 + ‖w‖ ^ 2)

theorem discScale_pos (w : ℂ) : 0 < discScale w := Real.sqrt_pos.2 (by positivity)

theorem discScale_sq (w : ℂ) : discScale w ^ 2 = 1 + ‖w‖ ^ 2 := Real.sq_sqrt (by positivity)

theorem contDiff_discScale : ContDiff ℝ ∞ discScale :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun w => by positivity

/-- **The coordinates**: the discs are the images of the planes `ℂ × {w}`. -/
def discMap (q : ℂ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  complexCoords.symm ((discScale q.2)⁻¹ • q.1, discWidth ((discScale q.2)⁻¹ • q.1) • q.2)

/-- The inverse of the coordinates. -/
def discCoord (x : EuclideanSpace ℝ (Fin 4)) : ℂ × ℂ :=
  (discScale ((discWidth (complexCoords x).1)⁻¹ • (complexCoords x).2) • (complexCoords x).1,
    (discWidth (complexCoords x).1)⁻¹ • (complexCoords x).2)

theorem discCoord_discMap (q : ℂ × ℂ) : discCoord (discMap q) = q := by
  have h1 := (discWidth_pos ((discScale q.2)⁻¹ • q.1)).ne'
  have h2 := (discScale_pos q.2).ne'
  rw [discCoord, discMap, ContinuousLinearEquiv.apply_symm_apply]
  simp only [inv_smul_smul₀ h1, smul_inv_smul₀ h2]

theorem discMap_discCoord (x : EuclideanSpace ℝ (Fin 4)) : discMap (discCoord x) = x := by
  have h1 := (discWidth_pos (complexCoords x).1).ne'
  have h2 := (discScale_pos ((discWidth (complexCoords x).1)⁻¹ • (complexCoords x).2)).ne'
  rw [discCoord, discMap]
  simp only [inv_smul_smul₀ h2, smul_inv_smul₀ h1]
  exact complexCoords.symm_apply_apply x

theorem contDiff_discMap : ContDiff ℝ ∞ discMap := by
  have h : ContDiff ℝ ∞ fun q : ℂ × ℂ => (discScale q.2)⁻¹ • q.1 :=
    ((contDiff_discScale.comp contDiff_snd).inv fun q => (discScale_pos q.2).ne').smul contDiff_fst
  exact complexCoords.symm.contDiff.comp
    (h.prodMk ((contDiff_discWidth.comp h).smul contDiff_snd))

theorem contDiff_discCoord : ContDiff ℝ ∞ discCoord := by
  have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => (complexCoords x).1 :=
    contDiff_fst.comp complexCoords.contDiff
  have h2 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) =>
      (discWidth (complexCoords x).1)⁻¹ • (complexCoords x).2 :=
    ((contDiff_discWidth.comp h1).inv fun x => (discWidth_pos _).ne').smul
      (contDiff_snd.comp complexCoords.contDiff)
  exact ((contDiff_discScale.comp h2).smul h1).prodMk h2

theorem norm_sq_complexCoords_symm (q : ℂ × ℂ) :
    ‖complexCoords.symm q‖ ^ 2 = ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by
  have h : complexCoords.symm q = !₂[q.1.re, q.1.im, q.2.re, q.2.im] := rfl
  rw [h, EuclideanSpace.norm_sq_eq, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.normSq_apply]
  simp [Fin.sum_univ_four]
  ring

/-- From radius `1/2` on the first coordinate has the radius for modulus. -/
theorem norm_discMap {q : ℂ × ℂ} (hq : ‖q.2‖ ≤ 1) (h : 1 / 2 ≤ ‖q.1‖) : ‖discMap q‖ = ‖q.1‖ := by
  have hs := discScale_sq q.2
  have hpos := discScale_pos q.2
  have hz : ‖(discScale q.2)⁻¹ • q.1‖ ^ 2 = ‖q.1‖ ^ 2 / (1 + ‖q.2‖ ^ 2) := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, mul_pow, inv_pow, hs, inv_mul_eq_div]
  have hge : 1 / 16 ≤ ‖(discScale q.2)⁻¹ • q.1‖ ^ 2 := by
    rw [hz, le_div_iff₀ (by positivity)]
    nlinarith [norm_nonneg q.2]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [discMap, norm_sq_complexCoords_symm]
  simp only
  rw [norm_smul (discWidth _), Real.norm_of_nonneg (discWidth_pos _).le, discWidth_of_ge hge,
    mul_pow, hz]
  field_simp

theorem norm_discMap_lt {q : ℂ × ℂ} (hq : ‖q.2‖ ≤ 1) (h : ‖q.1‖ < 1) : ‖discMap q‖ < 1 := by
  rcases le_total (1 / 2) ‖q.1‖ with h' | h'
  · rwa [norm_discMap hq h']
  have hs : 1 ≤ discScale q.2 := Real.one_le_sqrt.2 (by nlinarith [norm_nonneg q.2])
  have hz : ‖(discScale q.2)⁻¹ • q.1‖ ≤ 1 / 2 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (discScale_pos _).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hs)).trans h'
  have hsq : ‖(discScale q.2)⁻¹ • q.1‖ ^ 2 ≤ 1 / 4 :=
    (pow_le_pow_left₀ (norm_nonneg _) hz 2).trans (by norm_num)
  have hw : roundedSq (‖(discScale q.2)⁻¹ • q.1‖ ^ 2) ≤ 1 / 4 := by
    rcases le_total (1 / 16) (‖(discScale q.2)⁻¹ • q.1‖ ^ 2) with h1 | h1
    · rwa [roundedSq_of_ge h1]
    · exact (roundedSq_le h1).trans (by norm_num)
  refine (pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
  rw [discMap, norm_sq_complexCoords_symm]
  simp only
  rw [norm_smul (discWidth _), Real.norm_of_nonneg (discWidth_pos _).le, mul_pow, discWidth_sq]
  have hq2 : ‖q.2‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg q.2]
  nlinarith [roundedSq_pos (‖(discScale q.2)⁻¹ • q.1‖ ^ 2), sq_nonneg ‖q.2‖]

/-- A disc is the cone over its boundary near the sphere. -/
theorem discMap_polar {w : ℂ} (hw : ‖w‖ ≤ 1) {r : ℝ} (hr : 1 / 2 ≤ r) (t : ℝ) :
    discMap (r * Complex.exp (t * Complex.I), w) = r • tubeFun 0 (t, w) := by
  have hr0 : 0 < r := by linarith
  have hpos := discScale_pos w
  have hrho : Knot.SphereTube.rho (t, w) = discScale w := rfl
  have htw : Knot.SphereTube.twist 0 (t, w) = w := by simp [Knot.SphereTube.twist]
  have hn : ‖(discScale w)⁻¹ • ((r : ℂ) * Complex.exp (t * Complex.I))‖ = r * (discScale w)⁻¹ := by
    rw [norm_smul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr0.le, norm_inv, Real.norm_of_nonneg hpos.le, mul_comm]
  have hge : 1 / 16 ≤ ‖(discScale w)⁻¹ • ((r : ℂ) * Complex.exp (t * Complex.I))‖ ^ 2 := by
    rw [hn, mul_pow, inv_pow, discScale_sq, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    nlinarith [norm_nonneg w]
  have h : ∀ q : ℂ × ℂ, complexCoords.symm q = !₂[q.1.re, q.1.im, q.2.re, q.2.im] := fun _ => rfl
  rw [discMap, h, discWidth_of_ge hge, hn]
  ext i
  fin_cases i <;>
    simp [Knot.SphereTube.tubeFun_apply_zero, Knot.SphereTube.tubeFun_apply_one,
      Knot.SphereTube.tubeFun_apply_two, Knot.SphereTube.tubeFun_apply_three, hrho, htw,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> ring

/-! ### Motions of the discs -/

open Manifold in
/-- **Motions of the discs.**  A motion of the disc coordinate, run over the radii from `5/8` to
`7/8` after its inverse, is a motion of the unit ball. -/
theorem exists_discMotion {Φ : ℝ → ℂ → ℂ} (hΦ : IsSupportedFamily (Metric.ball 0 1) Φ) {c : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ c) (h0 : ∀ r ≤ 5 / 8, c r = 0) (h1 : ∀ r, 7 / 8 ≤ r → c r = 1) :
    ∃ Θ : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4),
      IsSupportedFamily (Metric.ball 0 1) Θ ∧
      ∀ z w, Θ 1 (discMap (z, Φ 1 w)) = discMap (z, Φ (c ‖z‖) w) := by
  obtain ⟨hs, hid, ⟨Φ', hs', hinv⟩, C, hC, hCO, hfix⟩ := hΦ
  have hfix' : ∀ t, ∀ w ∉ C, Φ' t w = w := fun t w hw => by
    conv_lhs => rw [← hfix t w hw]
    exact (hinv t w).1
  have hid' : ∀ w, Φ' 0 w = w := fun w => by simpa [hid] using (hinv 0 w).1
  have hclock : ContDiff ℝ ∞ fun z : ℂ => c ‖z‖ := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    rcases lt_or_ge ‖z‖ (5 / 8) with h | h
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with y hy
      exact h0 _ (le_of_lt hy)
    · exact hc.contDiffAt.comp z (contDiffAt_norm ℝ (norm_pos_iff.1 (by linarith)))
  have hq : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) => discCoord p.2 :=
    contDiff_discCoord.comp contDiff_snd
  have hsc : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) =>
      p.1 * c ‖(discCoord p.2).1‖ :=
    contDiff_fst.mul (hclock.comp (contDiff_fst.comp hq))
  have hout : ∀ x ∉ discMap '' (Metric.closedBall 0 (7 / 8) ×ˢ C),
      c ‖(discCoord x).1‖ = 1 ∨ (discCoord x).2 ∉ C := fun x hx => by
    by_contra hne
    push Not at hne
    refine hx ⟨discCoord x, ⟨mem_closedBall_zero_iff.2 ?_, hne.2⟩, discMap_discCoord x⟩
    exact le_of_lt (not_le.1 fun h => hne.1 (h1 _ h))
  refine ⟨fun s x => discMap ((discCoord x).1,
    Φ (s * c ‖(discCoord x).1‖) (Φ' s (discCoord x).2)), ⟨?_, fun x => ?_,
      ⟨fun s x => discMap ((discCoord x).1,
        Φ s (Φ' (s * c ‖(discCoord x).1‖) (discCoord x).2)), ?_, fun s x => ?_⟩,
      discMap '' (Metric.closedBall 0 (7 / 8) ×ˢ C),
      ((isCompact_closedBall _ _).prod hC).image contDiff_discMap.continuous, ?_,
      fun s x hx => ?_⟩, fun z w => ?_⟩
  · exact contDiff_discMap.comp ((contDiff_fst.comp hq).prodMk (hs.comp (hsc.prodMk
      (hs'.comp (contDiff_fst.prodMk (contDiff_snd.comp hq))))))
  · simp only [zero_mul, hid, hid', Prod.mk.eta, discMap_discCoord]
  · exact contDiff_discMap.comp ((contDiff_fst.comp hq).prodMk (hs.comp (contDiff_fst.prodMk
      (hs'.comp (hsc.prodMk (contDiff_snd.comp hq))))))
  · simp only [discCoord_discMap, (hinv _ _).1, (hinv _ _).2, Prod.mk.eta, discMap_discCoord,
      and_self]
  · rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
    exact mem_ball_zero_iff.2 (norm_discMap_lt (mem_ball_zero_iff.1 (hCO hq2)).le
      ((mem_closedBall_zero_iff.1 hq1).trans_lt (by norm_num)))
  · rcases hout x hx with h | h
    · simp only [h, mul_one, (hinv _ _).2, Prod.mk.eta, discMap_discCoord]
    · simp only [hfix' _ _ h, hfix _ _ h, Prod.mk.eta, discMap_discCoord]
  · simp only [discCoord_discMap, (hinv _ _).1, one_mul]

end FurtherNotions

end
