/-
Bands about the unit circle of a plane in ℝ³, turned about their centre lines.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.DiscLoop
import Canon.Skein.FramedLink
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Bands about the unit circle

The centre line of `twistedBand m n` runs `m` times along the unit circle of the plane `x₃ = 0` of
`ℝ³`, and the band turns `n` times about it, starting upwards.

## Main definition

* `FurtherNotions.SkeinCountTests.twistedBand`: the bands.

## Main results

* `FurtherNotions.SkeinCountTests.isBandFamily_twistedBand`: for `m = ±1` it is a band.
* `FurtherNotions.SkeinCountTests.existsUnique_discLoop_mul`, `boundarySpeed_discLoop_mul`: the circle
  of the disc run in either direction.
-/

noncomputable section

open Canon.Models.CayleyDisc Real Set SkeinCount SkeinsOnBranes
open scoped Manifold ContDiff

namespace FurtherNotions.SkeinCountTests

/-- The band whose centre line runs `m` times along the unit circle and which turns `n` times about
it. -/
def twistedBand (m n : ℤ) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 + q.2 / 2 * sin (2 * π * n * q.1)) * cos (2 * π * m * q.1),
    (1 + q.2 / 2 * sin (2 * π * n * q.1)) * sin (2 * π * m * q.1), q.2 / 2 * cos (2 * π * n * q.1)]

variable {m : ℤ} (n : ℤ)

/-- The band is smooth. -/
theorem contDiff_twistedBand (m n : ℤ) : ContDiff ℝ ∞ (twistedBand m n) := by
  refine (contDiff_piLp 2).2 fun k => ?_
  fin_cases k <;> simp [twistedBand] <;> fun_prop

/-- The derivative of the band. -/
theorem fderiv_twistedBand (m n : ℤ) (q v : ℝ × ℝ) : fderiv ℝ (twistedBand m n) q v =
    !₂[(v.2 / 2 * sin (2 * π * n * q.1) + q.2 / 2 * (2 * π * n * v.1 * cos (2 * π * n * q.1))) *
        cos (2 * π * m * q.1) -
          (1 + q.2 / 2 * sin (2 * π * n * q.1)) * (2 * π * m * v.1 * sin (2 * π * m * q.1)),
      (v.2 / 2 * sin (2 * π * n * q.1) + q.2 / 2 * (2 * π * n * v.1 * cos (2 * π * n * q.1))) *
        sin (2 * π * m * q.1) +
          (1 + q.2 / 2 * sin (2 * π * n * q.1)) * (2 * π * m * v.1 * cos (2 * π * m * q.1)),
      v.2 / 2 * cos (2 * π * n * q.1) - q.2 / 2 * (2 * π * n * v.1 * sin (2 * π * n * q.1))] := by
  have h1 : HasFDerivAt (twistedBand m n) (fderiv ℝ (twistedBand m n) q) q :=
    ((contDiff_twistedBand m n).differentiable (by simp) q).hasFDerivAt
  have h2 : HasDerivAt (fun r : ℝ => q + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
  have h3 : HasDerivAt (fun r : ℝ => twistedBand m n (q + r • v)) (fderiv ℝ (twistedBand m n) q v)
      0 := h1.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by simp)
  have ht : HasDerivAt (fun r : ℝ => (q + r • v).2 / 2) (v.2 / 2) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add q.2).div_const 2
  have ha : ∀ k : ℤ, HasDerivAt (fun r : ℝ => 2 * π * k * (q + r • v).1) (2 * π * k * v.1) 0 :=
    fun k => by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add q.1).const_mul (2 * π * k)
  have hR := (ht.mul (ha n).sin).const_add 1
  refine PiLp.ext fun k =>
    ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3).unique ?_
  fin_cases k
  · refine (hR.mul (ha m).cos).congr_deriv ?_
    simp
    ring
  · refine (hR.mul (ha m).sin).congr_deriv ?_
    simp
    ring
  · refine (ht.mul (ha n).cos).congr_deriv ?_
    simp
    ring

/-- Across its centre line an unturned band points upwards. -/
theorem mfderiv_twistedBand_zero (m : ℤ) (t : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    (show EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (twistedBand m 0) (t, 0) (0, 1)) =
        (1 / 2 : ℝ) • EuclideanSpace.single 2 1 + (0 : ℝ) • w := by
  rw [mfderiv_eq_fderiv, zero_smul, add_zero]
  refine (fderiv_twistedBand m 0 (t, 0) (0, 1)).trans ?_
  ext k
  fin_cases k <;> simp

/-- The vectors of the plane in the turned frame. -/
theorem eq_zero_of_rotate {x y c d : ℝ} (h : c ^ 2 + d ^ 2 = 1) (h0 : x * c - y * d = 0)
    (h1 : x * d + y * c = 0) : x = 0 ∧ y = 0 :=
  ⟨by linear_combination c * h0 + d * h1 - x * h, by linear_combination c * h1 - d * h0 - y * h⟩

/-- The band does not reach the axis. -/
theorem radius_pos {t x : ℝ} (ht : |t| ≤ 1) : 0 < 1 + t / 2 * sin x := by
  have := abs_mul (t / 2) (sin x)
  have h1 : |t / 2 * sin x| ≤ 1 / 2 := by
    rw [abs_mul, abs_div, abs_two]
    nlinarith [abs_sin_le_one x, abs_nonneg t, abs_nonneg (sin x)]
  linarith [(abs_le.1 h1).1]

/-- Run once in either direction, it is a family of one band. -/
theorem isBandFamily_twistedBand (hm : m = 1 ∨ m = -1) :
    Skein.IsBandFamily (𝓡 3) fun _ : Fin 1 => twistedBand m n := by
  have hm0 : (m : ℝ) ≠ 0 := by rcases hm with rfl | rfl <;> norm_num
  refine ⟨fun _ => (contDiff_twistedBand m n).contMDiff, fun _ s t => ?_, fun _ s t ht => ?_,
    fun i j s t s' t' ht ht' h => ⟨Subsingleton.elim _ _, ?_⟩,
    fun _ s t _ => BoundarylessManifold.isInteriorPoint⟩
  · have h : ∀ k : ℤ, 2 * π * k * (s + 1) = 2 * π * k * s + k * (2 * π) := fun k => by ring
    simp only [twistedBand, h, sin_add_int_mul_two_pi, cos_add_int_mul_two_pi]
  · rw [mfderiv_eq_fderiv]
    refine (injective_iff_map_eq_zero (fderiv ℝ (twistedBand m n) (s, t))).2 fun v hv => ?_
    rw [fderiv_twistedBand] at hv
    have h0 := congrFun (congrArg WithLp.ofLp hv) 0
    have h1 := congrFun (congrArg WithLp.ofLp hv) 1
    have h2 := congrFun (congrArg WithLp.ofLp hv) 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.zero_apply]
      at h0 h1 h2
    obtain ⟨e0, e1⟩ := eq_zero_of_rotate
      (x := v.2 / 2 * sin (2 * π * n * s) + t / 2 * (2 * π * n * v.1 * cos (2 * π * n * s)))
      (y := (1 + t / 2 * sin (2 * π * n * s)) * (2 * π * m * v.1))
      (cos_sq_add_sin_sq (2 * π * m * s)) (by linear_combination h0) (by linear_combination h1)
    have hv1 : v.1 = 0 := by simpa [(radius_pos ht).ne', hm0, pi_ne_zero] using e1
    rw [hv1] at e0 h2
    refine Prod.ext hv1 (show v.2 = 0 from ?_)
    linear_combination 2 * sin (2 * π * n * s) * e0 + 2 * cos (2 * π * n * s) * h2 -
      v.2 * sin_sq_add_cos_sq (2 * π * n * s)
  · have h0 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 := congrFun (congrArg WithLp.ofLp h) 1
    have h2 := congrFun (congrArg WithLp.ofLp h) 2
    simp only [twistedBand, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    have hR := radius_pos (x := 2 * π * n * s) ht
    have hR' := radius_pos (x := 2 * π * n * s') ht'
    have hRR : 1 + t / 2 * sin (2 * π * n * s) = 1 + t' / 2 * sin (2 * π * n * s') := by
      refine (sq_eq_sq₀ hR.le hR'.le).1 ?_
      have e := congrArg₂ (fun x y : ℝ => x ^ 2 + y ^ 2) h0 h1
      simp only [mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one] at e
      exact e
    rw [hRR] at h0 h1
    obtain ⟨k, hk⟩ := Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Angle.cos_sin_inj (mul_left_cancel₀ hR'.ne' h0) (mul_left_cancel₀ hR'.ne' h1))
    have hs : s' = s + (-(m * k) : ℤ) := by
      have hm2 : (m : ℝ) * m = 1 := by rcases hm with rfl | rfl <;> norm_num
      push_cast
      refine mul_left_cancel₀ two_pi_pos.ne' ?_
      linear_combination -(m : ℝ) * hk + 2 * π * (s - s') * hm2
    refine ⟨?_, _, hs⟩
    have hn : 2 * π * n * s' = 2 * π * n * s + (-(m * k * n) : ℤ) * (2 * π) := by
      rw [hs]
      push_cast
      ring
    rw [hn, sin_add_int_mul_two_pi] at hRR
    rw [hn, cos_add_int_mul_two_pi] at h2
    linear_combination 2 * sin (2 * π * n * s) * hRR + 2 * cos (2 * π * n * s) * h2 -
      (t - t') * sin_sq_add_cos_sq (2 * π * n * s)

/-- The centre line of the band. -/
theorem twistedBand_zero (m n : ℤ) (t : ℝ) : twistedBand m n (t, 0) =
    !₂[(val (discLoop (m * t))).re, (val (discLoop (m * t))).im, 0] := by
  rw [val_discLoop, rim_eq]
  simp [twistedBand, mul_assoc]

/-- The circle of the disc, run `m` times, is smooth. -/
theorem contMDiff_discLoop_mul (m : ℤ) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun t : ℝ => discLoop (m * t) :=
  contMDiff_discLoop.comp (contDiff_const.mul contDiff_id).contMDiff

/-- It has period one. -/
theorem discLoop_mul_add_one (m : ℤ) (t : ℝ) : discLoop (m * (t + 1)) = discLoop (m * t) := by
  have h := periodic_discLoop.int_mul m (m * t)
  rwa [mul_one, ← mul_add_one (m : ℝ) t] at h

/-- Its speed is `m` times the speed of the circle. -/
theorem boundarySpeed_discLoop_mul (m : ℤ) (t : ℝ) :
    BorderedRiemannSurface.boundarySpeed (fun t : ℝ => discLoop (m * t)) univ t =
      m * BorderedRiemannSurface.boundarySpeed discLoop univ (m * t) := by
  rw [BorderedRiemannSurface.boundarySpeed, BorderedRiemannSurface.boundarySpeed, derivWithin_univ,
    derivWithin_univ]
  exact deriv_comp_mul_left (m : ℝ) (fun u =>
    (chartAt (EuclideanHalfSpace 2) (discLoop (m * t)) (discLoop u)).val 1) t

/-- Run once in either direction, it covers the boundary of the disc once. -/
theorem existsUnique_discLoop_mul (hm : m = 1 ∨ m = -1) {p : Surface}
    (hp : p ∈ (𝓡∂ 2).boundary Surface) :
    ∃! kθ : Fin 1 × ℝ, kθ.2 ∈ Ico (0 : ℝ) 1 ∧ discLoop (m * kθ.2) = p := by
  have hm2 : (m : ℝ) * m = 1 := by rcases hm with rfl | rfl <;> norm_num
  obtain ⟨t, ⟨ht, rfl⟩, hu⟩ := existsUnique_discLoop hp
  have hint : ∀ (x : ℝ) (k : ℤ), discLoop (x - k) = discLoop x := fun x k => by
    simpa using periodic_discLoop.sub_int_mul_eq (x := x) k
  refine ⟨(0, Int.fract (m * t)), ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩, ?_⟩
  · have h := hint t (m * ⌊m * t⌋)
    rw [← h]
    congr 1
    rw [Int.fract]
    push_cast
    linear_combination t * hm2
  · rintro ⟨k, s⟩ ⟨hs, h⟩
    refine Prod.ext (Subsingleton.elim _ _) ?_
    have h' := hu (Int.fract (m * s)) ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
      (hint (m * s) ⌊m * s⌋).trans h⟩
    have e : (m : ℝ) * t = s - (m * ⌊m * s⌋ : ℤ) := by
      rw [← h', Int.fract]
      push_cast
      linear_combination s * hm2
    show s = Int.fract (m * t)
    rw [e, Int.fract_sub_intCast, Int.fract_eq_self.2 hs]

end FurtherNotions.SkeinCountTests
