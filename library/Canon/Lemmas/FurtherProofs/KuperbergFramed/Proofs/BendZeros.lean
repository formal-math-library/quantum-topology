import Canon.Lemmas.FurtherProofs.KuperbergFramed.BendFrame
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BendCut

/-!
# Where the framing of a bend is normal to the surface

The framing of a bend turns about its third vector by an angle which depends on the point. At one
point of the bent surface alone it is normal to the surface with its first vector pointing down, and
this stays so when only a part of the angle is taken.

## Main results

* `FurtherProofs.KuperbergFramed.eq_of_bendTurn`: that point.
-/

open Set Real
open Canon.BirthModel (Space height cutoff)

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The derivatives of the model of a bend. -/
theorem fderiv_height (p v : Space) : fderiv ℝ (height 1 (-1) 0) p v =
    (p 0 ^ 2 + 1 - 2 * cutoff p) * v 0 + 2 * p 1 * v 1 - 2 * p 2 * v 2 +
      p 0 * (deriv smoothTransition (2 - ‖p‖ ^ 2 / 1024) / 256) * inner ℝ p v := by
  have h (i : Fin 3) : HasFDerivAt (fun q : Space => q i)
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt
  have key : HasFDerivAt (height 1 (-1) 0) _ p := (((h 0).pow 3).mul_const (3 : ℝ)⁻¹).add
    ((((hasFDerivAt_cutoff p).const_mul (2 * (1 - 0))).const_sub (1 - 2 * 0)).mul (h 0)) |>.add
      ((((h 1).pow 2).const_mul 1).add (((h 2).pow 2).const_mul (-1)))
  rw [key.fderiv]
  simp
  ring

/-- The solutions of the equations of a normal framing. -/
private theorem eq_of_equations {x y w c D N ω : ℝ} (hN : N = x ^ 2 + y ^ 2 + w ^ 2)
    (hω : y - w ≤ -(1 / 4) → ω = 0) (hω' : 0 ≤ cos ω ∧ 0 ≤ sin ω) (hc : 0 ≤ c ∧ c ≤ 1)
    (hc' : N ≤ 1024 → c = 1) (hD : 0 ≤ D ∧ D ≤ 2) (hD' : 2048 ≤ N ∨ N ≤ 1024 → D = 0)
    (h : x ^ 3 / 3 + (1 - 2 * c) * x + (y ^ 2 - w ^ 2) = 0)
    (h1 : 2 * y * cos ω - 2 * w * sin ω + x * (D / 256) * (cos ω * y + sin ω * w) < 0)
    (h2 : -(2 * y * sin ω) - 2 * w * cos ω + x * (D / 256) * (-(sin ω * y) + cos ω * w) = 0)
    (h3 : x ^ 2 + 1 - 2 * c + x * (D / 256) * x = 0) : x = 1 ∧ y = -√(2 / 3) ∧ w = 0 := by
  have hx2 : x ^ 2 ≤ 1 := by linarith [mul_nonneg hD.1 (sq_nonneg x)]
  have hx := abs_le_one_iff_mul_self_le_one.2 ((sq x).symm.trans_le hx2)
  have hx3 := abs_le.1 ((abs_pow x 3).trans_le (pow_le_one₀ (abs_nonneg x) hx))
  have hx := abs_le.1 hx
  have he : -1 < x * (D / 512) ∧ x * (D / 512) < 1 := by constructor <;> nlinarith
  have hsc := sin_sq_add_cos_sq ω
  -- the gradient in the plane of the last two coordinates is a negative multiple of the vector
  have hY : 2 * y * (1 + x * (D / 512)) = cos ω * (2 * y * cos ω - 2 * w * sin ω +
      x * (D / 256) * (cos ω * y + sin ω * w)) := by
    linear_combination -(2 * y * (1 + x * (D / 512))) * hsc - sin ω * h2
  have hW : -(2 * w * (1 - x * (D / 512))) = sin ω * (2 * y * cos ω - 2 * w * sin ω +
      x * (D / 256) * (cos ω * y + sin ω * w)) := by
    linear_combination (2 * w * (1 - x * (D / 512))) * hsc + cos ω * h2
  have hy : y ≤ 0 := by
    by_contra! h
    linarith [mul_nonneg hω'.1 (neg_nonneg.2 h1.le),
      mul_pos h (show 0 < 1 + x * (D / 512) by linarith [he.1])]
  have hw : 0 ≤ w := by
    by_contra! h
    linarith [mul_nonneg hω'.2 (neg_nonneg.2 h1.le),
      mul_pos (neg_pos.2 h) (show 0 < 1 - x * (D / 512) by linarith [he.2])]
  rcases le_or_gt (y - w) (-(1 / 4)) with h' | h'
  · rw [hω h', sin_zero, zero_mul, neg_eq_zero] at hW
    obtain rfl : w = 0 := (mul_eq_zero.1 ((mul_eq_zero.1 hW).resolve_right
      (by linarith [he.2]))).resolve_left two_ne_zero
    rcases le_or_gt N 1024 with hN' | hN'
    · rw [hc' hN', hD' (.inr hN')] at h3
      rw [hc' hN'] at h
      rcases sq_eq_one_iff.1 (show x ^ 2 = 1 by linarith) with rfl | rfl
      · refine ⟨rfl, ?_, rfl⟩
        rw [show (2 / 3 : ℝ) = (-y) ^ 2 by linarith, sqrt_sq (neg_nonneg.2 hy), neg_neg]
      · linarith [sq_nonneg y]
    · nlinarith
  · have hy2 : y ^ 2 ≤ 1 / 16 := by nlinarith
    have hw2 : w ^ 2 ≤ 1 / 16 := by nlinarith
    rcases le_or_gt N 1024 with hN' | hN'
    · rw [hc' hN', hD' (.inr hN')] at h3
      rw [hc' hN'] at h
      rcases sq_eq_one_iff.1 (show x ^ 2 = 1 by linarith) with rfl | rfl <;>
        linarith [sq_nonneg y, sq_nonneg w]
    · linarith

/-- **The framing of a bend is normal to the surface at one point**, with its first vector pointing
down, and so it is when it is turned by a part of its angle alone. -/
theorem eq_of_bendTurn {p : Space} (hp : height 1 (-1) 0 p = 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h3 : fderiv ℝ (height 1 (-1) 0) p (EuclideanSpace.single 0 1) = 0)
    (h2 : fderiv ℝ (height 1 (-1) 0) p
      (bendTurn (s * bendAngle p) (EuclideanSpace.single 1 1)) = 0)
    (h1 : fderiv ℝ (height 1 (-1) 0) p
      (bendTurn (s * bendAngle p) (EuclideanSpace.single 0 1)) < 0) :
    p = !₂[1, -√(2 / 3), 0] := by
  rw [fderiv_height] at h1 h2 h3
  have hω : s * bendAngle p ∈ Icc 0 (π / 2) := by
    have hb : bendAngle p ∈ Icc 0 (π / 2) :=
      ⟨mul_nonneg pi_div_two_pos.le (smoothTransition.nonneg _),
        mul_le_of_le_one_right pi_div_two_pos.le (smoothTransition.le_one _)⟩
    exact ⟨mul_nonneg hs.1 hb.1, (mul_le_of_le_one_left hb.1 hs.2).trans hb.2⟩
  rw [height, Canon.BirthModel.coeff] at hp
  simp [bendTurn, PiLp.inner_apply, Fin.sum_univ_three] at h1 h2 h3
  have h := eq_of_equations (N := ‖p‖ ^ 2) (c := cutoff p)
    (by simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]) (fun h => by
      rw [bendAngle, smoothTransition.zero_of_nonpos (by linarith), mul_zero, mul_zero])
    ⟨cos_nonneg_of_mem_Icc ⟨by linarith [hω.1, pi_pos], hω.2⟩,
      sin_nonneg_of_nonneg_of_le_pi hω.1 (by linarith [hω.2, pi_pos])⟩
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    (fun h => smoothTransition.one_of_one_le (by linarith))
    ⟨smoothTransition.monotone.deriv_nonneg, Canon.deriv_smoothTransition_le_two _⟩
    (fun h => deriv_smoothTransition_eq_zero (h.imp (fun h => by linarith) fun h => by linarith))
    (by linear_combination hp) h1 h2 h3
  ext i
  fin_cases i <;> simp [h]

end FurtherProofs.KuperbergFramed

end
