/-
The small sphere less a standard small ball as a disc.
-/
import Canon.Lemmas.Lasagna.FlatDisc
import Canon.Lemmas.Lasagna.TwoHandle.KhR.SphereChart

/-!
# The model of the surface of a cap

In the chart of the small sphere the complement of the disc of radius `r` about the origin is the
image of the closed unit disc under `y ↦ (r / ‖y‖²) • y`, which extends smoothly over `y = 0` to
the point at infinity.

## Main definitions and results

* `Lasagna.CapChart.discMap`, `Lasagna.CapChart.discInv`: the parametrisation and its inverse.
* `Lasagna.CapChart.image_discMap_closedBall`: its image.
-/

open scoped ContDiff Topology
open Metric Set Function
open Lasagna.FlatDisc (plane plane_apply)

noncomputable section

namespace Lasagna.CapChart

/-- The plane of the parameters. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The parametrisation of the small sphere less its small standard disc. -/
def discMap (r : ℝ) (y : E2) : E4 :=
  centre + (r ^ 2 + (y 0 ^ 2 + y 1 ^ 2))⁻¹ • (!₂[r * y 0, r * y 1, -(y 0 ^ 2 + y 1 ^ 2), 0] : E4)

/-- The inverse of the parametrisation. -/
def discInv (r : ℝ) (x : E4) : E2 := (r / (x 2 + 1 / 2)) • (!₂[x 0, x 1] : E2)

variable {r : ℝ}

theorem denom_pos (hr : 0 < r) (y : E2) : 0 < r ^ 2 + (y 0 ^ 2 + y 1 ^ 2) := by positivity

theorem discMap_apply (r : ℝ) (y : E2) :
    discMap r y = !₂[r * y 0 / (r ^ 2 + (y 0 ^ 2 + y 1 ^ 2)),
      r * y 1 / (r ^ 2 + (y 0 ^ 2 + y 1 ^ 2)),
      1 / 2 - (y 0 ^ 2 + y 1 ^ 2) / (r ^ 2 + (y 0 ^ 2 + y 1 ^ 2)), 0] := by
  ext i
  fin_cases i <;> simp [discMap, centre] <;> ring

theorem discMap_two (hr : 0 < r) (y : E2) :
    discMap r y 2 + 1 / 2 = r ^ 2 / (r ^ 2 + (y 0 ^ 2 + y 1 ^ 2)) := by
  have := denom_pos hr y
  rw [discMap_apply]
  simp
  field_simp
  ring

theorem discInv_discMap (hr : 0 < r) (y : E2) : discInv r (discMap r y) = y := by
  have := denom_pos hr y
  rw [discInv, discMap_two hr, discMap_apply]
  ext i
  fin_cases i <;> simp <;> field_simp

theorem discMap_mem_smallSphere (hr : 0 < r) (y : E2) : discMap r y ∈ smallSphere := by
  have := denom_pos hr y
  refine ⟨?_, by simp [discMap_apply]⟩
  rw [discMap_apply, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_four]
  field_simp
  ring

theorem contDiff_discMap (hr : 0 < r) : ContDiff ℝ ∞ (discMap r) := by
  have h : ∀ i : Fin 2, ContDiff ℝ ∞ fun y : E2 => y i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hq : ContDiff ℝ ∞ fun y : E2 => y 0 ^ 2 + y 1 ^ 2 := ((h 0).pow 2).add ((h 1).pow 2)
  refine contDiff_const.add (((contDiff_const.add hq).inv fun y => (denom_pos hr y).ne').smul ?_)
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp
  · exact contDiff_const.mul (h 0)
  · exact contDiff_const.mul (h 1)
  · exact ((h 1).pow 2).neg.add ((h 0).pow 2).neg
  · exact contDiff_const

theorem contDiffOn_discInv (r : ℝ) : ContDiffOn ℝ ∞ (discInv r) {x | x 2 + 1 / 2 ≠ 0} := by
  have h : ∀ i : Fin 4, ContDiff ℝ ∞ fun x : E4 => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  refine ((contDiff_const.contDiffOn.div ((h 2).add contDiff_const).contDiffOn fun x hx => hx).smul
    (ContDiff.contDiffOn ?_))
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp
  · exact h 0
  · exact h 1

/-- Off the point at infinity the parametrisation is the inversion of the plane. -/
theorem discMap_eq_ofPlane (hr : 0 < r) {y : E2} (hy : y ≠ 0) :
    discMap r y = ofPlane (plane ((r / ‖y‖ ^ 2) • y)) := by
  have := denom_pos hr y
  have hn : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hpos : 0 < y 0 ^ 2 + y 1 ^ 2 := by
    rw [← hn]
    have := norm_pos_iff.2 hy
    positivity
  rw [hn, discMap_apply, ofPlane, plane_apply]
  ext i
  fin_cases i <;>
    simp [invert, reflect, origin, centre, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] <;>
    field_simp <;> ring

theorem discMap_zero (r : ℝ) : discMap r 0 = centre := by
  ext i
  fin_cases i <;> simp [discMap]

/-- The image of the closed disc is the sphere less the image of the small open ball. -/
theorem image_discMap_closedBall (hr : 0 < r) (hr1 : r ≤ 1) :
    discMap r '' closedBall (0 : E2) 1 =
      smallSphere \ ((fun p => ofPlane (r • p)) '' ball 0 1) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨discMap_mem_smallSphere hr y, fun ⟨p, hp, he⟩ => ?_⟩
    rw [mem_closedBall_zero_iff] at hy
    rw [mem_ball_zero_iff] at hp
    rcases eq_or_ne y 0 with rfl | hy0
    · rw [discMap_zero, ← ofPlane_origin] at he
      have h := congrArg (fun z => ‖toPlane z‖) he
      simp only [toPlane_ofPlane] at h
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, show ‖origin‖ = 1 by simp [origin]] at h
      nlinarith
    · rw [discMap_eq_ofPlane hr hy0] at he
      have h := congrArg (fun z => ‖toPlane z‖) he
      simp only [toPlane_ofPlane] at h
      have hy' := norm_pos_iff.2 hy0
      rw [FlatDisc.norm_plane, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hr, abs_of_pos (by positivity), div_mul_eq_mul_div, pow_two,
        mul_div_mul_right _ _ hy'.ne', eq_div_iff hy'.ne'] at h
      nlinarith [mul_lt_mul_of_pos_left hp hr, mul_le_mul_of_nonneg_left hy
        (mul_nonneg hr.le (norm_nonneg p))]
  · rintro ⟨hx, hnot⟩
    have hx2 : 0 < x 2 + 1 / 2 := by
      have h1 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 / 4 := by
        have := EuclideanSpace.norm_sq_eq x
        rw [hx.1, Fin.sum_univ_four] at this
        simp [hx.2] at this
        linarith
      rcases lt_or_eq_of_le (show 0 ≤ x 2 + 1 / 2 by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
        with h | h
      · exact h
      · exfalso
        refine hnot ⟨0, mem_ball_self one_pos, ?_⟩
        have h0 : x 0 = 0 ∧ x 1 = 0 := by constructor <;> nlinarith
        have hn : ‖(!₂[0, 0, -1, 0] : E4)‖ = 1 := by
          simp [EuclideanSpace.norm_eq, Fin.sum_univ_four]
        ext i
        fin_cases i <;>
          simp [ofPlane, invert, reflect, origin, centre, hn, h0.1, h0.2, hx.2] <;> linarith
    have hinv : discMap r (discInv r x) = x := by
      have h1 : x 0 ^ 2 + x 1 ^ 2 = 1 / 4 - x 2 ^ 2 := by
        have := EuclideanSpace.norm_sq_eq x
        rw [hx.1, Fin.sum_univ_four] at this
        simp [hx.2] at this
        linarith
      have hw : x 2 + 1 / 2 ≠ 0 := hx2.ne'
      have e : (discInv r x) 0 ^ 2 + (discInv r x) 1 ^ 2 =
          r ^ 2 * (1 / 2 - x 2) / (x 2 + 1 / 2) := by
        rw [show (discInv r x) 0 = r / (x 2 + 1 / 2) * x 0 by simp [discInv],
          show (discInv r x) 1 = r / (x 2 + 1 / 2) * x 1 by simp [discInv], eq_div_iff hw,
          mul_pow, mul_pow, ← mul_add, h1, div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div,
          div_eq_iff (pow_ne_zero 2 hw)]
        ring
      have hd : r ^ 2 + ((discInv r x) 0 ^ 2 + (discInv r x) 1 ^ 2) = r ^ 2 / (x 2 + 1 / 2) := by
        rw [e, eq_div_iff hw, add_mul, div_mul_cancel₀ _ hw]
        ring
      have hw2 : x 2 * 2 + 1 ≠ 0 := by linarith
      have hw3 : 1 + x 2 * 2 ≠ 0 := by linarith
      rw [discMap_apply, hd, e]
      ext i
      fin_cases i <;> simp only [discInv, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] <;>
        simp [hx.2] <;> field_simp <;> ring_nf <;> field_simp <;> ring
    refine ⟨discInv r x, mem_closedBall_zero_iff.2 (not_lt.1 fun hlt => hnot ?_), hinv⟩
    set y := discInv r x
    have hy : y ≠ 0 := fun h => by simp [h] at hlt; linarith
    refine ⟨plane ((1 / ‖y‖ ^ 2) • y), ?_, ?_⟩
    · rw [mem_ball_zero_iff, FlatDisc.norm_plane, norm_smul, norm_div, norm_one, norm_pow,
        norm_norm, pow_two, div_mul_eq_mul_div, one_mul, div_mul_cancel_right₀ (by linarith)]
      exact inv_lt_one_of_one_lt₀ hlt
    · show ofPlane (r • plane ((1 / ‖y‖ ^ 2) • y)) = x
      rw [← hinv, discMap_eq_ofPlane hr hy, ← map_smul, smul_smul, mul_one_div]

end Lasagna.CapChart

end
