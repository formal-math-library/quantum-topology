import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Existence.Standard.Discs
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The arcs of the dual circles

The circle about the origin of radius `√(c² - 1)`, for `c = mid n i`, meets both discs of the
index `i` at right angles, and gluing carries it to itself.  With the half angle tangent `s` as
parameter gluing multiplies `s` by `(c - √(c² - 1))²`, so that an exponential change of parameter
turns the upper arc between the discs into a periodic regular curve.

## Main definitions

* `FloerTheory.AbsoluteGrading.LineModel.arc i s`: the circle, by the half angle tangent.
* `FloerTheory.AbsoluteGrading.LineModel.arcParam i θ`: the exponential parameter.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineModel.glue_arc_arcParam`: gluing shifts
  the angle by one turn. -/

noncomputable section

open Set Complex

open scoped Topology Real ComplexConjugate ContDiff

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineModel

variable {n : ℕ} {i j : Fin n} {s : ℝ}

/-- The radius of the dual arc. -/
def arcRadius (i : Fin n) : ℝ := √(mid n i ^ 2 - 1)

/-- The circle of the dual arc, by the tangent of half the angle. -/
def arc (i : Fin n) (s : ℝ) : ℂ :=
  ⟨arcRadius i * ((1 - s ^ 2) / (1 + s ^ 2)), arcRadius i * (2 * s / (1 + s ^ 2))⟩

/-- The parameter of the arc at an angle. -/
def arcParam (i : Fin n) (θ : ℝ) : ℝ :=
  Real.exp (Real.log (mid n i + arcRadius i) * (1 - θ / π))

/-- The square of the radius. -/
theorem arcRadius_sq (i : Fin n) : arcRadius i ^ 2 = mid n i ^ 2 - 1 :=
  Real.sq_sqrt (by nlinarith [four_le_mid i])

/-- The radius is less than the distance of the centres from the origin, by at most one. -/
theorem arcRadius_bounds (i : Fin n) :
    mid n i - 1 ≤ arcRadius i ∧ arcRadius i < mid n i ∧ 0 < arcRadius i := by
  have h4 := four_le_mid i
  have h0 : 0 ≤ arcRadius i := Real.sqrt_nonneg _
  have hsq := arcRadius_sq i
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- The radius is far from the centres of other circles. -/
theorem three_le_abs_sub_arcRadius (h : i ≠ j) : 3 ≤ |mid n j - arcRadius i| := by
  obtain ⟨h1, h2, -⟩ := arcRadius_bounds i
  rcases h.lt_or_gt with h | h <;> have := mid_gap h
  · exact le_abs.2 (Or.inr (by linarith))
  · exact le_abs.2 (Or.inl (by linarith))

/-- The radii of different circles differ. -/
theorem arcRadius_injective : Function.Injective (arcRadius (n := n)) := fun i j h => by
  by_contra hij
  obtain ⟨h1, h2, -⟩ := arcRadius_bounds j
  have := three_le_abs_sub_arcRadius hij
  rw [h] at this
  rcases le_abs.1 this with h | h <;> linarith

/-- The distance from the origin. -/
theorem norm_arc (i : Fin n) (s : ℝ) : ‖arc i s‖ = arcRadius i := by
  have h : normSq (arc i s) = arcRadius i ^ 2 := by
    simp only [arc, normSq_mk]
    field_simp
    ring
  rw [norm_def, h, Real.sqrt_sq (arcRadius_bounds i).2.2.le]

/-- The arc is above the line. -/
theorem arc_im_pos (hs : 0 < s) : 0 < (arc i s).im :=
  mul_pos (arcRadius_bounds i).2.2 (by positivity)

/-- The square of the distance from the left centre. -/
theorem normSq_arc_add (i : Fin n) (s : ℝ) : normSq (arc i s + mid n i) - 1 =
    2 * ((mid n i + arcRadius i) * (arcRadius i) - s ^ 2 * (mid n i - arcRadius i) * arcRadius i) /
      (1 + s ^ 2) := by
  simp only [arc, normSq_apply, add_re, add_im, ofReal_re, ofReal_im, add_zero]
  field_simp
  linear_combination (arcRadius_sq i) * (-((1 + s ^ 2) ^ 2))

/-- The reflected arc. -/
theorem arc_sub (i : Fin n) (hs : s ≠ 0) :
    ‖arc i s - mid n i‖ = ‖arc i s⁻¹ + mid n i‖ := by
  rw [norm_def, norm_def]
  refine congrArg Real.sqrt ?_
  simp only [arc, normSq_apply, add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero,
    add_zero]
  field_simp
  ring

/-- Where the arc is in the left disc. -/
theorem norm_arc_add_le_one (hs : 0 < s) :
    (‖arc i s + mid n i‖ ≤ 1 ↔ mid n i + arcRadius i ≤ s) ∧
      (1 ≤ ‖arc i s + mid n i‖ ↔ s ≤ mid n i + arcRadius i) := by
  obtain ⟨-, hlt, hpos⟩ := arcRadius_bounds i
  have hsq := arcRadius_sq i
  have e := normSq_arc_add i s
  have hd : (0 : ℝ) < 1 + s ^ 2 := by positivity
  have hfac : (mid n i + arcRadius i) * arcRadius i - s ^ 2 * (mid n i - arcRadius i) * arcRadius i =
      (mid n i - arcRadius i) * arcRadius i * ((mid n i + arcRadius i) - s) *
        ((mid n i + arcRadius i) + s) := by
    linear_combination (mid n i + arcRadius i) * arcRadius i * hsq
  have hk : 0 < 2 * ((mid n i - arcRadius i) * arcRadius i * (mid n i + arcRadius i + s)) /
      (1 + s ^ 2) := div_pos (mul_pos two_pos (mul_pos (mul_pos (by linarith) hpos)
        (by linarith [four_le_mid i]))) hd
  rw [hfac, show 2 * ((mid n i - arcRadius i) * arcRadius i * (mid n i + arcRadius i - s) *
      (mid n i + arcRadius i + s)) / (1 + s ^ 2) = (mid n i + arcRadius i - s) *
        (2 * ((mid n i - arcRadius i) * arcRadius i * (mid n i + arcRadius i + s)) / (1 + s ^ 2))
    by ring] at e
  have hN : normSq (arc i s + mid n i) = ‖arc i s + mid n i‖ ^ 2 := normSq_eq_norm_sq _
  have h0 := norm_nonneg (arc i s + (mid n i : ℂ))
  constructor <;> constructor <;> intro h <;> nlinarith

/-- Where the arc is outside both discs of its circle. -/
theorem arc_mem_openPlane (hs : 0 < s) (hA : s < mid n i + arcRadius i)
    (hB : s⁻¹ < mid n i + arcRadius i) : arc i s ∈ openPlane n := fun j => by
  rcases eq_or_ne j i with rfl | hj
  · rw [arc_sub j hs.ne']
    exact ⟨lt_of_not_ge fun h => hA.not_ge ((norm_arc_add_le_one hs).1.1 h),
      lt_of_not_ge fun h => hB.not_ge ((norm_arc_add_le_one (inv_pos.2 hs)).1.1 h)⟩
  · have h3 := three_le_abs_sub_arcRadius hj.symm
    have hm : ‖(mid n j : ℂ)‖ = mid n j := by
      rw [norm_real, Real.norm_of_nonneg (by linarith [four_le_mid j])]
    have h1 := abs_norm_sub_norm_le (mid n j : ℂ) (-arc i s)
    have h2 := abs_norm_sub_norm_le (mid n j : ℂ) (arc i s)
    rw [norm_neg, hm, norm_arc, sub_neg_eq_add, add_comm] at h1
    rw [hm, norm_arc, norm_sub_rev] at h2
    constructor <;> linarith

/-- The parameters are positive. -/
theorem arcParam_pos (i : Fin n) (θ : ℝ) : 0 < arcParam i θ := Real.exp_pos _

/-- The logarithm of the first parameter is positive. -/
theorem log_pos_arc (i : Fin n) : 0 < Real.log (mid n i + arcRadius i) :=
  Real.log_pos (by linarith [four_le_mid i, (arcRadius_bounds i).2.2])

/-- The first parameter. -/
theorem arcParam_zero (i : Fin n) : arcParam i 0 = mid n i + arcRadius i := by
  rw [arcParam, zero_div, sub_zero, mul_one,
    Real.exp_log (by linarith [four_le_mid i, (arcRadius_bounds i).2.2])]

/-- Between the two discs. -/
theorem arcParam_lt (i : Fin n) {θ : ℝ} :
    (arcParam i θ < mid n i + arcRadius i ↔ 0 < θ) ∧
      (mid n i + arcRadius i < arcParam i θ ↔ θ < 0) ∧
      ((arcParam i θ)⁻¹ < mid n i + arcRadius i ↔ θ < 2 * π) := by
  have hL := log_pos_arc i
  have hx : 0 < mid n i + arcRadius i := by linarith [four_le_mid i, (arcRadius_bounds i).2.2]
  have e : Real.log (mid n i + arcRadius i) * (1 - θ / π) - Real.log (mid n i + arcRadius i) =
      -(Real.log (mid n i + arcRadius i) / π * θ) := by ring
  have e' : -(Real.log (mid n i + arcRadius i) * (1 - θ / π)) -
      Real.log (mid n i + arcRadius i) = Real.log (mid n i + arcRadius i) / π * (θ - 2 * π) := by
    field_simp
    ring
  have hk : 0 < Real.log (mid n i + arcRadius i) / π := div_pos hL Real.pi_pos
  rw [arcParam, ← Real.exp_neg]
  refine ⟨?_, ?_, ?_⟩ <;> rw [← Real.exp_log hx, Real.exp_lt_exp, Real.exp_log hx] <;> constructor <;>
    intro h <;> nlinarith

/-- The interior of a turn is drawn in the open plane. -/
theorem arc_arcParam_mem_openPlane {θ : ℝ} (h : θ ∈ Ioo 0 (2 * π)) :
    arc i (arcParam i θ) ∈ openPlane n :=
  arc_mem_openPlane (arcParam_pos i θ) ((arcParam_lt i).1.2 h.1) ((arcParam_lt i).2.2.2 h.2)

/-- At the angle zero the arc is on the left rim. -/
theorem norm_arc_zero (i : Fin n) : ‖arc i (arcParam i 0) + mid n i‖ = 1 := by
  obtain ⟨h1, h2⟩ := norm_arc_add_le_one (i := i) (arcParam_pos i 0)
  rw [arcParam_zero] at h1 h2 ⊢
  exact le_antisymm (h1.2 le_rfl) (h2.2 le_rfl)

/-- **Gluing shifts the angle by one turn.** -/
theorem glue_arc_arcParam (i : Fin n) (θ : ℝ) :
    glue n i (arc i (arcParam i θ)) = arc i (arcParam i (θ + 2 * π)) := by
  obtain ⟨-, hlt, hpos⟩ := arcRadius_bounds i
  have hx : 0 < mid n i + arcRadius i := by linarith [four_le_mid i]
  have hsq := arcRadius_sq i
  have hp : arcParam i (θ + 2 * π) = arcParam i θ * ((mid n i + arcRadius i) ^ 2)⁻¹ := by
    rw [show ((mid n i + arcRadius i) ^ 2)⁻¹ =
        Real.exp (-(2 * Real.log (mid n i + arcRadius i))) by
      rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hx, sq], arcParam, arcParam,
      ← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [hp]
  set s := arcParam i θ
  have hs : 0 < s := arcParam_pos i θ
  set c := mid n i with hc
  set r := arcRadius i
  have hq : (0 : ℝ) < (c + r) ^ 2 + (c - r) ^ 2 * s ^ 2 := by positivity
  have hN : normSq (arc i s + c) = ((c + r) ^ 2 + (c - r) ^ 2 * s ^ 2) / (1 + s ^ 2) := by
    simp only [arc, normSq_apply, add_re, add_im, ofReal_re, ofReal_im, add_zero]
    field_simp
    ring
  have hinv : c - r = (c + r)⁻¹ := eq_inv_of_mul_eq_one_left (by linear_combination -hsq)
  obtain ⟨x, hx0, hcx, hrx⟩ : ∃ x, 0 < x ∧ c = (x + x⁻¹) / 2 ∧ r = (x - x⁻¹) / 2 :=
    ⟨c + r, hx, by rw [← hinv]; ring, by rw [← hinv]; ring⟩
  apply Complex.ext
  · simp only [glue, sub_re, inv_re, hN, ← hc]
    simp only [arc, add_re, ofReal_re]
    rw [show arcRadius i = r from rfl, hcx, hrx]
    field_simp
    ring_nf
    field_simp
    ring
  · simp only [glue, sub_im, inv_im, hN, ← hc]
    simp only [arc, add_im, ofReal_im]
    rw [show arcRadius i = r from rfl, hcx, hrx]
    field_simp
    ring_nf
    field_simp
    ring

/-- The derivative of the arc. -/
theorem hasDerivAt_arc (i : Fin n) (s : ℝ) :
    HasDerivAt (arc i) ⟨arcRadius i * (-4 * s / (1 + s ^ 2) ^ 2),
      arcRadius i * (2 * (1 - s ^ 2) / (1 + s ^ 2) ^ 2)⟩ s := by
  have hd : (1 + s ^ 2 : ℝ) ≠ 0 := by positivity
  have hsq := ((hasDerivAt_pow 2 s).const_add (1 : ℝ))
  have h1 := (((hasDerivAt_pow 2 s).const_sub (1 : ℝ)).div hsq hd).const_mul (arcRadius i)
  have h2 := (((hasDerivAt_id s).const_mul (2 : ℝ)).div hsq hd).const_mul (arcRadius i)
  have h := h1.ofReal_comp.add (h2.ofReal_comp.mul_const Complex.I)
  refine (h.congr_of_eventuallyEq (.of_forall fun u => ?_)).congr_deriv ?_
  · simp only [arc, Pi.add_apply, Pi.div_apply, id_eq]
    exact mk_eq_add_mul_I _ _
  · rw [← mk_eq_add_mul_I]
    apply Complex.ext <;> simp only [id_eq, Nat.cast_ofNat] <;> field_simp <;> ring

/-- The arc at an angle is smooth. -/
theorem contDiff_arc_arcParam (i : Fin n) : ContDiff ℝ ∞ fun θ => arc i (arcParam i θ) := by
  have hp : ContDiff ℝ ∞ (arcParam i) := by
    unfold arcParam
    fun_prop
  have hd : ∀ θ, (1 + arcParam i θ ^ 2 : ℝ) ≠ 0 := fun θ => by positivity
  have h1 : ContDiff ℝ ∞ fun θ => arcRadius i * ((1 - arcParam i θ ^ 2) / (1 + arcParam i θ ^ 2)) :=
    contDiff_const.mul ((contDiff_const.sub (hp.pow 2)).div (contDiff_const.add (hp.pow 2)) hd)
  have h2 : ContDiff ℝ ∞ fun θ => arcRadius i * (2 * arcParam i θ / (1 + arcParam i θ ^ 2)) :=
    contDiff_const.mul ((contDiff_const.mul hp).div (contDiff_const.add (hp.pow 2)) hd)
  rw [show (fun θ => arc i (arcParam i θ)) =
      fun θ => ((arcRadius i * ((1 - arcParam i θ ^ 2) / (1 + arcParam i θ ^ 2)) : ℝ) : ℂ) +
        ((arcRadius i * (2 * arcParam i θ / (1 + arcParam i θ ^ 2)) : ℝ) : ℂ) * Complex.I from
    funext fun θ => mk_eq_add_mul_I _ _]
  exact (ofRealCLM.contDiff.comp h1).add ((ofRealCLM.contDiff.comp h2).mul contDiff_const)

/-- The velocity of the arc at an angle. -/
def arcVelocity (i : Fin n) (θ : ℝ) : ℂ :=
  (-(Real.log (mid n i + arcRadius i) / π) * arcParam i θ : ℝ) *
    ⟨arcRadius i * (-4 * arcParam i θ / (1 + arcParam i θ ^ 2) ^ 2),
      arcRadius i * (2 * (1 - arcParam i θ ^ 2) / (1 + arcParam i θ ^ 2) ^ 2)⟩

/-- It is the derivative. -/
theorem hasDerivAt_arc_arcParam (i : Fin n) (θ : ℝ) :
    HasDerivAt (fun φ => arc i (arcParam i φ)) (arcVelocity i θ) θ := by
  have hp : HasDerivAt (arcParam i)
      (-(Real.log (mid n i + arcRadius i) / π) * arcParam i θ) θ := by
    refine ((((hasDerivAt_id θ).div_const π).const_sub 1).const_mul
      (Real.log (mid n i + arcRadius i))).exp.congr_deriv ?_
    simp only [arcParam, id_eq]
    ring
  refine ((hasDerivAt_arc i (arcParam i θ)).scomp θ hp).congr_deriv ?_
  rw [arcVelocity, real_smul]

/-- The arc leaves the left disc outward. -/
theorem re_conj_mul_arcVelocity_pos (i : Fin n) (θ : ℝ) :
    0 < (conj (arc i (arcParam i θ) + mid n i) * arcVelocity i θ).re := by
  have hs := arcParam_pos i θ
  obtain ⟨-, -, hr⟩ := arcRadius_bounds i
  have hc : 0 < mid n i := by linarith [four_le_mid i]
  have e : (conj (arc i (arcParam i θ) + mid n i) * arcVelocity i θ).re =
      4 * mid n i * arcRadius i * (Real.log (mid n i + arcRadius i) / π) * arcParam i θ ^ 2 /
        (1 + arcParam i θ ^ 2) ^ 2 := by
    simp only [arcVelocity, arc, map_add, conj_ofReal, mul_re, add_re, add_im, conj_re, conj_im,
      ofReal_re, ofReal_im, mul_im]
    field_simp
    ring
  rw [e]
  have := log_pos_arc i
  positivity

/-- The velocity does not vanish. -/
theorem arcVelocity_ne_zero (i : Fin n) (θ : ℝ) : arcVelocity i θ ≠ 0 := fun e => by
  have h := re_conj_mul_arcVelocity_pos i θ
  rw [e, mul_zero, zero_re] at h
  exact lt_irrefl _ h

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineModel
