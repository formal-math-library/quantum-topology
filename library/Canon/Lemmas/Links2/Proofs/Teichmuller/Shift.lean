/-
The infinitesimal twist along a family of axes, in the proofs and officially.
-/
import Canon.Lemmas.Teichmuller.Penner.WPHyperbolic
import Canon.Lemmas.Teichmuller.Penner.WPShift
import Canon.Published2.Earthquake.TwistCocycle

/-!
# The infinitesimal twist along a family of axes

The proof of Wolpert's formula for the symplectic form twists the cusps of a surface against each
other along the axes of hyperbolic matrices, `Teichmuller.Penner.shift`.  This is the official
infinitesimal twist between points of the upper half-plane on the same sides of the axes.

## Main results

* `Published2.Links.Teichmuller.axisMat_eq_generator`: the generators of the translations.
* `Published2.Links.Teichmuller.shift_eq_twistCocycle`: the twists.
-/

open Published2.Earthquake
open scoped UpperHalfPlane MatrixGroups

noncomputable section

namespace Published2.Links.Teichmuller

/-- **The generators agree.**  For every matrix `A` of positive trace the generator of the
translations along its axis in the proofs is the official one, and for every matrix of negative
trace it is the opposite one, because the proofs do not distinguish `A` and `-A`. -/
theorem axisMat_eq_generator (A : SL(2, ℝ)) : _root_.Teichmuller.Penner.axisMat A =
    (SignType.sign (A 0 0 + A 1 1) : ℝ) • generator A := by
  have hd : (A : Matrix (Fin 2) (Fin 2) ℝ).discr = (A 0 0 + A 1 1) ^ 2 - 4 := by
    rw [Matrix.discr_fin_two, Matrix.SpecialLinearGroup.det_coe, Matrix.trace_fin_two, mul_one]
  have hs : (A 0 0 + A 1 1) / |A 0 0 + A 1 1| = (SignType.sign (A 0 0 + A 1 1) : ℝ) := by
    rcases lt_trichotomy (A 0 0 + A 1 1) 0 with h | h | h
    · rw [abs_of_neg h, sign_neg h, div_neg, div_self h.ne, SignType.coe_neg_one]
    · rw [h, abs_zero, div_zero, sign_zero, SignType.coe_zero]
    · rw [abs_of_pos h, sign_pos h, div_self h.ne', SignType.coe_one]
  rw [_root_.Teichmuller.Penner.axisMat, hs, generator, hd, mul_inv, div_eq_mul_inv, mul_smul,
    mul_comm (2 : ℝ)⁻¹, mul_smul, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  congr 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The number whose sign is the side of the axis of `A` on which a point lies: it is positive on
the left. -/
def sideNumber (A : SL(2, ℝ)) (z : ℍ) : ℝ :=
  A 1 0 * Complex.normSq z + (A 1 1 - A 0 0) * z.re - A 0 1

/-- **The infinitesimal twists agree.**  Take any family of hyperbolic matrices, two points `x` and
`y` of any set, for which it is known on which side of each axis they lie, and two points `z` and
`w` of the upper half-plane on the same sides as `x` and `y`.  The twist of the proofs from `x` to
`y` is the official one from `w` to `z`. -/
theorem shift_eq_twistCocycle {P X : Type*} (A : P → SL(2, ℝ)) (left : P → X → Prop) {x y : X}
    {z w : ℍ} (hz : ∀ k, sideNumber (A k) z ≠ 0) (hw : ∀ k, sideNumber (A k) w ≠ 0)
    (hx : ∀ k, left k x ↔ 0 < sideNumber (A k) z) (hy : ∀ k, left k y ↔ 0 < sideNumber (A k) w) :
    _root_.Teichmuller.Penner.shift (fun k => generator (A k)) left x y = twistCocycle A w z := by
  refine finsum_congr fun k => congrArg (· • generator (A k)) ?_
  have h {r : ℝ} {p : Prop} [Decidable p] (hr : r ≠ 0) (hp : p ↔ 0 < r) :
      ((SignType.sign r : SignType) : ℝ) = 2 * (if p then 1 else 0) - 1 := by
    rcases hr.lt_or_gt with h | h
    · rw [sign_neg h, if_neg (fun h' => (hp.1 h').not_gt h)]
      norm_num
    · rw [sign_pos h, if_pos (hp.2 h)]
      norm_num
  classical
  change _ = (((SignType.sign (sideNumber (A k) w) : SignType) : ℝ) -
    (SignType.sign (sideNumber (A k) z) : SignType)) / 2
  rw [h (hw k) (hy k), h (hz k) (hx k), _root_.Teichmuller.Penner.crossSign]
  ring

end Published2.Links.Teichmuller
