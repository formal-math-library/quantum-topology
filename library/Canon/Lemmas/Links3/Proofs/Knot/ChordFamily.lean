/-
The Alexander family of a plane arc and the deformation of a map to its derivative.
-/
import Canon.Lemmas.Knot.ArcStraighten
import Canon.Published3.Analysis.DeformToDerivative

/-!
# The Alexander family of an arc

The proofs straighten a plane arc `α` by its Alexander family, the initial pieces `α [0, s]` carried
by similarities of the plane that put their end points at the end points of `α`. The official
notion is the deformation of a map to its derivative, which scales the initial pieces by `1 / s`.
The Alexander family is this deformation, followed at each time by the similarity that puts the end
points at those of `α`.

## Main results

* `Published3.Links.chordFamily_eq`.
-/

open scoped ContDiff

namespace Published3.Links

/-- **The Alexander family of a smooth arc is its deformation to the derivative**, with the end
points put back at those of the arc by a similarity of the plane. -/
theorem chordFamily_eq {α : ℝ → ℂ} (hα : ContDiff ℝ ∞ α) (s t : ℝ) :
    Knot.chordFamily α s t = α 0 + (α 1 - α 0) *
      ((deformToDerivative α s t - deformToDerivative α s 0) /
        (deformToDerivative α s 1 - deformToDerivative α s 0)) := by
  rcases eq_or_ne s 0 with rfl | hs
  · have h : ∀ x : ℝ, fderiv ℝ α 0 x = x * deriv α 0 := fun x => by
      rw [← Complex.real_smul, ← fderiv_apply_one_eq_deriv, ← map_smul, smul_eq_mul, mul_one]
    simp [deformToDerivative, Knot.chordFamily, Knot.meanVelocity_zero, h]
  · rw [Knot.chordFamily_of_ne hα hs]
    have hs' : (s : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.2 hs)
    simp [deformToDerivative, hs, mul_div_mul_left _ _ hs']

end Published3.Links
