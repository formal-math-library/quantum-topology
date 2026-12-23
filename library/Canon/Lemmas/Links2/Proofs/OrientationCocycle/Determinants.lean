/-
The orientation cocycle of the real projective line: the two forms agree.
-/
import Canon.Lemmas.Links2.OrientationCocycle
import Canon.Lemmas.Montesinos.Orientation.Cochain

/-!
# The orientation of three points of the real projective line

The cyclic orientation `FibredBoundary.orientation` of the proofs, a sign of determinants for the
lines in `ℝ × ℝ`, is the official orientation cocycle `Published2.orientationCocycle`, for any three
points.

* `Published2.Links.OrientationCocycle.line`: a line in `ℝ × ℝ` as a line in `ℝ²`.
* `Published2.Links.OrientationCocycle.orientation_eq`: the two orientations agree.
-/

open scoped LinearAlgebra.Projectivization

noncomputable section

namespace Published2.Links.OrientationCocycle

/-- A line in `ℝ × ℝ` as a line in the space of families of two real numbers. -/
def line : ℙ ℝ (ℝ × ℝ) → ℙ ℝ (Fin 2 → ℝ) :=
  Projectivization.map (LinearEquiv.finTwoArrow ℝ ℝ).symm.toLinearMap (LinearEquiv.injective _)

/-- Every line in the space of families is exactly one line in `ℝ × ℝ`. -/
theorem line_bijective : Function.Bijective line := by
  refine ⟨Projectivization.map_injective _ _, fun x => ?_⟩
  induction x using Projectivization.ind with
  | h v hv =>
    refine ⟨Projectivization.mk ℝ (LinearEquiv.finTwoArrow ℝ ℝ v)
      ((LinearEquiv.map_ne_zero_iff _).2 hv), ?_⟩
    rw [line, Projectivization.map_mk]
    congr 1
    exact (LinearEquiv.finTwoArrow ℝ ℝ).symm_apply_apply v

/-- **The two orientations of three points of the real projective line agree.** -/
theorem orientation_eq (x y z : FibredBoundary.Line) :
    FibredBoundary.orientation x y z = orientationCocycle (line x) (line y) (line z) := by
  have h : ∀ x : FibredBoundary.Line, line x =
      Projectivization.mk ℝ ((LinearEquiv.finTwoArrow ℝ ℝ).symm x.rep)
        ((LinearEquiv.map_ne_zero_iff _).2 x.rep_nonzero) :=
    fun x => (congrArg line x.mk_rep.symm).trans (Projectivization.map_mk _ _ _ _)
  rw [h, h, h, orientationCocycle_mk]
  exact (SignType.intCast_cast _).symm

end Published2.Links.OrientationCocycle
