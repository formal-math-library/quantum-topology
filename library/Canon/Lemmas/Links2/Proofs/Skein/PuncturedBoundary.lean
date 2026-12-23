import Canon.Lemmas.Links2.Proofs.Skein.PuncturedThreaded
import Canon.Published2.PuncturedTorus.BoundaryCurve

/-!
# The boundary curve of the once-punctured torus

The half turn that identifies the two once-punctured tori takes the loop
`Canon.Skein.Torus.boundaryLoop` around the puncture to the official boundary curve. So the classes
of the two curves in the skein algebras correspond.
-/

open Real Set

namespace Published2.Links.TorusCurves

open Canon.Skein.Torus (boundaryLoop puncturedOrientation)

/-- **The loop around the puncture** goes to the official boundary curve. -/
theorem image_boundaryLoop :
    halfTurn '' boundaryLoop.range = Published2.PuncturedTorus.boundaryCurve := by
  have h1 (t : ℝ) : (halfTurn (boundaryLoop t) : Circle × Circle) =
      (Circle.exp (Circle.exp (2 * π * t) : ℂ).re, Circle.exp (Circle.exp (2 * π * t) : ℂ).im) := by
    have h2 (r : ℝ) : Circle.exp π * Circle.exp (π + r) = Circle.exp r := by
      rw [← Circle.exp_add, ← add_assoc, ← two_mul, Circle.exp_add, Circle.exp_two_pi, one_mul]
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, ← h2 (cos _),
      ← h2 (sin _)]
    rfl
  ext y
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨_, h1 t⟩
  · rintro ⟨z, hz⟩
    refine ⟨_, ⟨(z : ℂ).arg / (2 * π), rfl⟩, Subtype.ext ((h1 _).trans (Eq.trans ?_ hz.symm))⟩
    rw [mul_div_cancel₀ _ two_pi_pos.ne', Circle.exp_arg]

/-- The class of the loop around the puncture goes to the official class of the boundary curve. -/
theorem puncturedSkeinEquiv_boundaryLoop {R : Type*} [CommRing R] (A : Rˣ) :
    puncturedSkeinEquiv A (Canon.SkeinAlgebra.mk puncturedOrientation R A boundaryLoop.flatLift) =
      Skein.curveClass (Surface.torusOrientation.restrictOpens Surface.puncturedTorus) R A
        Published2.PuncturedTorus.boundaryCurve := by
  rw [puncturedSkeinEquiv_curve, image_boundaryLoop]

end Published2.Links.TorusCurves
