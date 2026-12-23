import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Shapes.Regular
import Canon.Published2.FigureEightShapes

/-!
# The regular shapes of the figure-eight knot complement

In the proofs the complete structure of the figure-eight knot complement is given by Riley's
parameters: the eigenvalue `1` of the meridians and the number `-ω`, where `ω` is a primitive third
root of unity.  The shapes computed from them are those of the official complete structure, two
regular ideal tetrahedra.

## Main results

* `Published2.Links.FigureEight.shapes_eq_regular_iff`
-/

open Complex
open Canon.UpperHalfSpace3.FigureEight (Parameters)

namespace Published2.Links.FigureEight

/-- The shape parameter of the regular ideal tetrahedron. -/
theorem shape_regular (t : Fin 2) (i : Fin 3) :
    FigureEightShapes.regular.shape t i = 1 + Canon.EisensteinInt.omegaComplex := by
  have h : (Real.pi / 3 * I : ℂ) = (Real.pi / 3 : ℝ) * I := by push_cast; rfl
  change exp (Real.pi / 3 * I) = _
  rw [h, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext <;> simp [Canon.EisensteinInt.omegaComplex]
  norm_num

/-- **The parameters of the complete structure**: the two shapes computed from Riley's parameters
are those of the official complete structure exactly for the parameters of the proofs and for the
ones with the opposite eigenvalue. -/
theorem shapes_eq_regular_iff (P : Parameters) :
    (P.firstShape = FigureEightShapes.regular.shape 0 0 ∧
      P.secondShape = FigureEightShapes.regular.shape 1 0) ↔
        P = Parameters.regular ∨
          P = ⟨-Parameters.regular.eigen, Parameters.regular.root⟩ := by
  have hw := Canon.EisensteinInt.omegaComplex_mul_self
  have h0 : Canon.EisensteinInt.omegaComplex ≠ 0 := fun h => by simp [h] at hw
  obtain ⟨m, u⟩ := P
  simp only [shape_regular, Parameters.firstShape, Parameters.secondShape, Parameters.regular,
    Parameters.mk.injEq]
  generalize Canon.EisensteinInt.omegaComplex = w at hw h0 ⊢
  constructor
  · rintro ⟨h1, h2⟩
    rw [h2, div_eq_iff (by simpa using h0)] at h1
    have hm : m * m = 1 := by linear_combination h1 - hw
    have hu : u = -w := by linear_combination -h2 - hm
    exact (mul_self_eq_one_iff.1 hm).imp (⟨·, hu⟩) (⟨·, hu⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    all_goals
      have h1 : (2 - (1 : ℂ) - -w) = 1 + w := by ring
      simp only [one_pow, neg_sq, h1, and_true]
      rw [div_eq_iff (by simpa using h0)]
      linear_combination hw

end Published2.Links.FigureEight
