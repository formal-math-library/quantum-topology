/-
Jets of curves in space, trigonometric polynomials, and the conditions on jets at the ends of the
chords of a knot.
-/
import Canon.KnotContact.Conormal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Jets of curves in space

A family of knots is put in general position by adding trigonometric polynomials.  Whether two
parameters are the ends of a chord, and whether it is degenerate, is read from the values and the
first two derivatives of the curve there.  Half the squared distance of the points at two parameters
has the gradient `(⟪d, a'⟫, -⟪d, b'⟫)`, with `d = a - b`, and the determinant of its Hessian is
`(⟪a', a'⟫ + ⟪d, a''⟫) (⟪b', b'⟫ - ⟪d, b''⟫) - ⟪a', b'⟫ ^ 2`.

## Main definitions

* `KnotContact.jet γ s`: the value and two derivatives of a curve.
* `KnotContact.wave c`: the trigonometric polynomials of degree at most eight.
* `KnotContact.chordMap`, `KnotContact.flatMap`, `KnotContact.footMap`: the conditions for a
  degenerate chord, for one whose Hessian has no diagonal and for a degenerate chord to a point.
* `KnotContact.lineMap`, `KnotContact.pointLineMap`: the conditions for three points of a knot, or
  two and a given point, on one line that is normal to the knot.
-/

open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

/-- The value of a curve at a parameter and its first two derivatives. -/
def jet (γ : ℝ → Space) (s : ℝ) : Fin 3 → Space :=
  ![γ s, deriv γ s, deriv (deriv γ) s]

/-- The trigonometric polynomials of degree at most eight with values in space. -/
def wave (c : Fin 9 → Fin 3 → ℂ) (s : ℝ) : Space :=
  WithLp.toLp 2 fun j => (∑ k : Fin 9, c k j * Complex.exp ((k : ℕ) * s * Complex.I)).re

/-- Trigonometric polynomials are smooth in the coefficients and the parameter. -/
theorem contDiff_wave :
    ContDiff ℝ ∞ fun x : (Fin 9 → Fin 3 → ℂ) × ℝ => wave x.1 x.2 := by
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.contDiff.comp
    (contDiff_pi.2 fun j => ?_)
  refine Complex.reCLM.contDiff.comp (f := fun x : (Fin 9 → Fin 3 → ℂ) × ℝ =>
    ∑ k : Fin 9, x.1 k j * Complex.exp ((k : ℕ) * x.2 * Complex.I)) (ContDiff.sum fun k _ => ?_)
  have h1 : ContDiff ℝ ∞ fun x : (Fin 9 → Fin 3 → ℂ) × ℝ => x.1 k j :=
    contDiff_pi.1 (contDiff_pi.1 contDiff_fst k) j
  have h2 : ContDiff ℝ ∞ fun x : (Fin 9 → Fin 3 → ℂ) × ℝ => (x.2 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  exact h1.mul ((contDiff_const.mul h2).mul contDiff_const).cexp

/-- Trigonometric polynomials are additive in the coefficients. -/
theorem wave_add (c d : Fin 9 → Fin 3 → ℂ) (s : ℝ) : wave (c + d) s = wave c s + wave d s := by
  ext j
  simp [wave, add_mul, Finset.sum_add_distrib]

/-- Trigonometric polynomials are homogeneous in the coefficients. -/
theorem wave_smul (r : ℝ) (c : Fin 9 → Fin 3 → ℂ) (s : ℝ) : wave (r • c) s = r • wave c s := by
  ext j
  have h : ∑ k : Fin 9, (r • c) k j * Complex.exp ((k : ℕ) * s * Complex.I) =
      r * ∑ k : Fin 9, c k j * Complex.exp ((k : ℕ) * s * Complex.I) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by simp [mul_assoc]
  exact (congrArg Complex.re h).trans (Complex.re_ofReal_mul _ _)

/-- Trigonometric polynomials have period `2π`. -/
theorem wave_periodic (c : Fin 9 → Fin 3 → ℂ) : Function.Periodic (wave c) (2 * Real.pi) := by
  intro s
  ext j
  simp only [wave]
  refine congrArg Complex.re (Finset.sum_congr rfl fun k _ => congrArg _ ?_)
  have h : ((k : ℕ) : ℂ) * ((s + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
      (k : ℕ) * s * Complex.I + (k : ℕ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_periodic.nat_mul]

/-- The gradient of half the squared distance at two jets, up to sign, and the determinant of its
Hessian. -/
def chordMap (x : (Fin 3 → Space) × (Fin 3 → Space)) : ℝ × ℝ × ℝ :=
  (⟪x.1 0 - x.2 0, x.1 1⟫, ⟪x.1 0 - x.2 0, x.2 1⟫,
    (⟪x.1 1, x.1 1⟫ + ⟪x.1 0 - x.2 0, x.1 2⟫) * (⟪x.2 1, x.2 1⟫ - ⟪x.1 0 - x.2 0, x.2 2⟫) -
      ⟪x.1 1, x.2 1⟫ ^ 2)

/-- The gradient of half the squared distance at two jets, up to sign, and the diagonal of its
Hessian. -/
def flatMap (x : (Fin 3 → Space) × (Fin 3 → Space)) : (ℝ × ℝ) × ℝ × ℝ :=
  ((⟪x.1 0 - x.2 0, x.1 1⟫, ⟪x.1 0 - x.2 0, x.2 1⟫),
    ⟪x.1 1, x.1 1⟫ + ⟪x.1 0 - x.2 0, x.1 2⟫, ⟪x.2 1, x.2 1⟫ - ⟪x.1 0 - x.2 0, x.2 2⟫)

/-- The two derivatives of half the squared distance to a point. -/
def footMap (x : (Fin 3 → Space) × Space) : ℝ × ℝ :=
  (⟪x.1 0 - x.2, x.1 1⟫, ⟪x.1 1, x.1 1⟫ + ⟪x.1 0 - x.2, x.1 2⟫)

/-- Three points, the third given by its position on the line through the first two, and the
products of this line with a vector at each. -/
def lineMap (x : ((Fin 3 → Space) × (Fin 3 → Space)) × ℝ) : Space × (Fin 3 → ℝ) :=
  (x.1.1 2 - x.1.1 0 - x.2 • (x.1.1 1 - x.1.1 0), fun i => ⟪x.1.1 1 - x.1.1 0, x.1.2 i⟫)

/-- A point by its position on the line through two others, and the products of this line with a
vector at each of the two. -/
def pointLineMap (x : ((Fin 2 → Space) × (Fin 2 → Space)) × Space × ℝ) : Space × (Fin 2 → ℝ) :=
  (x.2.1 - x.1.1 0 - x.2.2 • (x.1.1 1 - x.1.1 0), fun i => ⟪x.1.1 1 - x.1.1 0, x.1.2 i⟫)

end KnotContact

end
