/-
Sections of the line bundle of degree one on the two-sphere read in the spinors of space.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# The line of spinors of a point of the sphere

A unit vector `y` of space has the line of the spinors that `pauli y` fixes, and `(1 + pauli y) / 2`
is the projection onto it.  The projections of two fixed spinors `a` and `b` are sections of this
line, and `lineForm y a b` is their Hermitian product.  As the line has dimension one these
products multiply like a cocycle, and their logarithmic derivative has as imaginary part the
difference of the rates at which the two sections turn.

## Main results

* `GaugeAnalysis.SphereMarking.lineForm_mul`: the line has dimension one.
* `GaugeAnalysis.SphereMarking.im_conj_mul_derivative`: the rates of turning.
* `GaugeAnalysis.SphereMarking.lineForm_spinorAt_pos`: the section of `p` vanishes only opposite `p`.
-/

noncomputable section

namespace GaugeAnalysis.SphereMarking

open scoped ComplexConjugate
open Complex (I)

/-- Space. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The Clifford action of a vector of space on spinors. -/
def pauli (v : Space) (b : ℂ × ℂ) : ℂ × ℂ :=
  ((v 0 : ℂ) * b.1 + ((v 1 : ℂ) - I * (v 2 : ℂ)) * b.2,
    ((v 1 : ℂ) + I * (v 2 : ℂ)) * b.1 - (v 0 : ℂ) * b.2)

/-- The Hermitian product of spinors. -/
def spinorInner (a b : ℂ × ℂ) : ℂ := conj a.1 * b.1 + conj a.2 * b.2

/-- The product of the projections of two spinors to the line of `y`. -/
def lineForm (y : Space) (a b : ℂ × ℂ) : ℂ :=
  (spinorInner a b + spinorInner a (pauli y b)) / 2

/-- The product of the section of `a` with its derivative along `v`. -/
def turning (y v : Space) (a : ℂ × ℂ) : ℂ := lineForm y a (pauli v a) / 2

/-- The product is Hermitian. -/
theorem conj_lineForm (y : Space) (a b : ℂ × ℂ) : conj (lineForm y a b) = lineForm y b a := by
  simp [lineForm, spinorInner, pauli, map_ofNat]
  ring

/-- The line has dimension one. -/
theorem lineForm_mul {y : Space} (hy : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1) (a b c d : ℂ × ℂ) :
    lineForm y a b * lineForm y c d = lineForm y a d * lineForm y c b := by
  have hy' : (y 0 : ℂ) ^ 2 + (y 1 : ℂ) ^ 2 + (y 2 : ℂ) ^ 2 = 1 := by
    simpa using congrArg Complex.ofReal hy
  simp only [lineForm, spinorInner, pauli]
  linear_combination (-(1 / 4 : ℂ) * (conj a.1 * conj c.2 - conj a.2 * conj c.1) *
      (b.1 * d.2 - b.2 * d.1)) * hy' +
    ((1 / 4 : ℂ) * (y 2 : ℂ) ^ 2 * (conj a.1 * conj c.2 - conj a.2 * conj c.1) *
      (b.1 * d.2 - b.2 * d.1)) * Complex.I_sq

/-- A tangent vector exchanges the line and its orthogonal line. -/
theorem spinorInner_tangent {y v : Space} (hv : y 0 * v 0 + y 1 * v 1 + y 2 * v 2 = 0)
    (a b : ℂ × ℂ) : spinorInner a (pauli v b) / 2 =
      lineForm y a (pauli v b) / 2 + conj (lineForm y b (pauli v a) / 2) := by
  have hv' : (y 0 : ℂ) * (v 0 : ℂ) + (y 1 : ℂ) * (v 1 : ℂ) + (y 2 : ℂ) * (v 2 : ℂ) = 0 := by
    simpa using congrArg Complex.ofReal hv
  simp [lineForm, spinorInner, pauli, map_ofNat]
  linear_combination (-(1 / 2 : ℂ) * (conj a.1 * b.1 + conj a.2 * b.2)) * hv' +
    ((1 / 2 : ℂ) * (y 2 : ℂ) * (v 2 : ℂ) * (conj a.1 * b.1 + conj a.2 * b.2)) * Complex.I_sq

/-- The product of a section with itself is real. -/
theorem lineForm_self (y : Space) (a : ℂ × ℂ) :
    lineForm y a a = ((lineForm y a a).re : ℂ) :=
  (Complex.conj_eq_iff_re.1 (conj_lineForm y a a)).symm

/-- The squared size of the product of two sections. -/
theorem normSq_lineForm {y : Space} (hy : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1) (a b : ℂ × ℂ) :
    Complex.normSq (lineForm y a b) = (lineForm y a a).re * (lineForm y b b).re := by
  have h : lineForm y b a * lineForm y a b = lineForm y b b * lineForm y a a :=
    lineForm_mul hy b a a b
  rw [← conj_lineForm y a b, mul_comm, Complex.mul_conj, lineForm_self y a, lineForm_self y b,
    ← Complex.ofReal_mul, Complex.ofReal_inj] at h
  linarith

/-- **The rates of turning.** The product of two sections turns at the difference of their
rates. -/
theorem im_conj_mul_derivative {y v : Space} (hy : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1)
    (hv : y 0 * v 0 + y 1 * v 1 + y 2 * v 2 = 0) (a b : ℂ × ℂ) :
    (conj (lineForm y a b) * (spinorInner a (pauli v b) / 2)).im =
      (lineForm y a a).re * (turning y v b).im - (lineForm y b b).re * (turning y v a).im := by
  have h1 : lineForm y b a * lineForm y a (pauli v b) =
      lineForm y b (pauli v b) * lineForm y a a := lineForm_mul hy b a a _
  have h2 : lineForm y b a * lineForm y (pauli v a) b =
      lineForm y b b * lineForm y (pauli v a) a := lineForm_mul hy b a _ b
  have e : conj (lineForm y a b) * (spinorInner a (pauli v b) / 2) =
      turning y v b * ((lineForm y a a).re : ℂ) +
        ((lineForm y b b).re : ℂ) * conj (turning y v a) := by
    rw [spinorInner_tangent hv, ← lineForm_self, ← lineForm_self, turning, turning, map_div₀,
      map_div₀, conj_lineForm, conj_lineForm, conj_lineForm, map_ofNat]
    linear_combination h1 / 2 + h2 / 2
  rw [e]
  simp
  ring

/-- The spinor of a point of the sphere. -/
def spinorAt (p : Space) : ℂ × ℂ :=
  if 1 + p 0 = 0 then (0, 1) else (((1 + p 0 : ℝ) : ℂ), (p 1 : ℂ) + I * (p 2 : ℂ))

/-- **The section of a point vanishes only at the opposite point.** -/
theorem lineForm_spinorAt_pos {y p : Space} (hy : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1)
    (hp : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1) (hne : y ≠ -p) :
    0 < (lineForm y (spinorAt p) (spinorAt p)).re := by
  have h1 : 0 < 1 + (y 0 * p 0 + y 1 * p 1 + y 2 * p 2) := by
    have hs : 2 * (1 + (y 0 * p 0 + y 1 * p 1 + y 2 * p 2)) =
        (y 0 + p 0) ^ 2 + (y 1 + p 1) ^ 2 + (y 2 + p 2) ^ 2 := by nlinarith
    by_contra hle
    have h0 : (y 0 + p 0) ^ 2 + (y 1 + p 1) ^ 2 + (y 2 + p 2) ^ 2 ≤ 0 := by linarith
    refine hne (PiLp.ext fun k => ?_)
    fin_cases k <;> simp <;> nlinarith [sq_nonneg (y 0 + p 0), sq_nonneg (y 1 + p 1),
      sq_nonneg (y 2 + p 2)]
  unfold spinorAt
  split_ifs with h
  · have h12 : p 1 = 0 ∧ p 2 = 0 := by
      constructor <;> nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
    have e : 1 + (y 0 * p 0 + y 1 * p 1 + y 2 * p 2) = 1 - y 0 := by
      rw [h12.1, h12.2]
      linear_combination (y 0) * h
    simp [lineForm, spinorInner, pauli]
    linarith
  · have hk : 0 < 1 + p 0 := lt_of_le_of_ne (by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)])
      (Ne.symm h)
    simp [lineForm, spinorInner, pauli]
    have e : y 0 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) = y 0 * 1 := by rw [hp]
    nlinarith [mul_pos hk h1]

end GaugeAnalysis.SphereMarking

end
