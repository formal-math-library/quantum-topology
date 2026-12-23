/-
The turns of a transverse vector on a cap about an extremum are the opposite of the turning.
-/
import Canon.Lemmas.Topology.PoleDegree
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Determinant

/-!
# Caps about extrema

A small sphere about an extremum, less a disc about a pole, is read in the plane through
`ζ ↦ (|ζ|² - 1, 2 ζ)`.  A field which is linear with positive determinant in these coordinates
has the spinor `(ζ̄, 1)` up to a homotopy, and the velocity of a loop of the cap has the
conjugate of the velocity in the plane as its normal coordinate, up to a positive factor and a
sign.  So the number of turns of the normal coordinate is the opposite of the turning of the
loop, for every lift of the field to spinors.

## Main results

* `FloerAnalysis.SpinClass.triple`, `FloerAnalysis.SpinClass.triple_map`: the determinant of
  three vectors.
-/

open Set Metric Function PoleDegree ComplexConjugate
open scoped Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

namespace SpinClass

/-- The plane as the cone over the unit sphere less its positive pole. -/
def planePoint (ζ : ℂ) : ℝ × ℂ := (Complex.normSq ζ - 1, 2 * ζ)

/-- The point of the plane of a vector off the positive ray. -/
def toPlane (y : ℝ × ℂ) : ℂ := y.2 / ((len y - y.1 : ℝ) : ℂ)

/-- The scale of a vector off the positive ray. -/
def planeScale (y : ℝ × ℂ) : ℝ := (len y - y.1) / 2

/-- Off the positive ray the scale is positive. -/
theorem planeScale_pos {y : ℝ × ℂ} (h : y.2 ≠ 0 ∨ y.1 < 0) : 0 < planeScale y := by
  have h1 := len_sq y
  have h2 : 0 ≤ len y := Real.sqrt_nonneg _
  rw [planeScale]
  rcases h with h | h
  · have := norm_pos_iff.2 h
    nlinarith
  · linarith

/-- A vector off the positive ray is a multiple of its point of the plane. -/
theorem smul_planePoint {y : ℝ × ℂ} (h : y.2 ≠ 0 ∨ y.1 < 0) :
    planeScale y • planePoint (toPlane y) = y := by
  have hp := planeScale_pos h
  rw [planeScale] at hp
  have hd : len y - y.1 ≠ 0 := by linarith
  have h1 := len_sq y
  rw [← Complex.normSq_eq_norm_sq] at h1
  refine Prod.ext ?_ ?_
  · simp only [planeScale, planePoint, toPlane, Prod.smul_fst, smul_eq_mul, map_div₀,
      Complex.normSq_ofReal]
    field_simp
    nlinarith
  · have hd' : ((len y - y.1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd
    simp only [planeScale, planePoint, toPlane, Prod.smul_snd, Complex.real_smul]
    rw [Complex.ofReal_div]
    field_simp
    push_cast
    ring

/-- `planePoint` is continuous. -/
theorem continuous_planePoint : Continuous planePoint := by
  unfold planePoint
  fun_prop

/-- `planePoint` has no zero. -/
theorem planePoint_ne_zero (ζ : ℂ) : planePoint ζ ≠ 0 := fun h => by
  have h1 : Complex.normSq ζ - 1 = 0 := congrArg Prod.fst h
  have h2 : 2 * ζ = 0 := congrArg Prod.snd h
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at h2
  simp [h2] at h1

/-- The determinant of three vectors. -/
def triple (u v w : ℝ × ℂ) : ℝ :=
  u.1 * (conj v.2 * w.2).im + v.1 * (conj w.2 * u.2).im + w.1 * (conj u.2 * v.2).im

/-- The standard basis of `ℝ × ℂ`. -/
def stdBasis : Module.Basis (Fin 3) ℝ (ℝ × ℂ) :=
  ((Module.Basis.singleton (Fin 1) ℝ).prod Complex.basisOneI).reindex finSumFinEquiv

/-- The coordinates of the standard basis. -/
theorem stdBasis_repr (u : ℝ × ℂ) :
    stdBasis.repr u 0 = u.1 ∧ stdBasis.repr u 1 = u.2.re ∧ stdBasis.repr u 2 = u.2.im := by
  have e0 : finSumFinEquiv.symm (0 : Fin (1 + 2)) = Sum.inl 0 := rfl
  have e1 : finSumFinEquiv.symm (1 : Fin (1 + 2)) = Sum.inr 0 := rfl
  have e2 : finSumFinEquiv.symm (2 : Fin (1 + 2)) = Sum.inr 1 := rfl
  simp only [stdBasis, Module.Basis.repr_reindex_apply]
  rw [e0, e1, e2]
  simp

/-- The determinant is that of the standard basis. -/
theorem det_stdBasis (u v w : ℝ × ℂ) : stdBasis.det ![u, v, w] = triple u v w := by
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  simp [Module.Basis.toMatrix_apply, stdBasis_repr, triple]
  ring

/-- A linear map multiplies the determinant by its own. -/
theorem triple_map (f : (ℝ × ℂ) →ₗ[ℝ] ℝ × ℂ) (u v w : ℝ × ℂ) :
    triple (f u) (f v) (f w) = LinearMap.det f * triple u v w := by
  rw [← det_stdBasis, ← det_stdBasis, ← Module.Basis.det_comp]
  congr 1
  funext i
  fin_cases i <;> rfl

end SpinClass

end FurtherProofs.RationalSurgery.FloerAnalysis
