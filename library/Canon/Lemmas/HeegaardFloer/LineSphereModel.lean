/-
The model of a sphere spliced into the strip in complex dimension one.
-/
import Canon.HeegaardFloer.Holomorphic.StripOperator

/-!
# A sphere spliced in on the line

With the standard complex structure of `ℂ`, multiplication by `s + i t - 1/2` carries the operator
of the constant map to that of the constant map in a frame twisted at the middle of the strip.

## Main definitions

* `HeegaardFloer.LineSphereModel.plainRep`, `HeegaardFloer.LineSphereModel.twistedRep`: the two
  representatives.
* `HeegaardFloer.LineSphereModel.twist`: the map between them.
-/

namespace HeegaardFloer.LineSphereModel

open scoped Manifold ContDiff
open Set

noncomputable section

/-- The standard complex structure of the line. -/
def lineStructure : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ) :=
  fun _ _ => (Complex.I • ContinuousLinearMap.id ℝ (Fin 1 → ℂ) :
    (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ))

/-- The point at the middle of the strip. -/
def middle : ℝ × ℝ := (1 / 2, 0)

/-- The function `s + i t - 1/2`. -/
def zeroFunction (q : ℝ × ℝ) : ℂ := q.1 + q.2 * Complex.I - 1 / 2

/-- The constant map with the standard frame. -/
def plainRep : StripRep 1 (Fin 1 → ℂ) :=
  (fun _ => 0, fun _ => ContinuousLinearMap.id ℝ _, fun _ => ContinuousLinearMap.id ℝ _, 0)

open Classical in
/-- The constant map with the frame twisted at the middle. -/
def twistedRep : StripRep 1 (Fin 1 → ℂ) :=
  (fun _ => 0,
    fun q => (if q = middle then (1 : ℂ) else (zeroFunction q)⁻¹) • ContinuousLinearMap.id ℝ _,
    fun q => (if q = middle then (1 : ℂ) else zeroFunction q) • ContinuousLinearMap.id ℝ _, 0)

/-- The map between the two. -/
def twist (q : ℝ × ℝ) : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
  zeroFunction q • ContinuousLinearMap.id ℝ _

theorem zeroFunction_eq_zero_iff (q : ℝ × ℝ) : zeroFunction q = 0 ↔ q = middle := by
  obtain ⟨s, t⟩ := q
  simp [zeroFunction, middle, Complex.ext_iff, sub_eq_zero]

theorem twistedRep_complexStructure (q : ℝ × ℝ) (w : Fin 1 → ℂ) :
    twistedRep.coframe q (lineStructure q.1 (twistedRep.map q) (twistedRep.frame q w)) =
      Complex.I • w := by
  classical
  show (if q = middle then (1 : ℂ) else zeroFunction q) •
    (Complex.I • ((if q = middle then (1 : ℂ) else (zeroFunction q)⁻¹) • w)) = Complex.I • w
  split_ifs with h
  · simp
  · rw [smul_smul, smul_smul, mul_right_comm,
      mul_inv_cancel₀ (mt (zeroFunction_eq_zero_iff q).1 h), one_mul]

end

end HeegaardFloer.LineSphereModel
