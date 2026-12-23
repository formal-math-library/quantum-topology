import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Tactic

/-!
# Charts of `S¹ × S²` adapted to the unknot of `S³`

The 3-sphere is the unit sphere of `ℝ⁴`, the unknot is the great circle `x₂ = x₃ = 0`, and
`ρ = √(x₂² + x₃²)`.

* `FurtherProofs.DInvariant.Surgery.Unknot.tubeFun`: the radial tube `(z, w) ↦ (z, w)/√(1 + |w|²)`
  of the great circle.

Together these exhibit `S¹ × S²` as the result of removing the great circle from `S³` and gluing in
a solid torus whose meridian discs are bounded by the parallels of the radial tube.
-/

open Metric

noncomputable section

namespace FurtherProofs.DInvariant.Surgery.Unknot

/-- The squared norm of a vector of `ℝ⁴` is the sum of the squares of its four coordinates. -/
lemma norm_sq_eq4 (x : EuclideanSpace ℝ (Fin 4)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_four]

/-- The squared norm of a vector of `ℝ³` is the sum of the squares of its three coordinates. -/
lemma norm_sq_eq3 (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_three]

/-- A vector of `ℝ⁴` lies on the unit sphere exactly when its coordinates have squares adding up to one. -/
lemma mem_sphere4 (x : EuclideanSpace ℝ (Fin 4)) :
    x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↔ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, ← norm_sq_eq4]
  constructor
  · intro h; rw [h]; norm_num
  · intro h
    have h0 : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith [h, h0]

/-- A vector of `ℝ³` lies on the unit sphere exactly when its coordinates have squares adding up to one. -/
lemma mem_sphere3 (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, ← norm_sq_eq3]
  constructor
  · intro h; rw [h]; norm_num
  · intro h
    have h0 : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith [h, h0]

/-- The squared norm of a complex number in real and imaginary parts. -/
lemma norm_sq_complex (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-- A complex number lies on the unit circle exactly when the squares of its real and imaginary parts add up to one. -/
lemma mem_circle_iff (z : ℂ) : z ∈ Submonoid.unitSphere ℂ ↔ z.re ^ 2 + z.im ^ 2 = 1 := by
  change z ∈ sphere (0 : ℂ) 1 ↔ _
  rw [mem_sphere_zero_iff_norm, ← norm_sq_complex]
  constructor
  · intro h; rw [h]; norm_num
  · intro h
    have h0 : 0 ≤ ‖z‖ := norm_nonneg z
    nlinarith [h, h0]

/-- The real and imaginary parts of a point of the circle have squares adding up to one. -/
lemma circle_sq (v : Circle) : (v : ℂ).re ^ 2 + (v : ℂ).im ^ 2 = 1 :=
  (mem_circle_iff _).1 v.2

/-- The coordinates of a point of the 3-sphere have squares adding up to one. -/
lemma sphere4_sq (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 + x.1 3 ^ 2 = 1 := (mem_sphere4 _).1 x.2

/-- The radius `ρ = √(x₂² + x₃²)` of the last two coordinates. -/
def rad (x : EuclideanSpace ℝ (Fin 4)) : ℝ := Real.sqrt (x 2 ^ 2 + x 3 ^ 2)

/-- The square of the radius `ρ` is `x₂² + x₃²`. -/
lemma rad_sq (x : EuclideanSpace ℝ (Fin 4)) : rad x ^ 2 = x 2 ^ 2 + x 3 ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The radius `ρ` is positive off the plane `x₂ = x₃ = 0`. -/
lemma rad_pos {x : EuclideanSpace ℝ (Fin 4)} (h : 0 < x 2 ^ 2 + x 3 ^ 2) : 0 < rad x :=
  Real.sqrt_pos.2 h

/-- The complement of the great circle `x₂ = x₃ = 0` in the 3-sphere. -/
@[reducible]
def Compl : Type := {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 // 0 < x.1 2 ^ 2 + x.1 3 ^ 2}

/-- `S¹ × S²` minus the circle `S¹ × {north pole}`. -/
@[reducible] def TargetN : Type :=
  {q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 // q.2.1 2 < 1}

/-- The chart of the unknot complement: `x ↦ ((x₂ + i x₃)/ρ, (2x₀ρ, 2x₁ρ, 1 - 2ρ²))`. -/
def complFun (x : Compl) : TargetN :=
  ⟨(⟨⟨x.1.1 2 / rad x.1.1, x.1.1 3 / rad x.1.1⟩, by
      rw [mem_circle_iff]
      have h := rad_pos x.2
      have h2 := rad_sq x.1.1
      field_simp
      linarith⟩,
    ⟨!₂[2 * x.1.1 0 * rad x.1.1, 2 * x.1.1 1 * rad x.1.1, 1 - 2 * rad x.1.1 ^ 2], by
      rw [mem_sphere3]
      have h2 := rad_sq x.1.1
      have h4 := sphere4_sq x.1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith⟩), by
    have h := rad_pos x.2
    simp only [Matrix.cons_val]
    nlinarith⟩

/-- `|c|²` written in real and imaginary parts. -/
def nsq (c : ℂ) : ℝ := c.re ^ 2 + c.im ^ 2

/-- The number `|c|²` is nonnegative. -/
lemma nsq_nonneg (c : ℂ) : 0 ≤ nsq c := by unfold nsq; positivity

/-! ### The two charts cover `S¹ × S²` -/

/-! ### The radial tube of the great circle and the gluing -/

/-- `√(1 + |w|²)`. -/
def hyp (w : ℂ) : ℝ := Real.sqrt (1 + nsq w)

/-- The square of `√(1 + |w|²)`. -/
lemma hyp_sq (w : ℂ) : hyp w ^ 2 = 1 + nsq w :=
  Real.sq_sqrt (by have := nsq_nonneg w; positivity)

/-- The number `√(1 + |w|²)` is positive. -/
lemma hyp_pos (w : ℂ) : 0 < hyp w :=
  Real.sqrt_pos.2 (by have := nsq_nonneg w; positivity)

/-- The radial tube of the great circle `x₂ = x₃ = 0` of `S³`:
`(z, w) ↦ (z, w)/√(1 + |w|²)`. -/
def tubeFun (z : Circle) (w : ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨!₂[(z : ℂ).re / hyp w, (z : ℂ).im / hyp w, w.re / hyp w, w.im / hyp w], by
    rw [mem_sphere4]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h := hyp_pos w
    have h2 := hyp_sq w
    have h4 := circle_sq z
    have : ((z : ℂ).re / hyp w) ^ 2 + ((z : ℂ).im / hyp w) ^ 2 + (w.re / hyp w) ^ 2
        + (w.im / hyp w) ^ 2 = (((z : ℂ).re ^ 2 + (z : ℂ).im ^ 2) + nsq w) / hyp w ^ 2 := by
      unfold nsq; field_simp; ring
    rw [this, h4, h2]
    exact div_self (by have := nsq_nonneg w; positivity)⟩

/-- The squared radius of the point `(z, w)/√(1 + |w|²)` of the tube is `|w|²/(1 + |w|²)`. -/
lemma tubeFun_radSq (z : Circle) (w : ℂ) :
    (tubeFun z w).1 2 ^ 2 + (tubeFun z w).1 3 ^ 2 = nsq w / (1 + nsq w) := by
  have h := hyp_pos w
  have h2 := hyp_sq w
  simp only [tubeFun, Matrix.cons_val]
  rw [← h2]; unfold nsq; field_simp

/-! ### The closed form: exterior of the tube and closed solid torus -/

/-- The number `|c|²` is the square of the norm of `c`. -/
lemma nsq_eq_norm_sq (c : ℂ) : nsq c = ‖c‖ ^ 2 := (norm_sq_complex c).symm

end FurtherProofs.DInvariant.Surgery.Unknot

end
