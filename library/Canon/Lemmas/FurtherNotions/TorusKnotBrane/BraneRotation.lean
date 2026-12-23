/-
The circle preserves the brane of a torus knot.
-/
import Canon.AlgebraicGeometry.GromovWitten.TorusKnotBrane.Lagrangian
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The circle preserves the brane of a torus knot

The circle acts on the conifold, and through rotations of the planes `ℂ` in `ℝ⁴ = ℂ²` on the
cotangent bundle of the three-sphere.  The boundary of the disc is an orbit, so the translated
conormal bundle of its image is invariant, and so are the brane and its tangent spaces.

## Main results

* `GromovWitten.TorusKnotBrane.rotation_mem_brane`: the brane is invariant.
* `GromovWitten.TorusKnotBrane.rotation_mem_tangent`: its tangent spaces are carried to each other.
-/

noncomputable section

namespace GromovWitten.TorusKnotBrane

open Complex ComplexConjugate

/-- The rotations of the two planes `ℂ` in `ℂ²`. -/
def planeRotation (a b : Circle) :
    EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i => _root_.rotation (![a, b] i)

/-- The planes are rotated by `a` and `b`. -/
theorem planeRotation_apply (a b : Circle) (u : EuclideanSpace ℂ (Fin 2)) :
    planeRotation a b u = !₂[a * u 0, b * u 1] := by
  ext i
  fin_cases i <;> simp [planeRotation]

/-- Rotations of the planes are complex-linear. -/
theorem planeRotation_smul (a b : Circle) (t : ℂ) (u : EuclideanSpace ℂ (Fin 2)) :
    planeRotation a b (t • u) = t • planeRotation a b u := by
  ext i
  fin_cases i <;> simp [planeRotation_apply, mul_left_comm]

/-- Rotations of the planes are unitary. -/
theorem inner_planeRotation (a b : Circle) (u v : EuclideanSpace ℂ (Fin 2)) :
    inner ℂ (planeRotation a b u) (planeRotation a b v) = inner ℂ u v := by
  have h (c : Circle) (x y : ℂ) : c * y * conj (c * x) = y * conj x := by
    rw [map_mul, ← Circle.coe_inv_eq_conj, Circle.coe_inv, mul_mul_mul_comm,
      mul_inv_cancel₀ c.coe_ne_zero, one_mul]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, planeRotation_apply]
  exact congrArg₂ (· + ·) (h a (u 0) (v 0)) (h b (u 1) (v 1))

/-- Rotations of the conifold give rotations of the cotangent bundle. -/
theorem toCotangent_rotation (a b : Circle) (p : Fin 4 → ℂ) :
    toCotangent ![a * p 0, b * p 1, (a : ℂ)⁻¹ * p 2, (b : ℂ)⁻¹ * p 3] =
      (planeRotation a b (toCotangent p).1, planeRotation a b (toCotangent p).2) := by
  have h (c : Circle) (x : ℂ) : conj ((c : ℂ)⁻¹ * x) = c * conj x := by
    rw [map_mul, ← Circle.coe_inv, Circle.coe_inv_eq_conj, conj_conj]
  have hX : (!₂[(a * p 0 + conj ((a : ℂ)⁻¹ * p 2)) / 2, (conj ((b : ℂ)⁻¹ * p 3) - b * p 1) / 2] :
      EuclideanSpace ℂ (Fin 2)) =
      planeRotation a b !₂[(p 0 + conj (p 2)) / 2, (conj (p 3) - p 1) / 2] := by
    ext i
    fin_cases i <;> simp only [planeRotation_apply, h] <;> simp <;> ring
  have hY : (!₂[(a * p 0 - conj ((a : ℂ)⁻¹ * p 2)) / (2 * I),
      -(conj ((b : ℂ)⁻¹ * p 3) + b * p 1) / (2 * I)] : EuclideanSpace ℂ (Fin 2)) =
      planeRotation a b
        !₂[(p 0 - conj (p 2)) / (2 * I), -(conj (p 3) + p 1) / (2 * I)] := by
    ext i
    fin_cases i <;> simp only [planeRotation_apply, h] <;> simp <;> ring
  simp only [toCotangent, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hX, hY, LinearIsometryEquiv.norm_map, planeRotation_smul, planeRotation_smul]

/-- The map from the chart to the cotangent bundle is equivariant. -/
theorem cotangentPoint_rotation (P Q : ℕ) (ε : ℝ) (c : Circle) (p : Fin 3 → ℂ) :
    cotangentPoint ε (rotation P Q c p) =
      (planeRotation (c ^ Q) (c ^ P) (cotangentPoint ε p).1,
        planeRotation (c ^ Q) (c ^ P) (cotangentPoint ε p).2) := by
  have h1 : c ^ P * c ^ (-((P : ℤ) + Q)) = (c ^ Q)⁻¹ := by
    rw [← zpow_natCast, ← zpow_add, neg_add, add_neg_cancel_left, zpow_neg, zpow_natCast]
  have h2 : c ^ Q * c ^ (-((P : ℤ) + Q)) = (c ^ P)⁻¹ := by
    rw [← zpow_natCast, ← zpow_add, add_comm (P : ℤ), neg_add, add_neg_cancel_left, zpow_neg,
      zpow_natCast]
  rw [cotangentPoint, cotangentPoint, ← toCotangent_rotation]
  congr 1
  have e0 : rotation P Q c p 0 = (c ^ Q : Circle) * p 0 := by simp [rotation, Circle.smul_def]
  have e1 : rotation P Q c p 1 = (c ^ P : Circle) * p 1 := by simp [rotation, Circle.smul_def]
  have e2 : rotation P Q c p 2 = (c ^ (-((P : ℤ) + Q)) : Circle) * p 2 := rfl
  have e3 : rotation P Q c p 1 * rotation P Q c p 2 = ((c ^ Q : Circle) : ℂ)⁻¹ * (p 1 * p 2) := by
    rw [e1, e2, mul_mul_mul_comm, ← Circle.coe_mul, h1, Circle.coe_inv]
  have e4 : rotation P Q c p 0 * rotation P Q c p 2 = ((c ^ P : Circle) : ℂ)⁻¹ * (p 0 * p 2) := by
    rw [e0, e2, mul_mul_mul_comm, ← Circle.coe_mul, h2, Circle.coe_inv]
  rw [e3, e4, e0, e1]
  simp only [radialMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, norm_mul,
    norm_inv, Circle.norm_coe, inv_one, one_mul, mul_left_comm]

/-- The circle turns the disc. -/
theorem rotation_discMap (P Q μ : ℕ) (c : Circle) (t : ℂ) :
    rotation P Q (c ^ μ) (discMap P Q μ t) = discMap P Q μ (c * t) := by
  ext i
  fin_cases i
  · simp [rotation, discMap, Circle.smul_def, mul_pow, ← pow_mul, mul_comm μ]
  · simp [rotation, discMap, Circle.smul_def, mul_pow, ← pow_mul, mul_comm μ]
  · simp [rotation, discMap]

/-- The circle preserves the brane. -/
theorem rotation_mem_brane {P Q : ℕ} {ε : ℝ} (c : Circle) {p : Fin 3 → ℂ} (hp : p ∈ brane P Q ε) :
    rotation P Q c p ∈ brane P Q ε := by
  obtain ⟨hy, θ, hu, hv, hd⟩ := hp
  have hrot (t : ℝ) : cotangentPoint ε (discMap P Q 1 (exp ((t + arg c : ℝ) * I))) =
      (planeRotation (c ^ Q) (c ^ P) (cotangentPoint ε (discMap P Q 1 (exp (t * I)))).1,
        planeRotation (c ^ Q) (c ^ P) (cotangentPoint ε (discMap P Q 1 (exp (t * I)))).2) := by
    rw [← cotangentPoint_rotation, ← pow_one c, rotation_discMap, pow_one, ofReal_add, add_mul,
      Complex.exp_add, mul_comm, ← Circle.coe_exp (arg c), Circle.exp_arg]
  refine ⟨?_, θ + arg c, ?_, ?_, ?_⟩
  · rw [rotation, Circle.smul_def]
    exact smul_ne_zero (Circle.coe_ne_zero _) hy
  · simp only [hrot]
    rw [cotangentPoint_rotation, hu]
  · rw [cotangentPoint_rotation, inner_planeRotation, hv]
  · have h : deriv (fun t : ℝ => (cotangentPoint ε (discMap P Q 1 (exp (t * I)))).1) (θ + arg c) =
        planeRotation (c ^ Q) (c ^ P)
          (deriv (fun t : ℝ => (cotangentPoint ε (discMap P Q 1 (exp (t * I)))).1) θ) := by
      rw [← deriv_comp_add_const]
      simp only [hrot]
      exact congrArg (fun L => L 1)
        ((planeRotation (c ^ Q) (c ^ P)).toContinuousLinearEquiv.comp_fderiv
          (f := fun t : ℝ => (cotangentPoint ε (discMap P Q 1 (exp (t * I)))).1) (x := θ))
    simp only [hrot, h]
    rw [cotangentPoint_rotation, ← map_sub, inner_planeRotation, hd]

/-- The circle carries the tangent spaces of the brane to each other. -/
theorem rotation_mem_tangent {P Q : ℕ} {ε : ℝ} (c : Circle) {p v : Fin 3 → ℂ}
    (hv : v ∈ braneTangent P Q ε p) :
    rotation P Q c v ∈ braneTangent P Q ε (rotation P Q c p) := by
  let L : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ) := ContinuousLinearMap.pi fun i =>
    (_root_.rotation (c ^ ((![Q, P, -(P + Q)] : Fin 3 → ℤ) i))).toContinuousLinearEquiv ∘L
      ContinuousLinearMap.proj i
  have hL : ⇑L = rotation P Q c := funext fun v => funext fun i => rotation_apply _ _
  have h := (L.hasFDerivWithinAt (s := brane P Q ε) (x := p)).mapsTo_tangent_cone
  rw [hL] at h
  have h' : braneTangent P Q ε p ≤ (braneTangent P Q ε (rotation P Q c p)).comap L.toLinearMap := by
    rw [braneTangent, Submodule.span_le]
    intro w hw
    have hm : rotation P Q c '' brane P Q ε ⊆ brane P Q ε :=
      Set.image_subset_iff.2 fun q hq => rotation_mem_brane c hq
    exact Submodule.subset_span (hL ▸ tangentConeAt_mono hm (h hw))
  exact hL ▸ h' hv

end GromovWitten.TorusKnotBrane
