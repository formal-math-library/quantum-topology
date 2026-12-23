/-
The matrix coefficients of the vector representation form a quantum matrix.
-/
import Canon.Lemmas.Links2.QuantumMatrix.JimboCommute
import Canon.Published2.QuantumMatrix.Basic
import Canon.Published2.QuantumMatrix.VectorCoefficient

/-!
# The coefficients of the vector representation form a quantum matrix

Jimbo's R-matrix commutes with the action of `U_q(gl_n)` on the square of the vector representation.
On coordinates this says that the matrix coefficients satisfy the relations of a quantum matrix.

## Main result

* `Published2.QuantumMatrix.isQuantumMatrix_vectorCoefficient`.
-/

open scoped TensorProduct

open QuantumGroup

universe u

namespace Published2.QuantumMatrix

section Coordinates

variable {k : Type u} [CommRing k] (q : kˣ) {n : ℕ}

/-- The coordinate at `(i, j)` of a vector of `k^n ⊗ k^n`. -/
noncomputable def squareCoord (i j : Fin n) : (Fin n → k) ⊗[k] (Fin n → k) →ₗ[k] k :=
  LinearMap.mul' k k ∘ₗ TensorProduct.map (LinearMap.proj i) (LinearMap.proj j)

/-- The coordinates of a tensor product of two vectors. -/
@[simp]
theorem squareCoord_tmul (i j : Fin n) (v w : Fin n → k) :
    squareCoord i j (v ⊗ₜ[k] w) = v i * w j := rfl

/-- The coordinate of the image under Jimbo's R-matrix at a diagonal pair. -/
theorem squareCoord_jimboRMatrix_same (i : Fin n) (w : (Fin n → k) ⊗[k] (Fin n → k)) :
    squareCoord i i (jimboRMatrix q n w) = (q : k) * squareCoord i i w := by
  suffices h : squareCoord i i ∘ₗ jimboRMatrix q n = (q : k) • squareCoord i i from
    LinearMap.congr_fun h w
  refine ext_single fun a b => ?_
  rcases lt_trichotomy a b with h | rfl | h
  · simp [jimboRMatrix_lt q h, Pi.single_apply]
    grind
  · simp [jimboRMatrix_same]
  · simp [jimboRMatrix_gt q h, Pi.single_apply]
    grind

/-- The coordinate of the image under Jimbo's R-matrix at an increasing pair. -/
theorem squareCoord_jimboRMatrix_lt {i j : Fin n} (hij : i < j) (w : (Fin n → k) ⊗[k] (Fin n → k)) :
    squareCoord i j (jimboRMatrix q n w) = squareCoord j i w := by
  suffices h : squareCoord i j ∘ₗ jimboRMatrix q n = squareCoord j i from
    LinearMap.congr_fun h w
  refine ext_single fun a b => ?_
  rcases lt_trichotomy a b with h | rfl | h
  · simp [jimboRMatrix_lt q h, mul_comm]
  · simp [jimboRMatrix_same, Pi.single_apply]
    grind
  · simp [jimboRMatrix_gt q h, Pi.single_apply]
    grind

/-- The coordinate of the image under Jimbo's R-matrix at a decreasing pair. -/
theorem squareCoord_jimboRMatrix_gt {i j : Fin n} (hij : i < j) (w : (Fin n → k) ⊗[k] (Fin n → k)) :
    squareCoord j i (jimboRMatrix q n w) =
      squareCoord i j w + ((q : k) - ↑q⁻¹) * squareCoord j i w := by
  suffices h : squareCoord j i ∘ₗ jimboRMatrix q n =
      squareCoord i j + ((q : k) - ↑q⁻¹) • squareCoord j i from
    LinearMap.congr_fun h w
  refine ext_single fun a b => ?_
  rcases lt_trichotomy a b with h | rfl | h
  · simp [jimboRMatrix_lt q h, mul_comm]
    grind
  · simp [jimboRMatrix_same, Pi.single_apply]
    grind
  · simp [jimboRMatrix_gt q h, Pi.single_apply]
    grind

end Coordinates

variable {k : Type u} [Field k] {q : kˣ} {n : ℕ} (hq : q ^ 2 ≠ 1)

/-- The product of two matrix coefficients is a coefficient of the square of the vector
representation. -/
theorem vectorCoefficient_mul_apply (i j a b : Fin n) (u : Uq k q (glLattice n)) :
    (vectorCoefficient q hq i a * vectorCoefficient q hq j b) u =
      squareCoord i j (Hopf.tensorRep (glVectorRep q n hq) (glVectorRep q n hq) u
        (Pi.single a 1 ⊗ₜ[k] Pi.single b 1)) := by
  rw [LinearMap.convMul_apply, Hopf.tensorRep_apply]
  induction Coalgebra.comul (R := k) u using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul x y => rfl

/-- The matrix coefficients of the vector representation of `U_q(gl_n)` form a quantum matrix. -/
theorem isQuantumMatrix_vectorCoefficient :
    IsQuantumMatrix q (Matrix.of (vectorCoefficient q hq : Fin n → Fin n → _)) := by
  have h : ∀ (u : Uq k q (glLattice n)) (w : (Fin n → k) ⊗[k] (Fin n → k)),
      Hopf.tensorRep (glVectorRep q n hq) (glVectorRep q n hq) u (jimboRMatrix q n w) =
        jimboRMatrix q n (Hopf.tensorRep (glVectorRep q n hq) (glVectorRep q n hq) u w) :=
    fun u w => (LinearMap.congr_fun (commute_jimboRMatrix_tensorRep hq u) w).symm
  have anti : ∀ {i j a b : Fin n}, i < j → a < b → ∀ u,
      (vectorCoefficient q hq i b * vectorCoefficient q hq j a) u =
        (vectorCoefficient q hq j a * vectorCoefficient q hq i b) u := fun {i j a b} hij hab u => by
    rw [vectorCoefficient_mul_apply, vectorCoefficient_mul_apply, ← jimboRMatrix_lt q hab, h,
      squareCoord_jimboRMatrix_lt q hij]
  refine ⟨fun i {a b} hab => ?_, fun {i j} a hij => ?_, fun {i j a b} hij hab =>
    WithConv.ofConv_injective (LinearMap.ext (anti hij hab)), fun {i j a b} hij hab => ?_⟩ <;>
    refine WithConv.ofConv_injective (LinearMap.ext fun u => ?_)
  · change (vectorCoefficient q hq i b * vectorCoefficient q hq i a) u =
      (q : k) * (vectorCoefficient q hq i a * vectorCoefficient q hq i b) u
    rw [vectorCoefficient_mul_apply, vectorCoefficient_mul_apply, ← jimboRMatrix_lt q hab, h,
      squareCoord_jimboRMatrix_same]
  · change (vectorCoefficient q hq j a * vectorCoefficient q hq i a) u =
      (q : k) * (vectorCoefficient q hq i a * vectorCoefficient q hq j a) u
    rw [vectorCoefficient_mul_apply, vectorCoefficient_mul_apply,
      ← squareCoord_jimboRMatrix_lt q hij, ← h, jimboRMatrix_same, map_smul, map_smul, smul_eq_mul]
  · change (vectorCoefficient q hq j b * vectorCoefficient q hq i a) u -
        (vectorCoefficient q hq i a * vectorCoefficient q hq j b) u =
      ((q : k) - ↑q⁻¹) * (vectorCoefficient q hq i b * vectorCoefficient q hq j a) u
    rw [anti hij hab, vectorCoefficient_mul_apply, vectorCoefficient_mul_apply,
      vectorCoefficient_mul_apply, ← jimboRMatrix_lt q hab, h, squareCoord_jimboRMatrix_gt q hij,
      add_sub_cancel_left]

end Published2.QuantumMatrix
