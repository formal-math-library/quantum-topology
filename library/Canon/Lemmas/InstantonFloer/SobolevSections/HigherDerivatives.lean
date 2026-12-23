/-
Covariant derivatives of all orders of 1-forms over the cylinder on the 3-sphere, and Sobolev norms.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.ClosedGradient

/-!
# Covariant derivatives of all orders over the cylinder

A tensor over `ℝ × S³` with values in the imaginary quaternions is given by its components in the
frame `(∂/∂t, e₁, e₂, e₃)`.  It is differentiated with a connection and with the Levi-Civita
connection of a metric.

## Main definitions

* `SingularInstanton.tensorDeriv`: the covariant derivative of a tensor.
* `SingularInstanton.higherDeriv`: the covariant derivatives of a 1-form.
* `SingularInstanton.sobolevNormSq`: **the norm of the Sobolev space `L²ₖ`.**

## Main result

* `SingularInstanton.tensorDeriv_cons_cons`: the derivative of the contraction with a vector of the
  frame.
-/

open scoped Quaternion RealInnerProductSpace ENNReal
open MeasureTheory

noncomputable section

namespace SingularInstanton

variable (G : Gram4) (A : PairPath) {n : ℕ}

/-- The covariant derivative of the tensor with the components `X`, for the metric `G` and the
connection `A`.  The first index is that of the derivative. -/
def tensorDeriv (X : (Fin n → Fin 4) → ℝ → ℍ[ℝ] → ℍ[ℝ]) (i : Fin (n + 1) → Fin 4) (t : ℝ)
    (x : ℍ[ℝ]) : ℍ[ℝ] :=
  alongFrame (i 0) (X (Fin.tail i)) t x + ⁅formComponent A (i 0) t x, X (Fin.tail i) t x⁆ -
    ∑ k, ∑ ρ, (∑ σ, koszul G (i 0) (i k.succ) σ t x * (G t x)⁻¹ σ ρ) •
      X (Function.update (Fin.tail i) k ρ) t x

/-- The covariant derivative of the order `k` of the 1-form `u`, for the metric `G` and the
connection `A`. -/
def higherDeriv (u : PairPath) : (k : ℕ) → (Fin (k + 1) → Fin 4) → ℝ → ℍ[ℝ] → ℍ[ℝ]
  | 0 => fun i => formComponent u (i 0)
  | k + 1 => tensorDeriv G A (higherDeriv u k)

/-- The inner product of two tensors at a point, where `M` is the matrix of the inner products of
the covectors of the frame. -/
def multiInner (M : Matrix (Fin 4) (Fin 4) ℝ) (X Y : (Fin n → Fin 4) → ℍ[ℝ]) : ℝ :=
  ∑ i, ∑ j, (∏ k, M (i k) (j k)) * ⟪X i, Y j⟫

/-- The square of the length of the covariant derivative of the order `k` of the 1-form `u` at a
point, for the metric `G` and the connection `A`. -/
def derivNormSq (u : PairPath) (k : ℕ) (t : ℝ) (x : ℍ[ℝ]) : ℝ :=
  multiInner (G t x)⁻¹ (fun i => higherDeriv G A u k i t x) fun i => higherDeriv G A u k i t x

/-- The square of the norm of the 1-form `u` in the Sobolev space `L²ₖ` over the slices `W t`: the
sum of the integrals of `|∇ⁱ u|²` for `i ≤ k`, for the metric `G` and the connection `A`. -/
def sobolevNormSq (W : ℝ → Set ℍ[ℝ]) (k : ℕ) (u : PairPath) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range (k + 1), ∫⁻ p : ℝ × EuclideanSpace ℝ (Fin 4) in {p | toQuaternion p.2 ∈ W p.1},
    ENNReal.ofReal (√(G p.1 (toQuaternion p.2)).det *
      derivNormSq G A u i p.1 (toQuaternion p.2)) ∂cylinderMeasure

variable {G A}

/-- The derivative of the contraction with a vector of the frame: the Christoffel symbols of this
index are missing in it. -/
theorem tensorDeriv_cons_cons (X : (Fin (n + 1) → Fin 4) → ℝ → ℍ[ℝ] → ℍ[ℝ]) (μ ν : Fin 4)
    (i : Fin n → Fin 4) (t : ℝ) (x : ℍ[ℝ]) :
    tensorDeriv G A X (Fin.cons μ (Fin.cons ν i)) t x =
      tensorDeriv G A (fun j => X (Fin.cons ν j)) (Fin.cons μ i) t x -
        ∑ ρ, (∑ σ, koszul G μ ν σ t x * (G t x)⁻¹ σ ρ) • X (Fin.cons ρ i) t x := by
  simp only [tensorDeriv, Fin.sum_univ_succ (n := n), Fin.cons_zero, Fin.cons_succ, Fin.tail_cons,
    Fin.update_cons_zero, ← Fin.cons_update]
  abel

end SingularInstanton
