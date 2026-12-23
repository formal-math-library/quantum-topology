import Canon.Kashaev.RMatrix
import Canon.Lemmas.ColoredJones.StateSum
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Kashaev.Conjugation
import Mathlib.Algebra.Group.Pi.Units

/-!
# Kashaev's R-matrix is the braiding of the coloured Jones polynomial at a root of unity

At `q = exp (2πi / N)` Kashaev's R-matrix is conjugate, up to a scalar, to the braiding of the
`N`-dimensional representation of quantum `sl₂` from which the coloured Jones polynomial is built;
the change of basis is a discrete Fourier transform on each of the two tensor factors, followed by a
diagonal matrix.

* `Kashaev.exists_rMatrix_mul_kronecker`: the matrices are conjugate up to a scalar.
-/

noncomputable section

open Finset Matrix LaurentPolynomial
open scoped Kronecker

namespace Kashaev

open Canon (qPochhammer)
open Canon.Kashaev (quarterRoot squareRoot isPrimitiveRoot_squareRoot)

variable {N : ℕ} [NeZero N]

/-- The products `(q⁻¹)_n` in terms of the products `(q)_n`, for `q = A⁴`. -/
theorem qPochhammer_inv_mul (n : ℕ) :
    qPochhammer (squareRoot N)⁻¹ n * (quarterRoot N : ℂ) ^ (2 * (n : ℤ) * (n + 1)) =
      (-1) ^ n * qPochhammer (squareRoot N) n := by
  have hA : (quarterRoot N : ℂ) ≠ 0 := (quarterRoot N).ne_zero
  induction n with
  | zero => simp [qPochhammer]
  | succ n ih =>
    rw [qPochhammer, prod_range_succ, qPochhammer, prod_range_succ]
    rw [qPochhammer, qPochhammer] at ih
    have h1 : (quarterRoot N : ℂ) ^ (2 * ((n + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) + 1)) =
        (quarterRoot N : ℂ) ^ (2 * (n : ℤ) * (n + 1)) * squareRoot N ^ (n + 1) := by
      rw [Canon.Kashaev.squareRoot_eq_zpow, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hA]
      congr 1
      push_cast
      ring
    have h2 : squareRoot N ≠ 0 := (isPrimitiveRoot_squareRoot (N := N)).ne_zero (NeZero.ne N)
    have h3 : (1 - (squareRoot N)⁻¹ ^ (n + 1)) * squareRoot N ^ (n + 1) =
        -(1 - squareRoot N ^ (n + 1)) := by
      rw [sub_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ h2)]
      ring
    rw [h1, pow_succ]
    linear_combination (1 - (squareRoot N)⁻¹ ^ (n + 1)) * squareRoot N ^ (n + 1) * ih +
      (-1) ^ n * (∏ i ∈ range n, (1 - squareRoot N ^ (i + 1))) * h3

/-- Gaussian binomial coefficients at `q⁻¹` as quotients of the products `(q)_n`, for `q = A⁴`. -/
theorem gaussBinom_inv_mul {b k : ℕ} (h : b + k < N) :
    MelvinMorton.gaussBinom (squareRoot N)⁻¹ (b + k) k =
      (quarterRoot N : ℂ) ^ (-(4 * (b : ℤ) * k)) * (qPochhammer (squareRoot N) (b + k) /
        (qPochhammer (squareRoot N) k * qPochhammer (squareRoot N) b)) := by
  have hA : (quarterRoot N : ℂ) ≠ 0 := (quarterRoot N).ne_zero
  have hq := isPrimitiveRoot_squareRoot (N := N)
  have e : ∀ n k : ℕ, MelvinMorton.gaussBinom (squareRoot N)⁻¹ n k =
      Canon.MelvinMorton.gaussian (squareRoot N)⁻¹ n k := by
    intro n
    induction n with
    | zero => intro k; cases k <;> rfl
    | succ n ih =>
      intro k
      cases k with
      | zero => rfl
      | succ k => rw [MelvinMorton.gaussBinom, Canon.MelvinMorton.gaussian, ih, ih]
  have h1 := Canon.Kashaev.gaussian_mul_qPochhammer (squareRoot N)⁻¹ (b + k) k (by omega)
  rw [Nat.add_sub_cancel] at h1
  have hk := Canon.Kashaev.qPochhammer_ne_zero hq (show k < N by omega)
  have hb := Canon.Kashaev.qPochhammer_ne_zero hq (show b < N by omega)
  have e1 := qPochhammer_inv_mul (N := N) (b + k)
  have e2 := qPochhammer_inv_mul (N := N) b
  have e3 := qPochhammer_inv_mul (N := N) k
  have hx : (quarterRoot N : ℂ) ^ (2 * ((b + k : ℕ) : ℤ) * ((b + k : ℕ) + 1)) =
      (quarterRoot N : ℂ) ^ (2 * (b : ℤ) * (b + 1)) *
        (quarterRoot N : ℂ) ^ (2 * (k : ℤ) * (k + 1)) *
          ((quarterRoot N : ℂ) ^ (-(4 * (b : ℤ) * k)))⁻¹ := by
    rw [← zpow_neg, ← zpow_add₀ hA, ← zpow_add₀ hA]
    congr 1
    push_cast
    ring
  have hy : (quarterRoot N : ℂ) ^ (-(4 * (b : ℤ) * k)) ≠ 0 := zpow_ne_zero _ hA
  rw [e, mul_div_assoc', eq_div_iff (mul_ne_zero hk hb)]
  rw [hx, ← h1] at e1
  have hY := mul_inv_cancel₀ hy
  refine mul_left_cancel₀ (pow_ne_zero (b + k) (neg_ne_zero.2 one_ne_zero : (-1 : ℂ) ≠ 0)) ?_
  rw [pow_add] at e1 ⊢
  generalize (quarterRoot N : ℂ) ^ (-(4 * (b : ℤ) * k)) = Y at *
  generalize (quarterRoot N : ℂ) ^ (2 * (b : ℤ) * (b + 1)) = Xb at *
  generalize (quarterRoot N : ℂ) ^ (2 * (k : ℤ) * (k + 1)) = Xk at *
  generalize Canon.MelvinMorton.gaussian (squareRoot N)⁻¹ (b + k) k = G at *
  linear_combination Y * e1 - G * qPochhammer (squareRoot N)⁻¹ k *
    qPochhammer (squareRoot N)⁻¹ b * Xb * Xk * hY - G * qPochhammer (squareRoot N)⁻¹ k * Xk * e2 -
      G * (-1) ^ b * qPochhammer (squareRoot N) b * e3

/-- The coefficient `f₊(N, N; a, b, k)` of the coloured Jones braiding at `T = A⁻¹`. -/
theorem eval₂_fPlus_inv {a b k : ℕ} (hk : k ≤ a) (ha : a < N) (hb : b + k < N) :
    eval₂ (Int.castRingHom ℂ) (quarterRoot N)⁻¹ (ColoredJones.fPlus N N a b k) =
      (-1) ^ (a + b + k) *
        (quarterRoot N : ℂ) ^ (((N : ℤ) - 1) ^ 2 + 2 * (a + b - k + k ^ 2 - k * b - k * a) +
          4 * (a * b)) *
        (qPochhammer (squareRoot N) (b + k) /
          (qPochhammer (squareRoot N) k * qPochhammer (squareRoot N) b)) *
        (qPochhammer (squareRoot N) a / qPochhammer (squareRoot N) (a - k)) := by
  have hA : (quarterRoot N : ℂ) ≠ 0 := (quarterRoot N).ne_zero
  have hq := isPrimitiveRoot_squareRoot (N := N)
  have hT : ∀ x : ℤ, eval₂ (Int.castRingHom ℂ) (quarterRoot N)⁻¹ (T x) =
      (quarterRoot N : ℂ) ^ (-x) := fun x => by
    rw [eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, inv_zpow, zpow_neg]
  have h2 := Canon.Kashaev.quarterRoot_zpow_two_mul (N := N)
  have h4 : (quarterRoot N : ℂ) ^ (-(4 * (N : ℤ))) = 1 := by
    rw [show -(4 * (N : ℤ)) = 2 * N * -2 by ring, zpow_mul, h2]
    norm_num
  have hq4 : (quarterRoot N : ℂ) ^ (-(-4) : ℤ) = squareRoot N := by
    rw [neg_neg, Canon.Kashaev.squareRoot_eq_zpow]
  have hq4' : (quarterRoot N : ℂ) ^ (-4 : ℤ) = (squareRoot N)⁻¹ := by
    rw [zpow_neg, Canon.Kashaev.squareRoot_eq_zpow]
  have hp : ∏ j ∈ range k, (1 - squareRoot N ^ (a - j)) =
      qPochhammer (squareRoot N) a / qPochhammer (squareRoot N) (a - k) := by
    rw [eq_div_iff (Canon.Kashaev.qPochhammer_ne_zero hq (by omega)), mul_comm]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.add_sub_cancel, Canon.Kashaev.qPochhammer_add, ← prod_range_reflect]
    refine congrArg _ (prod_congr rfl fun j hj => ?_)
    have := mem_range.1 hj
    congr 2
    omega
  rw [ColoredJones.fPlus_eq N a b k hk, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow,
    MelvinMorton.map_gaussBinom, map_prod]
  simp only [map_sub, map_mul, map_pow, map_one, hT, h4, hq4, hq4', one_pow, one_mul,
    gaussBinom_inv_mul hb, hp]
  have hs : (quarterRoot N : ℂ) ^ (-(2 * (N : ℤ) * (a - b - k))) = (-1) ^ (a + b + k) := by
    rw [show -(2 * (N : ℤ) * (a - b - k)) = 2 * N * (((a + b + k : ℕ) : ℤ) + -2 * a) by
      push_cast; ring, zpow_mul, h2, zpow_add₀ (by norm_num), zpow_mul, zpow_natCast]
    norm_num
  have he : (quarterRoot N : ℂ) ^ (-(-((N : ℤ) - 1) ^ 2 + 2 * ((N : ℤ) - 1) * ((a : ℤ) - b - k) -
        2 * k * ((k : ℤ) + b - a))) * squareRoot N ^ (b * (a + 1)) *
        (quarterRoot N : ℂ) ^ (-(4 * (b : ℤ) * k)) =
      (-1) ^ (a + b + k) * (quarterRoot N : ℂ) ^ (((N : ℤ) - 1) ^ 2 +
        2 * (a + b - k + k ^ 2 - k * b - k * a) + 4 * (a * b)) := by
    rw [← hs, Canon.Kashaev.squareRoot_eq_zpow, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hA,
      ← zpow_add₀ hA, ← zpow_add₀ hA]
    congr 1
    push_cast
    ring
  rw [← he]
  ring

/-- The entry of the diagonal change of basis between the two forms of the coloured Jones crossing
at the root of unity. -/
def crossingGauge (N x : ℕ) : ℂ :=
  qPochhammer (squareRoot N) x * (quarterRoot N : ℂ) ^ (-(3 * (x : ℤ) ^ 2))

/-- The entries of the coloured Jones crossing in the two forms differ by the change of basis
`crossingGauge` and a scalar. -/
theorem colourEntry_mul_crossingGauge {a b k : ℕ} (hk : k ≤ a) (ha : a < N) (hb : b + k < N) :
    Canon.MelvinMorton.colourEntry (quarterRoot N) (quarterRoot N ^ (N : ℤ)) true (b + k) (a - k)
        k * (crossingGauge N a * crossingGauge N b) =
      -(quarterRoot N : ℂ) ^ (2 - ((N : ℤ) - 1) ^ 2) *
        (crossingGauge N (b + k) * crossingGauge N (a - k)) *
          eval₂ (Int.castRingHom ℂ) (quarterRoot N)⁻¹ (ColoredJones.fPlus N N a b k) := by
  have hA : (quarterRoot N : ℂ) ≠ 0 := (quarterRoot N).ne_zero
  have hq := isPrimitiveRoot_squareRoot (N := N)
  rw [Canon.Kashaev.colourEntry_true_eq hb (Nat.le_add_left k b), eval₂_fPlus_inv hk ha hb,
    Nat.add_sub_cancel]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel]
  unfold crossingGauge
  have h1 := Canon.Kashaev.qPochhammer_ne_zero hq (show d < N by omega)
  have h2 := Canon.Kashaev.qPochhammer_ne_zero hq (show k < N by omega)
  have h3 := Canon.Kashaev.qPochhammer_ne_zero hq (show b < N by omega)
  have hs : (-1 : ℂ) ^ (b + k + d + 1 + k) = -(-1) ^ (d + k + b + k) := by
    rw [show b + k + d + 1 + k = d + k + b + k + 1 by omega, pow_succ]
    ring
  have he : (quarterRoot N : ℂ) ^ ((2 : ℤ) * ((b + k : ℕ) + (d : ℕ) + 1) +
        4 * (b + k : ℕ) * (d : ℕ) + 2 * k * ((k : ℤ) - 1) - 2 * k * (((b + k : ℕ) : ℤ) - k) -
          2 * (b + k : ℕ) * k) *
        ((quarterRoot N : ℂ) ^ (-(3 * ((d + k : ℕ) : ℤ) ^ 2)) *
          (quarterRoot N : ℂ) ^ (-(3 * (b : ℤ) ^ 2))) =
      (quarterRoot N : ℂ) ^ (2 - ((N : ℤ) - 1) ^ 2) *
        ((quarterRoot N : ℂ) ^ (-(3 * ((b + k : ℕ) : ℤ) ^ 2)) *
          (quarterRoot N : ℂ) ^ (-(3 * (d : ℤ) ^ 2))) *
        (quarterRoot N : ℂ) ^ (((N : ℤ) - 1) ^ 2 + 2 * (((d + k : ℕ) : ℤ) + b - k + k ^ 2 - k * b -
          k * (d + k : ℕ)) + 4 * ((d + k : ℕ) * b)) := by
    simp only [← zpow_add₀ hA]
    congr 1
    push_cast
    ring
  rw [hs]
  generalize (quarterRoot N : ℂ) ^ (2 - ((N : ℤ) - 1) ^ 2) = K at *
  generalize (quarterRoot N : ℂ) ^ (-(3 * ((d + k : ℕ) : ℤ) ^ 2)) = X₁ at *
  generalize (quarterRoot N : ℂ) ^ (-(3 * (b : ℤ) ^ 2)) = X₂ at *
  generalize (quarterRoot N : ℂ) ^ (-(3 * ((b + k : ℕ) : ℤ) ^ 2)) = X₃ at *
  generalize (quarterRoot N : ℂ) ^ (-(3 * (d : ℤ) ^ 2)) = X₄ at *
  field_simp
  linear_combination -(qPochhammer (squareRoot N) (b + k) ^ 2 *
    qPochhammer (squareRoot N) (d + k)) * he

/-- The change of basis does not vanish. -/
theorem crossingGauge_ne_zero (x : Fin N) : crossingGauge N x ≠ 0 :=
  mul_ne_zero (Canon.Kashaev.qPochhammer_ne_zero isPrimitiveRoot_squareRoot x.isLt)
    (zpow_ne_zero _ (quarterRoot N).ne_zero)

/-- The two forms of the coloured Jones crossing at the root of unity are conjugate up to a
scalar. -/
theorem colourMatrix_mul_diagonal :
    Canon.Kashaev.colourMatrix N true *
        diagonal (fun t : Fin N × Fin N => crossingGauge N t.1 * crossingGauge N t.2) =
      (-(quarterRoot N : ℂ) ^ (2 - ((N : ℤ) - 1) ^ 2)) •
        (diagonal (fun t : Fin N × Fin N => crossingGauge N t.1 * crossingGauge N t.2) *
          (ColoredJones.rPlus N).map (eval₂ (Int.castRingHom ℂ) (quarterRoot N)⁻¹)) := by
  ext ⟨c, d⟩ ⟨a, b⟩
  rw [mul_diagonal, Matrix.smul_apply, diagonal_mul, smul_eq_mul, Matrix.map_apply]
  simp only [Canon.Kashaev.colourMatrix, Canon.MelvinMorton.colourWeight, Matrix.of_apply, if_true,
    ColoredJones.rPlus, ColoredJones.bPlus]
  by_cases h : (b : ℕ) ≤ c ∧ (c : ℕ) + d = a + b
  · rw [if_pos ⟨h.1, by omega⟩, if_pos h, ← mul_assoc (-_ : ℂ)]
    have h1 := colourEntry_mul_crossingGauge (N := N) (a := a) (b := b) (k := (c : ℕ) - b)
      (by omega) a.isLt (by omega)
    rwa [show (b : ℕ) + (c - b) = c by omega, show (a : ℕ) - (c - b) = d by omega] at h1
  · rw [if_neg fun h' => h ⟨h'.1, by omega⟩, if_neg h, map_zero, zero_mul, mul_zero, mul_zero]

/-- **Kashaev's R-matrix is the braiding of the coloured Jones polynomial at a root of unity.**
For `q = exp (2πi / N)` the matrix `Kashaev.rMatrix N` is, after a change of basis on each of the
two tensor factors, a scalar times the braiding `ColoredJones.rPlus N` of the `N`-dimensional
representation of quantum `sl₂` at `T = exp (-πi / 2N)`. -/
theorem exists_rMatrix_mul_kronecker (N : ℕ) [NeZero N] :
    ∃ P Q : Matrix (Fin N) (Fin N) ℂ, IsUnit P ∧ IsUnit Q ∧
      Kashaev.rMatrix N * P ⊗ₖ Q =
        Complex.exp (-(Real.pi * Complex.I / (2 * N))) ^ (((N : ℤ) + 1) * (N - 3)) •
          (P ⊗ₖ Q * (ColoredJones.rPlus N).map (eval₂ (Int.castRingHom ℂ) (Units.mk0
            (Complex.exp (-(Real.pi * Complex.I / (2 * N)))) (Complex.exp_ne_zero _)))) := by
  have hA : (quarterRoot N : ℂ) ≠ 0 := (quarterRoot N).ne_zero
  have hz : Units.mk0 (Complex.exp (-(Real.pi * Complex.I / (2 * N)))) (Complex.exp_ne_zero _) =
      (quarterRoot N)⁻¹ := Units.ext (Complex.exp_neg _)
  have hfourier : IsUnit (Canon.Kashaev.fourier N) :=
    IsUnit.of_mul_eq_one _ (mul_eq_one_comm.1 Canon.Kashaev.fourierInv_mul_fourier)
  have hdiag : ∀ f : Fin N → ℂ, (∀ x, f x ≠ 0) → IsUnit (diagonal f) := fun f hf =>
    isUnit_diagonal.2 (Pi.isUnit_iff.2 fun x => (hf x).isUnit)
  refine ⟨Canon.Kashaev.fourier N * diagonal fun x : Fin N => crossingGauge N x,
    Canon.Kashaev.fourier N *
      diagonal fun x : Fin N => Canon.Kashaev.twistFactor N x * crossingGauge N x,
    hfourier.mul (hdiag _ crossingGauge_ne_zero), hfourier.mul (hdiag _ fun x =>
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (zpow_ne_zero _ hA))
        (crossingGauge_ne_zero x)), ?_⟩
  have hPQ : (Canon.Kashaev.fourier N * diagonal fun x : Fin N => crossingGauge N x) ⊗ₖ
      (Canon.Kashaev.fourier N *
        diagonal fun x : Fin N => Canon.Kashaev.twistFactor N x * crossingGauge N x) =
      Canon.Kashaev.pairBase N *
        diagonal (fun t : Fin N × Fin N => crossingGauge N t.1 * crossingGauge N t.2) := by
    ext s t
    rw [kronecker_apply, mul_diagonal, mul_diagonal, mul_diagonal, Canon.Kashaev.pairBase, of_apply]
    ring
  have hR : Kashaev.rMatrix N * Canon.Kashaev.pairBase N =
      (-Canon.Kashaev.root N) • (Canon.Kashaev.pairBase N * Canon.Kashaev.colourMatrix N true) :=
    Canon.Kashaev.rMatrix_mul_pairBase
  rw [hPQ, ← Matrix.mul_assoc, hR, Matrix.smul_mul, Matrix.mul_assoc, colourMatrix_mul_diagonal,
    Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, hz]
  congr 1
  rw [neg_mul_neg, ← Canon.Kashaev.quarterRoot_sq, ← zpow_add₀ hA, Complex.exp_neg]
  change _ = (quarterRoot N : ℂ)⁻¹ ^ _
  rw [inv_zpow, ← zpow_neg]
  congr 1
  ring

end Kashaev
