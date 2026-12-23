/-
The matrix coefficients of the schemes of flags of ideals.
-/
import Canon.EllipticHall.MacdonaldRepresentation
import Mathlib.Combinatorics.Young.YoungDiagram

/-!
# The operators of all slopes on the K-theory of the Hilbert schemes

Under the geometric action the generators of the elliptic Hall algebra of a slope `M / N` push
forward products of line bundles from the schemes of flags `I_0 ⊃ I_1 ⊃ ⋯ ⊃ I_N` of ideals.  By
localisation the matrix coefficients are sums over the standard Young tableaux.

## Main definitions

* `FurtherNotions.HilbertAction.tangentClass q t μ`: the class `g_μ = Λ^•(T^∨)` at a fixed point.
* `FurtherNotions.HilbertAction.SkewTableau ν μ N`: the standard Young tableaux between two diagrams.
* `FurtherNotions.HilbertAction.verticalCoefficient q t k μ`: the eigenvalue of `P_(0,k)`.
* `FurtherNotions.HilbertAction.flagCoefficient q t N M ν μ`: the matrix coefficients of the schemes of
  flags of ideals.
* `FurtherNotions.HilbertAction.matrixCoefficient q t x ν μ`: both together.
* `FurtherNotions.HilbertAction.slopeGenerator q t x hx`: the element `P_x` of the Hall algebra.
-/

noncomputable section

namespace FurtherNotions.HilbertAction

open EllipticHall EllipticHall.HallAlgebra Finset

variable {K : Type*} [Field K] (q t : K)

/-- The weight `χ = q^j t^i` of the box `(i, j)` of a diagram. -/
def boxWeight (b : ℕ × ℕ) : K :=
  q ^ b.2 * t ^ b.1

/-- The function `ω(x) = (x - 1) (x - q t) / ((x - q) (x - t))`. -/
def shuffleFactor (x : K) : K :=
  (x - 1) * (x - q * t) / ((x - q) * (x - t))

/-- The class `g_μ = Λ^•(T^∨)`, the product of `1 - χ⁻¹` over the characters `χ` of the tangent
space `T` of the Hilbert scheme at the fixed point of `μ`: the product over the boxes of
`(1 - q^a t^(-l-1)) (1 - q^(-a-1) t^l)`, where `a` and `l` are the arm and the leg. -/
def tangentClass (μ : YoungDiagram) : K :=
  ∏ b ∈ μ.cells, (1 - q ^ (μ.rowLen b.1 - b.2 - 1) * t⁻¹ ^ (μ.colLen b.2 - b.1)) *
    (1 - q⁻¹ ^ (μ.rowLen b.1 - b.2) * t ^ (μ.colLen b.2 - b.1 - 1))

/-- The standard Young tableaux between `ν` and `μ`: the numberings of the boxes of `μ` outside `ν`
by `1, …, N` in which the numbers decrease to the right and upwards. -/
def SkewTableau (ν μ : YoungDiagram) (N : ℕ) : Type :=
  {e : Icc 1 N ≃ ↥(μ.cells \ ν.cells) // ∀ i j, (e i : ℕ × ℕ) ≤ e j → j ≤ i}

open Classical in
instance (ν μ : YoungDiagram) (N : ℕ) : Fintype (SkewTableau ν μ N) :=
  inferInstanceAs (Fintype {_e : Icc 1 N ≃ ↥(μ.cells \ ν.cells) // _})

/-- The weight `χ_i` of the box with the number `i` of a standard Young tableau. -/
def SkewTableau.weight {ν μ : YoungDiagram} {N : ℕ} (e : SkewTableau ν μ N) (i : ℕ) : K :=
  if h : i ∈ Icc 1 N then boxWeight q t (e.1 ⟨i, h⟩) else 1

/-- The eigenvalue `(q t)^k / ((q^k - 1) (t^k - 1)) + ∑ χ^k` of `P_(0,k)` on the class of the fixed
point of `μ`, the sum over the weights of the boxes. -/
def verticalCoefficient (k : ℤ) (μ : YoungDiagram) : K :=
  (q * t) ^ k / ((q ^ k - 1) * (t ^ k - 1)) + ∑ b ∈ μ.cells, boxWeight q t b ^ k

open Classical in
/-- The matrix coefficient from `[I_ν]` to `[I_μ]` of the push-forward from the scheme of the flags
`I_0 ⊃ ⋯ ⊃ I_N` of ideals with the line bundles of the slope `M / N`, for `N > 0`: a sum over the
standard Young tableaux between `ν` and `μ`. -/
def flagCoefficient (N : ℕ) (M : ℤ) (ν μ : YoungDiagram) : K :=
  let k := Int.gcd N M
  let n := N / k
  let γ := (q - 1) * (t - 1) / (q * t * (q * t - 1))
  if ν ≤ μ then
    γ ^ N / ((q ^ k - 1) * (t ^ k - 1) / ((q - 1) * (t - 1))) *
      (tangentClass q t ν / tangentClass q t μ) * ∑ e : SkewTableau ν μ N,
        let χ := e.weight q t
        (∑ j ∈ range k, (q * t) ^ j * ∏ r ∈ Icc 1 j, χ (n * (k - r) + 1) / χ (n * (k - r))) *
          ((∏ i ∈ Icc 1 N, χ i ^ (i * M / N - (i - 1) * M / N) * (q * t * χ i - 1)) /
            ∏ i ∈ Ico 1 N, (1 - q * t * (χ (i + 1) / χ i))) *
          (∏ i ∈ Icc 1 N, ∏ j ∈ Ioc i N, (shuffleFactor q t (χ j / χ i))⁻¹) *
          ∏ i ∈ Icc 1 N, ∏ b ∈ ν.cells, (shuffleFactor q t (boxWeight q t b / χ i))⁻¹
  else 0

open Classical in
/-- The matrix coefficient from `[I_ν]` to `[I_μ]`: that of `P_(0,k)` for `x = (0, k)`, and that of
the flags of ideals with the slope `M / N` for `x = (N, M)` with `N > 0`. -/
def matrixCoefficient (x : ℤ × ℤ) (ν μ : YoungDiagram) : K :=
  if x.1 = 0 then if ν = μ then verticalCoefficient q t x.2 μ else 0
  else flagCoefficient q t x.1.toNat x.2 ν μ

/-- The element `P_x` of half of the elliptic Hall algebra: the multiple
`(q - 1) (1 - t) / (-t)^N` of the generator `u_(N,M)` for `x = (N, M)` with `N > 0`, and
`± u_(0,k) + (q t)^k / ((q^k - 1) (t^k - 1))` for `x = (0, k)`, with the sign of `k`. -/
def slopeGenerator (x : Index) (hx : 0 ≤ (x : ℤ × ℤ).1) : nonnegative q⁻¹ t :=
  let N := (x : ℤ × ℤ).1
  let k := (x : ℤ × ℤ).2
  if N = 0 then
    Int.sign k • nonnegativeU q⁻¹ t x hx +
      algebraMap K _ ((q * t) ^ k / ((q ^ k - 1) * (t ^ k - 1)))
  else ((q - 1) * (1 - t) / (-t) ^ N) • nonnegativeU q⁻¹ t x hx

end FurtherNotions.HilbertAction

end
