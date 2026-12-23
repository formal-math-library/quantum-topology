/-
The formulas of the fixed-point expansion and of the invariant of a torus knot for any scalars.
-/
import Canon.AlgebraicGeometry.HilbertScheme.FixedPoints
import Canon.EllipticHall.MacdonaldRepresentation
import Canon.SymmetricFunction.ModifiedMacdonald

/-!
# Sums over fixed points at any scalars

The proofs of `Lemmas/EllipticHall` compute with the sums over the fixed points without regard to
the independence of the parameters, to the coprimality of the vector and to the uniqueness of the
representation.

## Main definitions

* `EllipticHall.FixedPoint.IsFixedPointExpansion`: a combination of modified Macdonald functions.
* `EllipticHall.FixedPoint.IsHilbertSchemeInvariant`: the sum over the fixed points of `n` boxes.
-/

noncomputable section

namespace EllipticHall.FixedPoint

open HallAlgebra SymmetricFunction

variable {K : Type*} [Field K] [CharZero K]

/-- The symmetric function `f` is the combination `∑ c_μ H̃_μ(q, t)` of modified Macdonald
functions. -/
def IsFixedPointExpansion (q t : K) (f : MvPolynomial ℕ K) (c : YoungDiagram →₀ K) : Prop :=
  ∃ H : YoungDiagram → MvPolynomial ℕ K,
    (∀ μ ∈ c.support, IsModifiedMacdonald q t μ (H μ)) ∧ f = c.sum fun μ a => a • H μ

/-- The polynomial `HS` is the sum over the fixed points of `n` boxes for the symmetric function
`φ ((q - 1) ρ(u_(n,m)) 1)`. -/
def IsHilbertSchemeInvariant (q t : K)
    (ρ : nonnegative q⁻¹ t →ₐ[K] Module.End K (MvPolynomial ℕ K)) (n : ℕ) (m : ℤ) (hn : 0 < n)
    (HS : Polynomial K) : Prop :=
  let x : Index := ⟨((n : ℤ), m), fun h => hn.ne' (by simpa using congrArg Prod.fst h)⟩
  IsMacdonaldRepresentation q⁻¹ t ρ ∧
    ∃ c : YoungDiagram →₀ K, (∀ μ ∈ c.support, μ.cells.card = n) ∧
      IsFixedPointExpansion q t
        (powerSumScaling (fun k => (1 - t⁻¹ ^ k)⁻¹)
          ((q - 1) • ρ (nonnegativeU q⁻¹ t x (Int.natCast_nonneg n)) 1)) c ∧
      HS = HilbertScheme.exteriorEulerSeries q t c

end EllipticHall.FixedPoint

end
