/-
The properties of the expansion coefficients that the recursion for torus knots needs.
-/
import Canon.Lemmas.Homfly.TorusKnot.FramedProduct
import Canon.Lemmas.Homfly.TorusKnot.Structure

/-!
# Expansion data

`c g m K` stands for the coefficient of `ζ^m` of the one-variable function of genus `g` with the
further exponents `K`, in the coordinate `ζ = s V^(-f)`, and `ins g m K` for that of the same
function after the insertion of `log V`.  `IsExpansion` lists what the recursion needs of them:
the one-variable structure, the unstable terms and the insertion identity, which is the quadratic
loop equation as an identity of coefficients.

## Main definitions

* `Homfly.TorusKnot.IsExpansion`.
-/

noncomputable section

namespace Homfly.TorusKnot

open Filter TopologicalRecursion
open scoped Topology

/-- The coefficients `c` and `ins` satisfy the structure, the initial conditions and the insertion
identity of the connected invariants of a torus knot. -/
structure IsExpansion (f lam : ℂ) (c ins : ℕ → ℤ → List ℕ+ → ℂ) : Prop where
  /-- Stable coefficients come from vertex data. -/
  exists_data : ∀ (g : ℕ) (K : List ℕ+), 2 ≤ 2 * g + K.length →
    ∃ (N : ℕ) (a : Fin N → Polynomial ℂ) (p q j : Fin N → ℕ),
      residue (fun s => structureW (fun i => structurePoly (a i) (p i) (q i))
        (fun i => structureTerm lam (p i) (q i) (j i)) 0 s / s) 1 = 0 ∧
      (lam ≠ 0 → residue (fun s => structureW (fun i => structurePoly (a i) (p i) (q i))
        (fun i => structureTerm lam (p i) (q i) (j i)) 0 s / s) lam⁻¹ = 0) ∧
      ∀ m : ℤ,
        c g m K = residue (fun s => structureW (fun i => structurePoly (a i) (p i) (q i))
          (fun i => structureTerm lam (p i) (q i) (j i)) (f * m) s *
            vPow lam (f * m) s * (s ^ (m + 1))⁻¹) 0 ∧
        ins g m K = residue (fun s => (structureW
            (fun i => Polynomial.derivative (structurePoly (a i) (p i) (q i)))
            (fun i => structureTerm lam (p i) (q i) (j i)) (f * m) s +
          vLog lam s * structureW (fun i => structurePoly (a i) (p i) (q i))
            (fun i => structureTerm lam (p i) (q i) (j i)) (f * m) s) *
            vPow lam (f * m) s * (s ^ (m + 1))⁻¹) 0
  /-- The disc at positive exponents. -/
  one_point : ∀ m : ℤ, 0 < m →
    c 0 m [] = residue (fun s => vPow lam (f * m) s * (s ^ (m + 1))⁻¹) 0 / (f * m)
  /-- The disc has no other exponents. -/
  one_point_nonpos : ∀ m : ℤ, m ≤ 0 → c 0 m [] = 0
  /-- The annulus comes from a polynomial in `1 / s` that does not depend on the exponent. -/
  two_point : ∀ k : ℕ+, ∃ b : Polynomial ℂ, ∀ m : ℤ,
    c 0 m [k] = residue (fun s => b.eval s⁻¹ * vPow lam (f * m) s * (s ^ (m + 1))⁻¹) 0
  /-- The singular part of the annulus. -/
  two_point_nonpos : ∀ (k : ℕ+) (m : ℤ), m ≤ 0 →
    c 0 m [k] = if m = -((k : ℕ) : ℤ) then ((k : ℕ) : ℂ) else 0
  /-- Stable coefficients have positive exponents. -/
  stable_nonpos : ∀ (g : ℕ) (K : List ℕ+), 2 ≤ 2 * g + K.length →
    ∀ m : ℤ, m ≤ 0 → c g m K = 0
  /-- The exponents in `K` are unordered. -/
  perm : ∀ (g : ℕ) (m : ℤ) (K K' : List ℕ+), K.Perm K' → c g m K = c g m K'
  /-- The first exponent may change places with the others. -/
  swap : ∀ (g : ℕ) (i j : ℕ+) (K : List ℕ+),
    c g (i : ℕ) (j :: K) = c g (j : ℕ) (i :: K)
  /-- The insertion identity: in a product `c _ i A * c _ (m - i) B` only `i ≥ - ∑ K` and
  `m - i ≥ - ∑ K` occur, and in the term of lower genus only positive exponents. -/
  insertion : ∀ (g : ℕ) (K : List ℕ+), 2 ≤ 2 * g + K.length → ∀ m : ℤ,
    2 * ins g m K =
      ((splits K).map fun S => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal g,
        ∑ i ∈ Finset.Icc (-((K.map fun k => ((k : ℕ) : ℤ)).sum))
          (m + (K.map fun k => ((k : ℕ) : ℤ)).sum),
          c x.1 i S.1 * c x.2 (m - i) S.2).sum +
      (if g = 0 then 0 else ∑ i ∈ Finset.Icc 1 (m - 1), c (g - 1) i ((m - i).toNat.toPNat' :: K)) -
      if g = 1 ∧ K = [] ∧ m = 0 then 1 / 12 else 0

end Homfly.TorusKnot
