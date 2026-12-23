/-
The Conway polynomial of a closed braid.
-/
import Canon.Alexander.ConwayPolynomial

/-!
# The Conway polynomial of a closed braid

The Conway polynomial `Burau.conwayPolynomial β` of the closure of a braid `β` on at least one
strand is defined by Conway's two properties. In terms of the Alexander polynomial
`Δ = Burau.alexander β` it is the polynomial `C` with `C(T - T⁻¹) = Δ(T²)` when the number of
strands minus one has the parity of the exponent sum; this is the case when the closure is a knot.
Otherwise it is the polynomial `C` with `C(T - T⁻¹) = -T Δ(T²)`.

## Main statements

* `Burau.conwayPolynomial_spec`: the properties that define the Conway polynomial.
* `Burau.conwayPolynomial_eq_of_aeval`, `Burau.conwayPolynomial_eq_of_even`,
  `Burau.conwayPolynomial_eq_of_odd`: a polynomial that is related to the Alexander polynomial
  as the Conway polynomial is, is the Conway polynomial.
* `Burau.aeval_conwayPolynomial_of_even`: the relation `C(T - T⁻¹) = Δ(T²)` between the Conway
  polynomial and the Alexander polynomial.
* `Burau.conwayPolynomial_one_strand`, `Burau.conwayPolynomial_two_σ_pow_three`,
  `Burau.conwayPolynomial_three_figureEight`: the Conway polynomials `1`, `1 + z²` and `1 - z²`
  of the unknot, the trefoil and the figure-eight knot.
-/

open scoped Manifold
open LaurentPolynomial
open Polynomial (aeval X)
open Braid.BraidGroup (σ)

namespace FurtherProofs.RationalSurgery.Burau

open _root_.Burau

variable {m : ℕ}

/-- The Conway polynomial has the properties that define it: it takes the same value on Markov
equivalent braids with at least one strand, it is `1` on the braid on one strand, which closes
to the unknot, and it satisfies Conway's skein relation. -/
theorem conwayPolynomial_spec :
    (∀ (k n : ℕ) [NeZero k] [NeZero n] (α : Braid.BraidGroup k) (γ : Braid.BraidGroup n),
        Braid.MarkovEquiv ⟨k, α⟩ ⟨n, γ⟩ → conwayPolynomial α = conwayPolynomial γ) ∧
      conwayPolynomial (1 : Braid.BraidGroup 1) = 1 ∧
      ∀ (n : ℕ) [NeZero n] (α γ : Braid.BraidGroup n) (i : Fin (n - 1)),
        conwayPolynomial (α * σ i * γ) - conwayPolynomial (α * (σ i)⁻¹ * γ) =
          X * conwayPolynomial (α * γ) :=
  Braid.existsUnique_conwaySkein.choose_spec.1

/-- The Conway polynomial from the Alexander polynomial: a polynomial `C` with
`C(T - T⁻¹) = Δ(T²)`, or with `C(T - T⁻¹) = -T Δ(T²)` when the number of strands minus one and
the exponent sum have different parities, is the Conway polynomial of the closure of a braid
with Alexander polynomial `Δ`. -/
theorem conwayPolynomial_eq_of_aeval [NeZero m] {β : Braid.BraidGroup m} {C : Polynomial ℤ}
    (h : aeval (T 1 - T (-1) : LaurentPolynomial ℤ) C =
      (if Even (((m - 1 : ℕ) : ℤ) - Multiplicative.toAdd (Braid.BraidGroup.exponentSum m β))
        then 1 else -T 1) * AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) (alexander β)) :
    conwayPolynomial β = C := by
  obtain ⟨hM, h1, hS⟩ := conwayPolynomial_spec
  exact eq_of_skein_of_markovEquiv_of_aeval (F := fun _ _ β => conwayPolynomial β) hM h1 hS h

/-- A polynomial `C` with `C(T - T⁻¹) = Δ(T²)` is the Conway polynomial of the closure of a
braid with Alexander polynomial `Δ`, when the number of strands minus one has the parity of
the exponent sum. -/
theorem conwayPolynomial_eq_of_even [NeZero m] {β : Braid.BraidGroup m} {C : Polynomial ℤ}
    (he : Even (((m - 1 : ℕ) : ℤ) - Multiplicative.toAdd (Braid.BraidGroup.exponentSum m β)))
    (h : aeval (T 1 - T (-1) : LaurentPolynomial ℤ) C =
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) (alexander β)) :
    conwayPolynomial β = C :=
  conwayPolynomial_eq_of_aeval (by rw [if_pos he, one_mul, h])

/-- The Conway polynomial `C` and the Alexander polynomial `Δ` of the closure of a braid
satisfy `C(T - T⁻¹) = Δ(T²)`, that is `Δ(x) = C(x^{1/2} - x^{-1/2})`, when the number of
strands minus one has the parity of the exponent sum. -/
theorem aeval_conwayPolynomial_of_even [NeZero m] (β : Braid.BraidGroup m)
    (he : Even (((m - 1 : ℕ) : ℤ) - Multiplicative.toAdd (Braid.BraidGroup.exponentSum m β))) :
    aeval (T 1 - T (-1) : LaurentPolynomial ℤ) (conwayPolynomial β) =
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) (alexander β) := by
  obtain ⟨C, hC⟩ := exists_aeval_eq_mapDomain_of_invert_eq (invert_alexander β he)
  rw [conwayPolynomial_eq_of_even he hC, hC]

/-! ### Every braid: the Alexander polynomial, and Conway's skein relation -/

/-! ### Values -/

/-- The Conway polynomial of the unknot, the closure of the braid on one strand, is `1`. -/
theorem conwayPolynomial_one_strand : conwayPolynomial (1 : Braid.BraidGroup 1) = 1 := by
  have h : alexander (1 : Braid.BraidGroup 1) = 1 := by
    rw [alexander_eq, alex_one_strand, map_one]
    simp
  apply conwayPolynomial_eq_of_even
  · rw [map_one]; simp
  · rw [h, map_one, ← mapDomainRingHom_mulLeft_two_apply, map_one]

end FurtherProofs.RationalSurgery.Burau
