import Canon.Lemmas.Cluster.LaurentPhenomenon.Semifield
import Canon.Published.Cluster.NormalizedCoefficients

/-!
# The coefficients of an exchange relation over a semifield

Let `P` be a semifield with the auxiliary addition `⊕`. The coefficients of the exchange relation
with coefficient `u` in `P` are described in two ways.

* `Published.Cluster.exchangeCoefficients u` is the pair `u / (1 ⊕ u)`, `1 / (1 ⊕ u)` in the integer
  group ring of `P`.
* `Cluster.SemifieldSeed.semifieldRule P` consists of the map `u ↦ u ⊕ 1` and of the inclusion `ψ` of
  `P` in the units of the group ring. An exchange relation is formed from such a rule `(h, ψ)` with
  the coefficients `ψ (u / h u)` and `ψ (1 / h u)`.

The two descriptions agree, and the rule is determined by the coefficients.

## Main results

* `Published.Links.ExchangeCoefficients.eq_semifieldRule_iff`: a rule is the rule of the semifield
  exactly when it gives the exchange coefficients.
* `Published.Links.ExchangeCoefficients.binom_semifieldRule`: the right hand side of the exchange
  relation of the semifield.
-/

open Cluster.LaurentPhenomenon Cluster.SemifieldSeed

namespace Published.Links.ExchangeCoefficients

variable {P : Type*} [ClusterAlgebra.CoefficientSemifield P]

/-- The exchange coefficients `Published.Cluster.exchangeCoefficients` are the coefficients given by
the rule `Cluster.SemifieldSeed.semifieldRule`. -/
theorem exchangeCoefficients_eq (u : P) :
    Cluster.exchangeCoefficients u =
      (((semifieldRule P).ψ (u * ((semifieldRule P).h u)⁻¹) : MonoidAlgebra ℤ P),
        ((semifieldRule P).ψ ((semifieldRule P).h u)⁻¹ : MonoidAlgebra ℤ P)) := by
  change (MonoidAlgebra.of ℤ P (u / (1 + u)), MonoidAlgebra.of ℤ P (1 / (1 + u))) =
    (MonoidAlgebra.of ℤ P (u * (u + 1)⁻¹), MonoidAlgebra.of ℤ P (u + 1)⁻¹)
  rw [add_comm, div_eq_mul_inv, one_div]

/-- **The two descriptions of the exchange coefficients.** A coefficient rule `R` over the group ring
of a semifield `P` is the rule `Cluster.SemifieldSeed.semifieldRule P` exactly when the coefficients
that it gives are the exchange coefficients `Published.Cluster.exchangeCoefficients`. -/
theorem eq_semifieldRule_iff (R : CoeffRule P (MonoidAlgebra ℤ P)) :
    R = semifieldRule P ↔ ∀ u : P, Cluster.exchangeCoefficients u =
      ((R.ψ (u * (R.h u)⁻¹) : MonoidAlgebra ℤ P), (R.ψ (R.h u)⁻¹ : MonoidAlgebra ℤ P)) := by
  refine ⟨?_, fun hR => ?_⟩
  · rintro rfl u
    exact exchangeCoefficients_eq u
  · have h (u : P) := Prod.ext_iff.1 ((exchangeCoefficients_eq u).symm.trans (hR u))
    have h₁ (u : P) : (semifieldRule P).ψ (u * ((semifieldRule P).h u)⁻¹) =
        R.ψ (u * (R.h u)⁻¹) := Units.ext (h u).1
    have h₂ (u : P) : (semifieldRule P).ψ ((semifieldRule P).h u)⁻¹ = R.ψ (R.h u)⁻¹ :=
      Units.ext (h u).2
    have hψ : R.ψ = (semifieldRule P).ψ := MonoidHom.ext fun u => by
      have := h₁ u
      rw [map_mul, map_mul, h₂ u] at this
      exact (mul_right_cancel this).symm
    have hh : R.h = (semifieldRule P).h := funext fun u => by
      have := congrArg Units.val (h₂ u)
      rw [hψ] at this
      exact (inv_injective (MonoidAlgebra.of_injective this)).symm
    obtain ⟨h', _, ψ', _⟩ := R
    obtain rfl : h' = _ := hh
    obtain rfl : ψ' = _ := hψ
    rfl

/-- The right hand side of the exchange relation with coefficient `u` and column `v` that is formed
from the rule `Cluster.SemifieldSeed.semifieldRule`: the monomials of the positive part and of the
negative part of `v`, with the exchange coefficients of `u`. -/
theorem binom_semifieldRule {n m : Type*} (u : P) (v : n ⊕ m → ℤ) :
    binom (semifieldRule P) u v =
      .single (posPart' v) (Cluster.exchangeCoefficients u).1 +
        .single (posPart' (-v)) (Cluster.exchangeCoefficients u).2 := by
  rw [exchangeCoefficients_eq, binom]

end Published.Links.ExchangeCoefficients
