import Canon.Lemmas.Gauge.NahmPole.Symbol
import Canon.Published2.NahmPole.LinearizationSymbol

/-!
# The symbol of the linearised Kapustin–Witten equations

`KapustinWitten.linearisationSymbol` is the symbol for one-forms with values in a real vector space,
and `Published2.NahmPole.linearizationSymbol` that for values in an algebra.

## Main results

* `Published2.Links.NahmPole.linearisationSymbol_eq`: they agree for values in an algebra.
* `Published2.Links.NahmPole.linearizationSymbol_comp`: for values in a vector space they agree
  after any linear map to an algebra.
-/

open KapustinWitten

namespace Published2.Links.NahmPole

variable {𝔸 V : Type*} [Ring 𝔸] [Module ℝ 𝔸] [AddCommGroup V] [Module ℝ V]
  (g : Matrix (Fin 4) (Fin 4) ℝ) (ξ : Fin 4 → ℝ)

/-- The two symbols of the linearised Kapustin–Witten equations agree for one-forms with values in
an algebra, for all Gram matrices and covectors. -/
theorem linearisationSymbol_eq (p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) :
    linearisationSymbol g ξ p = Published2.NahmPole.linearizationSymbol g ξ p :=
  rfl

/-- For one-forms with values in a real vector space the two symbols agree after any linear map of
this space to an algebra, for example an injective one. -/
theorem linearizationSymbol_comp (f : V →ₗ[ℝ] 𝔸) (p : (Fin 4 → V) × (Fin 4 → V)) :
    Published2.NahmPole.linearizationSymbol g ξ ((f ∘ p.1, f ∘ p.2) : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) =
      ((fun μ ν => f ((linearisationSymbol g ξ p).1 μ ν)), f (linearisationSymbol g ξ p).2.1,
        f (linearisationSymbol g ξ p).2.2) :=
  map_linearisationSymbol f g ξ p

end Published2.Links.NahmPole
