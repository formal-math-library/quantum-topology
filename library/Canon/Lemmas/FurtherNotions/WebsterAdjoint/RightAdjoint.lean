import Canon.Lemmas.FurtherNotions.WebsterAdjoint.FiniteDimension
import Canon.Lemmas.FurtherNotions.WebsterAdjoint.InfiniteDimension

/-!
# A cup without a right adjoint

For `𝔰𝔩₂` the cup with two ends of weight `2` has no right adjoint.

## Main results

* `FurtherNotions.WebsterAdjoint.isEmpty_adjunction_of_isCup`
-/

universe v

open CategoryTheory KLR QuantumGroup FoamCat.Webster

namespace FurtherNotions.WebsterAdjoint

/-- **A cup need not have a right adjoint.** For `𝔰𝔩₂` and two ends of weight `2` the module of the
ends has no finite projective resolution, so no functor back to the empty row is right adjoint to
the cup. -/
theorem isEmpty_adjunction_of_isCup {k : Type v} [Field k] {D : ℕ}
    {Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k}
    [Fact (IsParameterPolynomials (CartanDatum.typeA 1) Q)] {lam : Fin 2 → Fin 1 → ℕ}
    (hlam : lam = ![fun _ => 2, fun _ => 2])
    {Φ : Cat (CartanDatum.typeA 1) Q D (lam ∘ gapSkip (0 : Fin 1)) ⥤
      Cat (CartanDatum.typeA 1) Q D lam}
    (h : IsCup (CartanDatum.typeA 1) D Q [0] lam (0 : Fin 1) Φ)
    (R : Cat (CartanDatum.typeA 1) Q D lam ⥤
      Cat (CartanDatum.typeA 1) Q D (lam ∘ gapSkip (0 : Fin 1))) : IsEmpty (Φ ⊣ R) := by
  subst hlam
  refine ⟨fun a => ?_⟩
  obtain ⟨n, hn⟩ := exists_hasProjectiveDimensionLT_of_adjunction h a
  exact WebsterTwoTwo.not_hasProjectiveDimensionLT (by decide) n hn

end FurtherNotions.WebsterAdjoint
