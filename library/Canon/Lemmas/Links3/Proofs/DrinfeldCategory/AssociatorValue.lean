import Canon.Lemmas.Links3.Proofs.Associator.DrinfeldSeries
import Canon.Lie.LegPair
import Canon.Other.Proofs.FiniteType.DrinfeldQuantization.QuasiHopf

/-!
# The value of an associator at a tensor

The proofs about the Drinfeld category take the value `Φ(ℏt₁₂, ℏt₂₃)` of a series in two variables
at a tensor `t` in `g ⊗ g`. It is the official value `Associator.eval Φ t₁₂ t₂₃`.

## Main results

* `Published3.Links.DrinfeldCategory.associatorAt_eq_eval`: the two values agree.
-/

universe u

open scoped TensorProduct

namespace Published3.Links.DrinfeldCategory

open UniversalEnvelopingAlgebra (legPair)

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- The two notations for a tensor placed in two factors agree. -/
theorem placeTwo_eq_legPair {n : ℕ} (i j : Fin n) (t : g ⊗[k] g) :
    Canon.FiniteType.EnvelopingPower.placeTwo i j t = legPair k g n i j t :=
  rfl

/-- **Value at a tensor.** The value `Φ(ℏt₁₂, ℏt₂₃)` of the proofs is the official one. -/
theorem associatorAt_eq_eval (t : g ⊗[k] g) (Φ : Canon.FreeSeries k (Fin 2)) :
    Canon.FiniteType.associatorAt t Φ =
      Associator.eval (freeSeriesEquiv k _ Φ) (legPair k g 3 0 1 t) (legPair k g 3 1 2 t) := by
  ext n
  rw [Associator.coeff_eval]
  exact PowerSeries.coeff_mk n _

end Published3.Links.DrinfeldCategory
