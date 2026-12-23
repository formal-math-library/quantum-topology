/-
Conformal nets of factors of type I.
-/
import Canon.Lemmas.ConformalNet.Dual.Adjunctions
import Canon.Lemmas.FurtherNotions.ConformalNets.FiniteNet
import Canon.Lemmas.FurtherNotions.ConformalNets.TypeOneIndex

/-!
# Conformal nets of factors of type I

A conformal net whose algebras are factors of type I is finite, so it is fully dualisable.

## Main results

* `FurtherNotions.ConformalNets.isFullyDualizable_of_isTypeI`: full dualizability.
-/

open ConformalNet

namespace FurtherNotions.ConformalNets

variable {A : Net}

/-- **A conformal net whose algebras are factors of type I is fully dualisable.** -/
theorem isFullyDualizable_of_isTypeI (hA : A.IsConformal) (hI : ∀ I, (A.alg I).alg.IsTypeI) :
    A.IsFullyDualizable := by
  obtain ⟨T, τ, r, s, a₁, a₂, -, hr, hs, hrD, hsD, h₁, h₂⟩ :=
    hA.exists_adjunctions (isFinite_of_isTypeI hA hI)
  exact ⟨T, T, τ, τ.swap, r, s, s, r, a₁, a₂, a₂, a₁, hr, hs, hrD, hsD, hsD, hrD, h₁, h₂, h₂, h₁⟩

end FurtherNotions.ConformalNets
