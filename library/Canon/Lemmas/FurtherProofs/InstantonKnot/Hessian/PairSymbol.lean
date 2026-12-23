/-
The symbol of the extended Hessian on the pairs with imaginary values.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Extended
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Resolvent

/-!
# The symbol of the extended Hessian

On the pairs of a section and a one-form with imaginary values the extended Hessian of the
Chern-Simons function has a skew symbol of Dirac type.

## Main definition

* `FurtherProofs.InstantonKnot.pairSymbol`: the symbol.

## Main results

* `FurtherProofs.InstantonKnot.inner_pairSymbol`: it is skew.
* `FurtherProofs.InstantonKnot.isDiracSymbol_pairSymbol`: it is of Dirac type.
-/

open scoped Quaternion RealInnerProductSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The symbol of the extended Hessian. -/
def pairSymbol (i : Fin 3) :
    pairsIn imaginary (valuesIn 3 imaginary) →L[ℝ] pairsIn imaginary (valuesIn 3 imaginary) :=
  (hessianSymbol ℍ[ℝ] i).restrict (QuaternionBundle.hessianSymbol_mem i)

/-- The symbol is skew. -/
theorem inner_pairSymbol (i : Fin 3) (p q : pairsIn imaginary (valuesIn 3 imaginary)) :
    ⟪pairSymbol i p, q⟫ = -⟪p, pairSymbol i q⟫ :=
  inner_hessianMap i p.1 q.1

/-- **The symbol is of Dirac type.** -/
theorem isDiracSymbol_pairSymbol :
    PropertyP.IsDiracSymbol (V := pairsIn imaginary (valuesIn 3 imaginary))
      (W := pairsIn imaginary (valuesIn 3 imaginary)) pairSymbol := by
  have h (i j : Fin 3) (p : pairsIn imaginary (valuesIn 3 imaginary)) :
      pairSymbol i (pairSymbol j p) + pairSymbol j (pairSymbol i p) =
        (if i = j then (-2 : ℝ) else 0) • p := Subtype.ext (hessianMap_hessianMap i j p.1)
  exact isDiracSymbol_of_skew inner_pairSymbol h

end FurtherProofs.InstantonKnot
