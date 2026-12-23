import Canon.AlgebraicTopology.Quasicategory.Straightening
import Canon.Lemmas.SSet.RealizationComponents
import Mathlib.Analysis.Convex.Contractible

/-!
# Finite spaces are closed under homotopy equivalence

A finite space may be replaced by any space homotopy equivalent to it. So the real line, being
contractible, underlies an object of `BordSpaces`.

## Main results

* `isFiniteSpace_of_homotopyEquiv`: finiteness is invariant under homotopy equivalence.
* `exists_bordSpaces_carrier_real`: the real line underlies an object of `BordSpaces`.
-/

universe u

open CategoryTheory Opposite Simplicial

namespace FoundationalLemmas.Straightening

/-- A space homotopy equivalent to a finite space is finite. -/
theorem isFiniteSpace_of_homotopyEquiv {S T : TopCat.{u}} (e : ContinuousMap.HomotopyEquiv T S)
    (h : S.IsFiniteSpace) : T.IsFiniteSpace :=
  let ⟨K, hK, ⟨f⟩⟩ := h
  ⟨K, hK, ⟨e.trans f⟩⟩

/-- A contractible space is finite, by way of the realization of `Δ[0]`. -/
theorem isFiniteSpace_of_contractibleSpace (T : TopCat.{u}) [ContractibleSpace T] :
    T.IsFiniteSpace :=
  have := SSet.contractibleSpace_toTop_stdSimplex.{u} 0
  ⟨Δ[0], inferInstance, ContractibleSpace.hequiv _ _⟩

/-- The real line underlies an object of `BordSpaces`. -/
theorem exists_bordSpaces_carrier_real : ∃ B : BordSpaces.{0}, B.carrier = TopCat.of ℝ :=
  ⟨⟨TopCat.of ℝ, isFiniteSpace_of_contractibleSpace _⟩, rfl⟩

end FoundationalLemmas.Straightening
