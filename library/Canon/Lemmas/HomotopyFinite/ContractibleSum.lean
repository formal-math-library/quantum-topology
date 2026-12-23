import Canon.Lemmas.HomotopyFinite.Theory

/-!
# Weighted sums over contractible spaces

A contractible space has one component of weight one, so a weighted sum over it is a value.  This
is the case of the maps out of the empty manifold, on which the theory of a π-finite space has the
scalars as its functions.

## Main results

* `HomotopyFinite.weightSum_of_contractibleSpace`
* `HomotopyFinite.weightSum_emptyMaps`
-/

open Topology

namespace HomotopyFinite

variable {X K : Type*} {T : Type} [TopologicalSpace X] [TopologicalSpace T] [Field K]

/-- Over a contractible space the weighted sum of a function is its value. -/
theorem weightSum_of_contractibleSpace [ContractibleSpace X] (x : X) (φ : ZerothHomotopy X → K) :
    weightSum X φ = φ (ZerothHomotopy.mk x) := by
  rw [weightSum_of_pathConnected x, homotopyWeight_of_contractibleSpace, Rat.cast_one, one_mul]

/-- The weighted sum of a constant over the maps out of the empty manifold is the constant. -/
theorem weightSum_emptyMaps (m : ℕ) (a : K) :
    weightSum C((Unoriented.BordismB.ClosedManifold.empty m).carrier, T) (fun _ => a) = a :=
  weightSum_of_contractibleSpace default _

end HomotopyFinite
