/-
The two members of a peripheral pair of a knot commute.
-/
import Canon.Knot.PeripheralPair

/-!
# The meridian and the longitude of a peripheral pair commute

A peripheral pair of a knot in the 3-sphere (`Knot.IsPeripheralPair`) consists of the classes of
two loops on one boundary torus of a tube of the knot, moved to a common base point.  The
fundamental group of a torus is abelian, so the two classes commute, and they define a
homomorphism from `ℤ × ℤ` to the group of the knot.

* `Knot.commute_of_isPeripheralPair`: the two members of a peripheral pair commute.
-/

open scoped Manifold
open Metric

namespace Knot

/-- The meridian and the longitude of a peripheral pair of a knot in the 3-sphere commute: they
are the classes of two loops on one boundary torus, moved along one path. -/
theorem commute_of_isPeripheralPair {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {x : K.complement} {μ ℓ : FundamentalGroup K.complement x} (h : IsPeripheralPair K μ ℓ) :
    Commute μ ℓ := by
  obtain ⟨T, -, -, γ, rfl, rfl⟩ := h
  exact (T.torus_commute 0 (T.torusLoop 0) (fun _ _ _ => rfl) 1 0 0 1).map
    (FundamentalGroup.fundamentalGroupMulEquivOfPath γ)

end Knot
