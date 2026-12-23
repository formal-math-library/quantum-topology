/-
The holonomy of a path transport: the version of the proofs and the official one.
-/
import Canon.Lemmas.FiniteGauge.HolonomyCount
import Canon.Published2.PathTransport.Holonomy

/-!
# The holonomy of a path transport

The proofs use the homomorphism `PathTransport.holonomyHom` from Mathlib's fundamental group that
sends the class of a loop to the inverse of its transport.  The official holonomy sends the class to
the transport itself and is a homomorphism from the opposite group.

## Main result

* `Published2.Links.PathTransport.holonomy_op`: the two have inverse values.
-/

namespace Published2.Links.PathTransport

universe u v

variable {X : Type u} [TopologicalSpace X] {G : Type v} [Group G]

/-- **The official holonomy** has the inverse values of the homomorphism of the proofs. -/
theorem holonomy_op (τ : PathTransport X G) (x : X) (c : FundamentalGroup X x) :
    Published2.PathTransport.holonomy τ x (MulOpposite.op c) = (τ.holonomyHom x c)⁻¹ := by
  obtain ⟨p⟩ := c
  exact (inv_inv (τ.toFun p)).symm

end Published2.Links.PathTransport
