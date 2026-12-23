/-
The value of a path transport with values in the signs on a closed curve.
-/
import Canon.FundamentalGroup.FreeLoop
import Canon.Topology.PathTransport

/-!
# Signs of closed curves

A path transport with values in the signs is a double cover.  On a closed curve, a union of finitely
many disjoint circles, it has a value, the product of its values on the circles.  Two closed curves
have the same class modulo two if all double covers have the same values on them.

## Main definitions

* `InstantonKnot.HasSign ρ w ε`: the transport `ρ` has the value `ε` on the closed curve `w`.
-/

open Set Topology

namespace FurtherProofs.InstantonKnot

/-- The set `w` is a union of finitely many disjoint circles, and the product of the transports `ρ`
along them is `ε`. -/
def HasSign {Y : Type*} [TopologicalSpace Y] (ρ : PathTransport Y ℤˣ) (w : Set Y) (ε : ℤˣ) : Prop :=
  ∃ (n : ℕ) (c : Fin n → C(Circle, Y)), (∀ k, IsEmbedding (c k)) ∧
    (Pairwise fun k l => Disjoint (range (c k)) (range (c l))) ∧ w = ⋃ k, range (c k) ∧
      ∏ k, ρ.toFun (FundamentalGroup.circleLoop (c k)) = ε

end FurtherProofs.InstantonKnot
