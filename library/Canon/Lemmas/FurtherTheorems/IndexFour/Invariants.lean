import Canon.PrincipalGraph.Dynkin
import Canon.Subfactor.Extremal
import Canon.Subfactor.FactorPrincipalGraph
import Canon.Subfactor.HyperfiniteSubfactor
import Canon.Subfactor.StandardInvariantClass

/-!
# The standard invariants of index four with a given principal graph

Both halves of the count of subfactors of index four, for hyperfinite factors and for planar
algebras, come from one statement on standard invariants, which is named here.

## Main definitions

* `FurtherTheorems.IndexFour.HasInvariants`: a pointed graph is the principal graph of exactly `c`
  standard invariants of index four.
-/

open Subfactor

universe v w

namespace FurtherTheorems.IndexFour

/-- The pointed graph `Γ` is the principal graph of exactly `c` standard invariants of index four:
there are `c` extremal inclusions of hyperfinite factors of type II₁, of index four and with
principal graph `Γ`, no two with isomorphic standard invariants, and every extremal inclusion of
index four, hyperfinite or not, whose principal graph is `Γ` once the distinguished vertices are
forgotten, has the pointed graph `Γ` and the standard invariant of one of them. -/
def HasInvariants {V : Type} (Γ : PointedGraph V) (c : ℕ) : Prop :=
  ∃ (H : Fin c → Type) (_ : ∀ i, NormedAddCommGroup (H i)) (_ : ∀ i, InnerProductSpace ℂ (H i))
    (_ : ∀ i, CompleteSpace (H i)) (N M : ∀ i, VonNeumannAlgebra (H i)),
    (∀ i, IsExtremal (N i) (M i) ∧ (M i).IsHyperfiniteB ∧
      VonNeumannAlgebra.jonesIndex (N i) (M i) = 4 ∧
      VonNeumannAlgebra.IsPrincipalGraph (N i) (M i) Γ) ∧
    (∀ i j, HaveIsomorphicStandardInvariants (N i) (M i) (N j) (M j) → i = j) ∧
    ∀ (K : Type v) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (P Q : VonNeumannAlgebra K) (W : Type w) (Δ : PointedGraph W), IsExtremal P Q →
      VonNeumannAlgebra.jonesIndex P Q = 4 → VonNeumannAlgebra.IsPrincipalGraph P Q Δ →
      Δ.UnderlyingIsomorphic Γ →
        Δ.Isomorphic Γ ∧ ∃ i, HaveIsomorphicStandardInvariants P Q (N i) (M i)

end FurtherTheorems.IndexFour
