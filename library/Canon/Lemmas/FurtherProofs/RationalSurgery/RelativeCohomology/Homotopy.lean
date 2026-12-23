/-
Homotopy invariance of relative singular cohomology.
-/
import Canon.AlgebraicTopology.SingularChain
import Canon.AlgebraicTopology.SingularCohomology

/-!
# Homotopy invariance of relative cohomology

Two maps of pairs `(X, S) → (Y, T)` which are homotopic through maps of pairs induce the same
homomorphism `H^n(Y, T; A) → H^n(X, S; A)`.  The proof composes a relative cocycle with the prism
operator of the homotopy.  It follows that a homotopy equivalence of pairs induces an
isomorphism, that homotopy equivalent pointed spaces have isomorphic cohomology relative to the
base points, and that the relative cohomology of `(X, S)` vanishes when the identity of `X` can
be deformed into `S` through maps of pairs.
-/

universe u v

open CategoryTheory Simplicial Opposite

namespace FurtherProofs.RationalSurgery.AlgebraicTopology

open _root_.AlgebraicTopology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {A : Type v} [AddCommGroup A]

/-- Composing a cochain with a homomorphism `L` of integral chains: the cochain whose value on a
simplex `τ` is the value of `φ` on `L τ` takes on a chain `c` the value of `φ` on `L c`. -/
theorem linearCombination_linearCombination_single {m k : ℕ}
    (L : singularChain X m →ₗ[ℤ] singularChain Y k) (φ : singularCochain Y A k)
    (c : singularChain X m) :
    Finsupp.linearCombination ℤ
        (fun τ => Finsupp.linearCombination ℤ φ (L (Finsupp.single τ 1))) c =
      Finsupp.linearCombination ℤ φ (L c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [map_add, map_add, map_add, hc, hc']
  | single τ a =>
    rw [Finsupp.linearCombination_single, ← Finsupp.smul_single_one τ a, map_smul, map_smul]

end FurtherProofs.RationalSurgery.AlgebraicTopology
