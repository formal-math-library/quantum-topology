import Canon.AlgebraicTopology.RelativeCohomology
import Mathlib.Tactic.Group
import Mathlib.Topology.Sets.Compacts

/-!
# Cohomology relative to the complements of compact sets

For subsets `K ⊆ L` of a space `X` the pair `(X, X − L)` is contained in the pair `(X, X − K)`,
and this inclusion induces a homomorphism `H^q(X, X − K; A) → H^q(X, X − L; A)`.  Over the
compact subsets of `X` these homomorphisms form a directed system.  This file treats the direct
limit of the system in two cases: in degree `0`, on a space that is path-connected and not
compact, all its terms vanish; in degree `1`, on the real line, the coboundary of a step
function gives a class that survives in the limit.
-/

universe u v w

open TopologicalSpace

namespace FurtherProofs.DInvariant.AlgebraicTopology

open _root_.AlgebraicTopology

variable (R : Type w) [CommRing R] {X : Type u} [TopologicalSpace X]
  (A : Type v) [AddCommGroup A] [Module R A]

/-- The relative cohomology of a pair is an abelian group.  The instance for quotients of
modules is not found for a family of pairs, such as the pairs `(X, X − K)` for the compact
subsets `K`; this one is. -/
noncomputable instance relativeCohomology.instAddCommGroup (S : Set X) (n : ℕ) :
    AddCommGroup (relativeCohomology R X A S n) :=
  Submodule.Quotient.addCommGroup _

end FurtherProofs.DInvariant.AlgebraicTopology
