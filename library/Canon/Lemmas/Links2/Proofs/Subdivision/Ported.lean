/-
The homotopy to barycentric subdivision of the ported proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.Subdivision.LinearChain
import Canon.Lemmas.Links2.Proofs.Subdivision.Singular
import Canon.Lemmas.Port.Topology.SingularHomology.SmallChains

/-!
# The homotopy to barycentric subdivision in the ported proofs

The ported proofs on singular homology have the identity simplex of a standard simplex as an affine
chain, and a homotopy on singular chains from the identity to the barycentric subdivision.  The
first is the official identity simplex.  The second is not the official homotopy: it vanishes on
points, where the official one takes the constant edge.  The two differ by degenerate simplices.

## Main results

* `Published2.Links.Subdivision.idAffine_eq`: the identity simplices agree.
* `Published2.Links.Subdivision.exists_ported_chainHomotopy_zero_ne`: the homotopies are different.
* `Published2.Links.Subdivision.subdivisionHomotopy_sub_ported_chainHomotopy_mem`: they differ by
  degenerate simplices.
-/

noncomputable section

open Opposite Simplicial Finsupp Published2.Links.SingularHomology

namespace Published2.Links.Subdivision

/-- The **identity simplex** of the standard simplex of dimension `k`, as an affine chain of the
ported proofs, is the official one as a linear chain. -/
theorem idAffine_eq (k : ℕ) : Port.idAffine k = LinearChain.identity k :=
  rfl

/-- The homotopies on affine chains of the two sets of proofs agree. -/
theorem ported_subdivisionHomotopy_eq (n k : ℕ) :
    Port.subdivisionHomotopy n k = Canon.subdivisionHomotopy n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine TupleComplex.hom_ext fun w => ?_
    rw [Port.subdivisionHomotopy, Canon.subdivisionHomotopy, ih, subdivideAffine_eq,
      AffineChains.subdivideAffine_eq]
    rfl

/-- The homotopies on singular chains of the two sets of proofs agree. -/
theorem ported_chainHomotopy_eq (X : Type) [TopologicalSpace X] (k : ℕ) :
    Port.chainHomotopy X k = Canon.chainHomotopy X k := by
  rw [Port.chainHomotopy, ported_subdivisionHomotopy_eq]
  rfl

/-- The **homotopies to the subdivision** are different in dimension zero, for every nonempty space:
that of the ported proofs vanishes, the official one sends a point to the constant edge there. -/
theorem exists_ported_chainHomotopy_zero_ne (X : Type) [TopologicalSpace X] [Nonempty X] :
    ∃ c : Port.singularChains X 0, intEquiv X 1 (Port.chainHomotopy X 0 c) ≠
      SingularChain.subdivisionHomotopy ℤ X 0 (intEquiv X 0 c) := by
  rw [ported_chainHomotopy_eq]
  exact exists_chainHomotopy_zero_ne X

/-- In all dimensions the **homotopies to the subdivision** agree up to degenerate simplices: for
every singular chain the difference of the two values is a sum of degenerate simplices. -/
theorem subdivisionHomotopy_sub_ported_chainHomotopy_mem {X : Type} [TopologicalSpace X] {k : ℕ}
    (c : Port.singularChains X k) :
    (SingularChain.subdivisionHomotopy ℤ X k (intEquiv X k c) -
        intEquiv X (k + 1) (Port.chainHomotopy X k c) :
      (TopCat.toSSet.obj (TopCat.of X)) _⦋k + 1⦌ →₀ ℤ) ∈
      supported ℤ ℤ ((TopCat.toSSet.obj (TopCat.of X)).degenerate (k + 1)) := by
  rw [ported_chainHomotopy_eq]
  exact subdivisionHomotopy_sub_chainHomotopy_mem c

end Published2.Links.Subdivision
