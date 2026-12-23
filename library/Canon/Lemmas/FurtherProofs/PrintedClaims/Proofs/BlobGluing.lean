/-
The gluing formula for the blob complex, as printed.
-/
import Canon.ChainFactorization.GluingFormula.Proofs
import Canon.Lemmas.FurtherNotions.BlobComplex.Proofs.Existence

/-!
# The gluing formula for the blob complex as printed

The printed claim is about one A∞ `1`-category and two modules over it: their composition and their
actions are gluing, and homeomorphisms of intervals act on them through the action of
homeomorphisms on the blob complex.  So this action has to exist.

## Main results

* `FurtherProofs.blobComplex_gluingFormula`: the printed claim.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open ChainFactorization PLBlob PLBlob.LocalRelations FurtherNotions.BlobComplex
open StatementNotions.ChainPairing

universe w

noncomputable section

namespace FurtherProofs

/-- **The gluing formula for the blob complex** (Morrison and Walker).  Let `W` be `M` and `M'`
glued along a manifold `Y` in their boundaries, possibly with boundary, and let `c` be a boundary
condition on `W` that splits along the boundary of `Y`.  The chains on homeomorphisms act on the
blob complexes.

1. The blob complexes of the cylinders `Y × J`, with the product of the restriction of `c` to the
   boundary of `Y` on their sides, form a disk-like A∞ `1`-category: the composition is gluing, and
   the homeomorphisms of intervals act through those of the cylinders.
2. The blob complexes of `M` and of `M'` with collars `Y × J`, and with the restrictions of `c` on
   the rest of the boundary, form a right and a left module over it: the category acts by gluing,
   and the homeomorphisms of intervals act through those of these manifolds.
3. The blob complex of `W` with boundary condition `c` is homotopy equivalent to the tensor product
   of these modules.

The category and the modules are unique up to homotopy, see `BlobCategory.unique`,
`BlobCategory.right_unique` and `BlobCategory.left_unique`.  A disk-like `n`-category enters through
its fields and local relations, and these are defined on unoriented piecewise-linear manifolds, both
as in the source; the dimension is `n + 1`. -/
theorem blobComplex_gluingFormula {K : Type w} [Field K] {n : ℕ} {S : SystemOfFields (n + 1)}
    (U : LocalRelations S K) {M M' W : Manifold (n + 1)} {Y : Manifold n} (G : GluedAlong M M' Y W)
    (c : S.SplitBoundaryValue G) :
    (∀ (X : Manifold (n + 1)) (C : Set (S.Field X.boundary)),
      ∃ e : homeoChains K X X 1 ⊗ U.blobComplex C ⟶ U.blobComplex C,
        IsCoherentAction (A := .mk (homeoChains K X X 1)) e ∧
          ExtendsHomeoAction U e) ∧
      Nonempty (U.BlobCategory c.corner) ∧ ∀ A : U.BlobCategory c.corner,
        Nonempty (A.RightModule G.left c.left) ∧ Nonempty (A.LeftModule G.right c.right) ∧
          ∀ (R : A.RightModule G.left c.left) (L : A.LeftModule G.right c.right),
            Nonempty (HomotopyEquiv (U.blobComplex {c.value}) (BlobCategory.tensorProduct R L)) :=
  ⟨exists_homeoAction U, gluingFormula_proved U G c⟩

end FurtherProofs

end
