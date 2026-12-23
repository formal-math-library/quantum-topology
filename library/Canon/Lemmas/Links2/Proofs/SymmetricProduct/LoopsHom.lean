import Canon.Lemmas.FloerApplications.Sutured.TupleLoops
import Canon.Published2.SymmetricProduct.Loops

/-!
# Loops of tuples in symmetric products

The proofs send a tuple of classes of loops to the class of the loop of unordered tuples. This is
the official homomorphism `Published2.SymmetricProduct.loopsHom`, for every space and every tuple of
base points.

## Main result

* `loopsHom_eq`
-/

namespace Published2.Links.SymmetricProduct

/-- The homomorphism from tuples of loops to loops of the symmetric product that the proofs use is
the official one. -/
theorem loopsHom_eq {S : Type*} [TopologicalSpace S] {d : ℕ} (o : Fin d → S) :
    FarFloer.TupleLoops.loopsHom o = Published2.SymmetricProduct.loopsHom o :=
  rfl

end Published2.Links.SymmetricProduct
