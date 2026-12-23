import Canon.Lemmas.LanglandsStatement.Whittaker.CompactFree
import Canon.Lemmas.LanglandsStatement.Whittaker.StructureSheafPerfect

/-!
# The structure sheaf of affine space is a compact D-module

So de Rham cohomology on affine space commutes with direct sums.

## Main results

* `AffineDModule.factorsFiniteSums_structureSheaf`: compactness.
-/

noncomputable section

open CategoryTheory CategoryTheory.Triangulated.CompactThick DerivedCategory

universe u

namespace AffineDModule

variable {k : Type u} [Field k] {n : ℕ}

/-- Every map in the derived category from the structure sheaf of affine space to a coproduct
factors through finitely many summands. -/
theorem factorsFiniteSums_structureSheaf
    [HasDerivedCategory.{u} (ModuleCat.{u} (WeylAlgebra k (Fin n)))] :
    factorsFiniteSums.{u} (DerivedCategory (ModuleCat.{u} (WeylAlgebra k (Fin n))))
      (Q.obj ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
        (structureSheaf k (Fin n)))) :=
  structureSheaf_mem _ factorsFiniteSums_free

end AffineDModule
