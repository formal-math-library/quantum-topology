/-
Line bundles on the stack of bundles whose powers are inverse to determinant bundles.
-/
import Canon.ClassicalLanglands.BasicLineBundle

/-!
# Roots of determinant bundles

The ample generators on the stack of bundles of a simple simply connected group are roots of
determinant bundles.  This property makes sense for any form on the Lie algebra of any affine group,
and it is the one that the construction of the line bundles starts from.

## Main definitions

* `FurtherNotions.IsDeterminantRoot C b L`: the powers of the line bundle `L` are inverse to normalised
  determinants of cohomology.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands

namespace FurtherNotions

/-- The line bundle `L` on the stack of `G`-bundles on `C` is a **root of determinant bundles** for
the form `b`: for every representation `V` with trace form `m • b` the power `L^{⊗ m}` is inverse to
the normalised determinant of cohomology. -/
def IsDeterminantRoot {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
    (C : Over (Spec (CommRingCat.of k)))
    (b : LinearMap.BilinForm k (HopfAlgebra.PointDerivation k H))
    (L : StackModule
      (Bun.toBase (C := C) (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))) :
    Prop :=
  L.IsLineBundle ∧ ∀ (V : FDComod.{u, u} k H) (m : ℕ), V.traceForm = m • b →
    Nonempty ((L.tensorPow m).tensor
        (Bun.normalisedDet V (Scheme.Modules.structureModule C.left)) ≅
      StackModule.const _ (Scheme.Modules.structureModule (Spec (CommRingCat.of k))))

end FurtherNotions
