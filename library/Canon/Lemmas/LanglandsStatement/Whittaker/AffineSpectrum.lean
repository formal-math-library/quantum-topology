import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Finiteness and separatedness of spectra over the base field

The spectrum of an algebra over `k` is separated over `Spec k`, and of finite type when the
algebra is.

## Main results

* `DerivedGeometry.locallyOfFiniteType_algSpec`;
* `DerivedGeometry.isSeparated_algSpec`.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry

namespace DerivedGeometry

variable {k : Type u} [Field k]

/-- The spectrum of an algebra of finite type is of finite type. -/
theorem locallyOfFiniteType_algSpec (A : CommAlgCat.{u} k) [Algebra.FiniteType k A] :
    LocallyOfFiniteType ((algSpec (CommRingCat.of k)).obj (op A)).hom := by
  change LocallyOfFiniteType (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k A)))
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.2 inferInstance

/-- The spectrum of an algebra is separated. -/
theorem isSeparated_algSpec (A : CommAlgCat.{u} k) :
    IsSeparated ((algSpec (CommRingCat.of k)).obj (op A)).hom :=
  inferInstanceAs (IsSeparated (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k A))))

end DerivedGeometry
