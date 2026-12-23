import Canon.Lemmas.ClassicalLanglands.Differential.Constants
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Horizontal functions on a connected smooth affine variety

A function with zero differential on an integral algebra over an algebraically closed field of
characteristic zero is constant. When the differentials are spanned by coordinates, it is enough
that the coordinate derivatives vanish. This is the top degree of de Rham cohomology with supports
on a smooth irreducible stratum.

## Main results

* `Semipurity.exists_algebraMap_eq_of_D_eq_zero`: zero differential makes a function constant.
* `Semipurity.exists_algebraMap_eq_of_forall_derivation_eq_zero`: so do vanishing coordinate
  derivatives.
-/

namespace Semipurity

variable {k A : Type*} [Field k] [IsAlgClosed k] [CharZero k] [CommRing A] [IsDomain A]
  [Algebra k A]

open KaehlerDifferential in
/-- A function with zero differential on an integral algebra is a constant. -/
theorem exists_algebraMap_eq_of_D_eq_zero {a : A} (ha : D k A a = 0) :
    ∃ c : k, algebraMap k A c = a := by
  obtain ⟨c, hc⟩ := KaehlerDifferential.exists_algebraMap_eq_of_D_eq_zero
    (k := k) (x := algebraMap A (FractionRing A) a)
    (by rw [← map_D k k, ha, map_zero])
  refine ⟨c, IsFractionRing.injective A (FractionRing A) ?_⟩
  rw [← hc, ← IsScalarTower.algebraMap_apply]

/-- If a basis of the differentials is given by derivations, a function killed by all of them is a
constant. -/
theorem exists_algebraMap_eq_of_forall_derivation_eq_zero {ι : Type*}
    (b : Module.Basis ι A (KaehlerDifferential k A)) {a : A}
    (ha : ∀ i, b.coord i (KaehlerDifferential.D k A a) = 0) :
    ∃ c : k, algebraMap k A c = a :=
  exists_algebraMap_eq_of_D_eq_zero (b.forall_coord_eq_zero_iff.1 ha)

end Semipurity
