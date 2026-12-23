import Canon.LanglandsStatement.SatakeFunctor.SatakeMap

/-!
# The values of a Satake functor

A Satake functor is a map with the values of one that is fully faithful on the representations at
one moving point.  Over a smooth projective curve the values suffice
(`SatakeTheory.isSatakeMap_of_hasSatakeValues`).

## Main results

* `LanglandsStatement.IsSatakeMap.hasSatakeValues`, `LanglandsStatement.HasSatakeValues.isSatakeMap`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial DerivedGeometry

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ}
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- Satake functors have these properties. -/
theorem IsSatakeMap.hasSatakeValues (h : IsSatakeMap P Pd η S) : HasSatakeValues P Pd η S :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- A map with these properties is a Satake functor if it is fully faithful on representations. -/
theorem HasSatakeValues.isSatakeMap (h : HasSatakeValues P Pd η S)
    (hS : IsFullyFaithfulOnRepresentations η S) : IsSatakeMap P Pd η S :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, hS⟩

end LanglandsStatement
