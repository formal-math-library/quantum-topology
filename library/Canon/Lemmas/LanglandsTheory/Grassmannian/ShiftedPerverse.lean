import Canon.LanglandsStatement.SatakeFunctor.GrassmannianValue

/-!
# Sheaves that are perverse on the Grassmannian after a shift

The values of a Satake functor on `n + 1` points are the `(n + 1)`-fold suspensions of perverse
sheaves on the Beilinson–Drinfeld Grassmannian, since the dualising sheaf of the power of the curve
is that of a perverse one.

## Main definitions

* `LanglandsStatement.perverseShift`: the shift.
* `LanglandsStatement.IsShiftedPerverse`: sheaves that are perverse after it.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial DerivedGeometry

namespace LanglandsStatement

/-- The shift that puts the structure crystal of a smooth space of dimension `n + 1` into the
heart. -/
def perverseShift (n : ℕ) : ℤ :=
  -(n + 1 : ℤ)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {n : ℕ} [CharZero k]

/-- The pullback to the Grassmannian of `n + 1` points is perverse after the shift by
`-(n + 1)`. -/
def IsShiftedPerverse [SmoothOfRelativeDimension 1 X.hom] [IsAlgClosed k]
    (M : (localHeckeSheaves k H X) _⦋0⦌)
    (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n))) : Prop :=
  ∃ N, InfinityCat.IsShift _ (perverseShift n) (grassmannianRestriction M hM) N ∧
    IsPerverseOnGrassmannian N

end LanglandsStatement

end
