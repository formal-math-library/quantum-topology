/-
The closed part of an open–closed conformal field theory.
-/
import Canon.Lemmas.ChainFactorization.ClosedSector.SeveralCircles

/-!
# The closed part of an open–closed theory

The boundary types without open boundaries span a full subcategory of `OC^d_Λ` that is closed under
disjoint union.  The restriction `j^* Φ` of an open–closed theory to it is a theory, and over a
field its homology at `C` circles is the `C`th tensor power of that at one.

* `FurtherTheory.Costello.closedInclusion`: the inclusion `j`.
* `FurtherTheory.Costello.closedPart`: the functor `j^*`.
* `FurtherTheory.Costello.nonempty_homology_closedPart`: the values of `j^* Φ`.
-/

universe w u

noncomputable section

namespace FurtherTheory.Costello

open CategoryTheory ChainFactorization ChainFactorization.ClosedSector DGSymmetricMonoidalCategory

section Ring

variable (K : Type w) [Field K] [CharZero K] (d : ℤ) (L : Type u)

/-- The objects of `OC^d_Λ` without open boundaries. -/
def hasNoOpen : ObjectProperty (OpenClosed K d L) := fun X => X.boundary.numOpen = 0

variable {K d L} in
theorem hasNoOpen_tensorObj (X Y : OpenClosed K d L) (hX : hasNoOpen K d L X)
    (hY : hasNoOpen K d L Y) : hasNoOpen K d L (tensorObj (R := K) X Y) :=
  show X.boundary.numOpen + Y.boundary.numOpen = 0 by rw [hX, hY]

instance closedDisjointUnion :
    DGSymmetricMonoidalCategory K (hasNoOpen K d L).FullSubcategory :=
  fullDGSymmetricMonoidal _ hasNoOpen_tensorObj

/-- The inclusion of the closed boundary types. -/
def closedInclusion :
    DGSymmetricMonoidalFunctor K (hasNoOpen K d L).FullSubcategory (OpenClosed K d L) :=
  fullInclusion _ hasNoOpen_tensorObj

theorem isHSplit_closedInclusion : (closedInclusion K d L).IsHSplit :=
  isHSplit_fullInclusion _ hasNoOpen_tensorObj

end Ring

variable (K : Type u) [Field K] [CharZero K] (d : ℤ) (L : Type u)

/-- The restriction of open–closed theories to the closed boundary types. -/
abbrev closedPart :
    OpenClosedTCFT K d L ⥤ FieldTheory.{u, u, u, u} K (hasNoOpen K d L).FullSubcategory :=
  restrictTheory (closedInclusion K d L) (isHSplit_closedInclusion K d L)

variable {K d L}

/-- The closed part of a theory has the tensor powers of the homology of one circle as values; at no
circles the theory must not be acyclic. -/
theorem nonempty_homology_closedPart (Φ : OpenClosedTCFT K d L) (C : ℕ)
    (hC : C = 0 → HasUnitHomology Φ.functor (closedCircles K d L 0)) (n : ℤ) :
    Nonempty ((valueComplex ((closedPart K d L).obj Φ).functor
        ⟨closedCircles K d L C, rfl⟩).homology n ≅
      (chainTensorPower (homologyComplex
        (valueComplex Φ.functor (closedCircles K d L 1))) C).X n) :=
  (value_iso_chainTensorPower Φ.property (c := closedCircles K d L)
    (closedIso_of_boundaryIso (BoundaryIso.refl _)) closedIso_tensorObj_closedCircles
    ((hasHomology_homology _ _).congr fun m =>
      (nonempty_valueComplex_homology_iso (closedCircles K d L 1) m).map Iso.symm) C hC).1 n

end FurtherTheory.Costello

end
