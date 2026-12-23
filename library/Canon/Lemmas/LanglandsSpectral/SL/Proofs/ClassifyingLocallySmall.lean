import Canon.Bridge.Proofs.InfinityCat.Representability.SpacesOpposite
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Limits
import Canon.Lemmas.DerivedGeometry.BaseChange.AffineSlices
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.ClassifyingArtin
import Canon.Lemmas.InfinityCat.Subdiagram.Products
import Canon.Lemmas.LanglandsSpectral.SL.LocallySmallPoints
import Canon.RingTheory.HopfAlgebra.Radical

/-!
# The points of a classifying stack are locally small

Animated algebras are a full part of the functors from a small category to spaces, so they have
small fillers.  The classifying stack of an affine group of finite type has affine diagonal, so
the slices of its points are affine and its points have small fillers too.

## Main results

* `LanglandsSpectral.hasSmallFillers_animatedAlgebras`
* `LanglandsSpectral.hasSmallFillers_points_classifyingStack`
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat DerivedGeometry

noncomputable section

namespace LanglandsSpectral

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

/-- Animated algebras have small fillers. -/
theorem hasSmallFillers_animatedAlgebras (k : Type u) [CommRing k] :
    InfinityCat.HasSmallFillers.{u} (animatedAlgebras k : SSet.{u + 1}) :=
  ((hasSmallFillers_of_hasSmallSimplices (hasSmallSimplices_simplicialNerve _)).functors
    (CoherentNerve.Subdiagram.small_opIndex _)).fullSubcomplex _

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}

/-- A classifying stack of an affine group of finite type has affine slices of points. -/
theorem isAffineMorphism_forget_points_classifyingStack [Algebra.FiniteType k H]
    (hη : IsClassifyingStack k H η) (z : Z.points _⦋0⦌) :
    IsAffineMorphism (altSlice.forget (SSet.const z : Δ[0] ⟶ Z.points)) :=
  Prestack.isAffineMorphism_forget_points (isEquivalence_toAnimated k)
    (hasAffineDiagonal_of_isClassifyingStack hη) z

/-- **The points of a classifying stack have small fillers**, for a group of finite type. -/
theorem hasSmallFillers_points_classifyingStack [Algebra.FiniteType k H]
    (hη : IsClassifyingStack k H η) :
    InfinityCat.HasSmallFillers.{u} (Prestack.points Z : SSet.{u + 1}) :=
  have := animatedAlgebras.quasicategory k
  hasSmallFillers_of_affineSlices (hasSmallFillers_animatedAlgebras k) Z.property
    (isAffineMorphism_forget_points_classifyingStack hη)

end LanglandsSpectral

end
