import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.FurtherTheory.RightAdjointValue.Laws
import Canon.Lemmas.InfinityCat.Operators.TensorIso

/-!
# Integral transforms of isomorphic sheaves

The transform of a sheaf `s` is the value of a right adjoint at a tensor product of the pullback of
`s` with a kernel.  It depends only on the isomorphism class of `s`, and a sheaf isomorphic to such a
value is one.

## Main results

* `InfinityCat.Operators.isTensorOf_app_of_iso`.
* `InfinityCat.Operators.isRightAdjointValueAt_of_iso`.
* `DerivedGeometry.Prestack.isTensorOf_and_isRightAdjointValueAt_of_iso`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat MonoidalCategory

namespace InfinityCat.Operators

variable {C : SymmetricMonoidalInfinityCategory.{u}} {A B : SSet.{u}}

/-- A tensor product with the value of a functor depends on the class of the argument alone. -/
theorem isTensorOf_app_of_iso {F : A ⟶ underlying C.proj} {x x' : A _⦋0⦌}
    {y t : (underlying C.proj : SSet.{u}) _⦋0⦌} (i : hoObj x ≅ hoObj x')
    (h : IsTensorOf C.proj ![(F.app _ x).1, y.1] t.1) :
    IsTensorOf C.proj ![(F.app _ x').1, y.1] t.1 := by
  obtain ⟨e⟩ := isTensorOf_pair_iff.1 h
  exact isTensorOf_pair_iff.2 ⟨e ≪≫ whiskerRightIso
    ((underlyingToColours C).mapIso ((hoFunctor.map F).toFunctor.mapIso i)) _⟩

/-- An object isomorphic to a value of a right adjoint is a value. -/
theorem isRightAdjointValueAt_of_iso [Quasicategory B] {F : (underlying C.proj : SSet.{u}) ⟶ B}
    {b : B _⦋0⦌} {x x' : (underlying C.proj : SSet.{u}) _⦋0⦌} (i : hoObj x ≅ hoObj x')
    (h : IsRightAdjointValueAt F b x) : IsRightAdjointValueAt F b x' := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory (underlying C.proj : SSet.{u}) := quasicategory_fibre C.proj (NFin.pt 1)
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso i
  exact FurtherTheory.RightAdjointValue.of_isInvertibleEdge h he

end InfinityCat.Operators

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y W U : Prestack k}

/-- The value of a right adjoint of `g^*` at a tensor product of `f^* s` with a kernel depends on
the classes of `s` and of the value alone. -/
theorem isTensorOf_and_isRightAdjointValueAt_of_iso {f : U ⟶ Y} {g : U ⟶ W}
    {P t : (QCoh U : SSet.{u + 1}) _⦋0⦌} {s s' : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    {d d' : (QCoh W : SSet.{u + 1}) _⦋0⦌} (i : hoObj s ≅ hoObj s') (j : hoObj d ≅ hoObj d')
    (h : IsTensorOf (qcohProj U) ![((underlyingPullback f).app _ s).1, P.1] t.1)
    (h' : IsRightAdjointValueAt (underlyingPullback g) t d) :
    IsTensorOf (qcohProj U) ![((underlyingPullback f).app _ s').1, P.1] t.1 ∧
      IsRightAdjointValueAt (underlyingPullback g) t d' := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have := (isSymmetricMonoidal_qcohProj hq U).isCoCartesianFibration.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (QCoh U : SSet.{u + 1}) := quasicategory_fibre (qcohProj U) _
  exact ⟨Operators.isTensorOf_app_of_iso
      (C := ⟨_, qcohProj U, isSymmetricMonoidal_qcohProj hq U⟩) i h,
    Operators.isRightAdjointValueAt_of_iso
      (C := ⟨_, qcohProj W, isSymmetricMonoidal_qcohProj hq W⟩) j h'⟩

end DerivedGeometry.Prestack
