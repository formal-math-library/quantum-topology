import Canon.Lemmas.Algebra.Homology.BifunctorColimits
import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.DerivedRightAdjoint
import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.LeftAdjoint
import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.Complexes
import Mathlib.CategoryTheory.Localization.Monoidal.Braided
import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# Derived tensor products and internal Homs

Let `C` be an abelian category with a symmetric tensor product that commutes with coproducts, and
let tensor products of complexes in `C` preserve quasi-isomorphisms. Then the derived category of
`C` is symmetric monoidal. If `C` is a Grothendieck abelian category in which tensor products are
exact and commute with colimits, then the derived category has internal Homs.

## Main definitions and results

* `DerivedTensor.monoidalCategory`, `DerivedTensor.symmetricCategory`: the tensor product.
* `DerivedTensor.braidedQ`: the functor from complexes to the derived category is braided.
* `DerivedTensor.complexClosed`, `DerivedTensor.monoidalClosed`: internal Homs.
* `DerivedTensor.bijective_comp_ev`: the internal Hom into a K-injective complex of injective
  objects is computed by complexes.
-/

universe t w v u

open CategoryTheory Limits MonoidalCategory DerivedCategory

noncomputable section

namespace DerivedTensor

variable (C : Type u) [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [SymmetricCategory C] [∀ X : C, PreservesColimitsOfSize.{0, 0} ((curriedTensor C).obj X)]
  [HasColimitsOfSize.{0, 0} C]

/-- The tensor product of complexes. -/
@[implicit_reducible]
def complexMonoidal : MonoidalCategory (CochainComplex C ℤ) :=
  HomologicalComplex.monoidalCategory C (ComplexShape.up ℤ)

attribute [local instance] complexMonoidal

/-- The tensor product of complexes is symmetric. -/
@[implicit_reducible]
def complexSymmetric : SymmetricCategory (CochainComplex C ℤ) :=
  ComplementaryLemmas.TensorComplexes.complexSymmetric

attribute [local instance] complexSymmetric

section Derived

variable [(HomologicalComplex.quasiIso C (ComplexShape.up ℤ)).IsMonoidal] [HasDerivedCategory.{w} C]

/-- The tensor product of the derived category. -/
@[implicit_reducible]
def monoidalCategory : MonoidalCategory (DerivedCategory C) :=
  inferInstanceAs (MonoidalCategory (LocalizedMonoidal (Q (C := C))
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) (Iso.refl _)))

attribute [local instance] monoidalCategory

/-- The derived tensor product is symmetric. -/
@[implicit_reducible]
def symmetricCategory : SymmetricCategory (DerivedCategory C) :=
  inferInstanceAs (SymmetricCategory (LocalizedMonoidal (Q (C := C))
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) (Iso.refl _)))

attribute [local instance] symmetricCategory

/-- The functor from complexes to the derived category is braided. -/
@[implicit_reducible]
def braidedQ : (Q (C := C)).Braided :=
  inferInstanceAs (Localization.Monoidal.toMonoidalCategory (Q (C := C))
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) (Iso.refl _)).Braided

end Derived

variable {C} [IsGrothendieckAbelian.{t} C] (K : CochainComplex C ℤ)

/-- Tensoring with a complex has a right adjoint. -/
theorem isLeftAdjoint_tensorLeft [∀ X : C, PreservesColimitsOfSize.{t, t} (tensorRight X)] :
    (tensorLeft K).IsLeftAdjoint := by
  have : LocallySmall.{t} (CochainComplex C ℤ) := IsGrothendieckAbelian.locallySmall
  have (J) [Category J] (X : C) : PreservesColimitsOfShape J ((curriedTensor C).flip.obj X) :=
    inferInstanceAs (PreservesColimitsOfShape J (tensorRight X))
  have : PreservesColimitsOfSize.{t, t} (tensorRight K) :=
    ⟨HomologicalComplex.preservesColimitsOfShape_map₂_flip (curriedTensor C) K⟩
  have := isLeftAdjoint_of_isGrothendieckAbelian.{t} (tensorRight K)
  exact Functor.isLeftAdjoint_of_iso (BraidedCategory.tensorLeftIsoTensorRight K).symm

/-- Tensoring with a complex preserves monomorphisms. -/
theorem preservesMonomorphisms_tensorLeft [∀ X : C, (tensorRight X).PreservesMonomorphisms] :
    (tensorLeft K).PreservesMonomorphisms := by
  have : (tensorRight K).PreservesMonomorphisms :=
    ⟨fun f _ ↦ HomologicalComplex.mono_map₂_flip_map (curriedTensor C) K f fun p q ↦
      inferInstanceAs (Mono ((tensorRight (K.X q)).map (f.f p)))⟩
  exact Functor.PreservesMonomorphisms.of_iso (BraidedCategory.tensorLeftIsoTensorRight K).symm

variable [∀ X : C, PreservesColimitsOfSize.{t, t} (tensorRight X)]

variable (C) in
/-- Complexes have internal Homs. -/
@[implicit_reducible]
def complexClosed : MonoidalClosed (CochainComplex C ℤ) where
  closed K :=
    have := isLeftAdjoint_tensorLeft K
    ⟨(tensorLeft K).rightAdjoint, .ofIsLeftAdjoint _⟩

attribute [local instance] complexClosed monoidalCategory symmetricCategory braidedQ

variable [(HomologicalComplex.quasiIso C (ComplexShape.up ℤ)).IsMonoidal] [HasDerivedCategory.{w} C]
  [∀ X : C, (tensorRight X).PreservesMonomorphisms]

/-- The internal Hom of complexes into a K-injective complex of injective objects is an internal Hom
in the derived category. -/
theorem bijective_comp_ev {I : CochainComplex C ℤ} [I.IsKInjective] (hI : ∀ n, Injective (I.X n))
    (N : DerivedCategory C) : Function.Bijective fun f : N ⟶ Q.obj ((ihom K).obj I) ↦
      Q.obj K ◁ f ≫ Functor.LaxMonoidal.μ Q K _ ≫ Q.map ((ihom.ev K).app I) :=
  have := preservesMonomorphisms_tensorLeft K
  CochainComplex.bijective_comp_counit (Functor.Monoidal.commTensorLeft Q K) (ihom.adjunction K)
    hI N

variable (C) in
/-- The derived category has internal Homs. -/
@[implicit_reducible]
def monoidalClosed : MonoidalClosed (DerivedCategory C) where
  closed K :=
    have : (tensorLeft K).IsLeftAdjoint := by
      have := preservesMonomorphisms_tensorLeft (Q.objPreimage K)
      have := CochainComplex.isLeftAdjoint_derived
        (Functor.Monoidal.commTensorLeft Q (Q.objPreimage K)) (ihom.adjunction _)
      exact Functor.isLeftAdjoint_of_iso ((tensoringLeft _).mapIso (Q.objObjPreimageIso K))
    ⟨(tensorLeft K).rightAdjoint, .ofIsLeftAdjoint _⟩

end DerivedTensor
