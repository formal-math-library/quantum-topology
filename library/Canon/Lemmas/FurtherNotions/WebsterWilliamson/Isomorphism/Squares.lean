import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Adjunction
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.ClosedExact
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Derived

/-!
# The extensions and the closed complements in equivalent categories

Let two functors correspond to each other under equivalences of abelian categories. Then so do their
adjoints, the full subcategories of the objects that they annihilate, and the derived functors.

## Main definitions

* `FurtherNotions.WebsterWilliamson.rightAdjointSquare`,
  `FurtherNotions.WebsterWilliamson.leftAdjointSquare`: the adjoints.
* `FurtherNotions.WebsterWilliamson.kernelMap`: the equivalence of the closed complements.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_rightAdjoint_square`: the derived functors.
-/

open CategoryTheory Functor Limits DerivedCategory
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B'] {T : A ⥤ B}
  {T' : A' ⥤ B'} {L : A ⥤ A'} {L' : B ⥤ B'} (α : L ⋙ T' ≅ T ⋙ L')

/-- The composites of functors that correspond to each other. -/
def compSquare {A₁ B₁ : Type*} [Category* A₁] [Category* B₁] {T₁ : A₁ ⥤ B₁} {M : A' ⥤ A₁}
    {M' : B' ⥤ B₁} (β : M ⋙ T₁ ≅ T' ⋙ M') : (L ⋙ M) ⋙ T₁ ≅ T ⋙ L' ⋙ M' :=
  isoWhiskerLeft L β ≪≫ isoWhiskerRight α M'

/-- The right adjoints of functors that correspond to each other. -/
def rightAdjointSquare [T.IsEquivalence] [T'.IsEquivalence] [L.IsLeftAdjoint] [L'.IsLeftAdjoint] :
    L.rightAdjoint ⋙ T ≅ T' ⋙ L'.rightAdjoint :=
  asIso (mateEquiv (.ofIsLeftAdjoint L) (.ofIsLeftAdjoint L') (.mk _ _ _ _ α.inv)).natTrans

/-- The left adjoints of functors that correspond to each other. -/
def leftAdjointSquare [T.IsEquivalence] [T'.IsEquivalence] [L.IsRightAdjoint]
    [L'.IsRightAdjoint] : L.leftAdjoint ⋙ T ≅ T' ⋙ L'.leftAdjoint :=
  (asIso ((mateEquiv (.ofIsRightAdjoint L) (.ofIsRightAdjoint L')).symm
    (.mk _ _ _ _ α.hom)).natTrans).symm

section Kernel

variable [HasZeroMorphisms A'] [HasZeroMorphisms B'] [T'.PreservesZeroMorphisms]

/-- The objects that a functor annihilates, for functors that correspond to each other. -/
def kernelMap : L.kernel.FullSubcategory ⥤ L'.kernel.FullSubcategory :=
  L'.kernel.lift (L.kernel.ι ⋙ T) fun X ↦ (T'.map_isZero X.property).of_iso (α.app X.obj).symm

variable [T'.IsEquivalence]

include α in
/-- The objects that a functor annihilates correspond to each other. -/
theorem inverseImage_kernel : L'.kernel.inverseImage T = L.kernel :=
  funext fun X ↦ propext ⟨fun h ↦ (IsZero.iff_id_eq_zero _).2 (T'.map_injective
    ((IsZero.of_iso h (α.app X)).eq_of_src (T'.map (𝟙 _)) (T'.map 0))),
      fun h ↦ (T'.map_isZero h).of_iso (α.app X).symm⟩

instance [T.IsEquivalence] : (kernelMap α).IsEquivalence :=
  _root_.WebsterWilliamson.ObjectProperty.isEquivalence_lift T (inverseImage_kernel α) _

end Kernel

variable [Abelian A] [Abelian B] [Abelian A'] [Abelian B'] [HasDerivedCategory A]
  [HasDerivedCategory B] [HasDerivedCategory A'] [HasDerivedCategory B'] [T.Additive] [T'.Additive]

/-- Exact functors that correspond to each other, on complexes. -/
def derivedSquare [PreservesFiniteLimits T] [PreservesFiniteColimits T] [PreservesFiniteLimits T']
    [PreservesFiniteColimits T'] [L.Additive] [L'.Additive] [PreservesFiniteLimits L]
    [PreservesFiniteColimits L] [PreservesFiniteLimits L'] [PreservesFiniteColimits L'] :
    L.mapDerivedPlus ⋙ T'.mapDerivedPlus ≅ T.mapDerivedPlus ⋙ L'.mapDerivedPlus :=
  (mapDerivedPlusComp _ _).symm ≪≫ NatIso.mapDerivedPlus α ≪≫ mapDerivedPlusComp _ _

variable [T.IsEquivalence] [T'.IsEquivalence]

include α in
/-- The derived functors of the right adjoints of functors that correspond to each other. -/
theorem nonempty_rightAdjoint_square [EnoughInjectives A'] [EnoughInjectives B']
    [EnoughInjectives A] [L.IsLeftAdjoint] [L'.IsLeftAdjoint] [L.rightAdjoint.Additive]
    [L'.rightAdjoint.Additive] :
    Nonempty (L.rightAdjoint.rightDerivedFunctorPlus ⋙ T.mapDerivedPlus ≅
      T'.mapDerivedPlus ⋙ L'.rightAdjoint.rightDerivedFunctorPlus) :=
  have := (Adjunction.ofIsLeftAdjoint L').rightAdjoint_preservesLimits
  nonempty_rightDerived_mapDerivedPlus_iso (rightAdjointSquare α) fun X _ ↦
    (T'.asEquivalence.map_injective_iff X).2 ‹_›

/-- The exact left adjoints of functors that correspond to each other, on complexes. -/
def derivedLeftAdjointSquare [L.IsRightAdjoint] [L'.IsRightAdjoint]
    [L.leftAdjoint.Additive] [L'.leftAdjoint.Additive] [PreservesFiniteLimits L.leftAdjoint]
    [PreservesFiniteColimits L.leftAdjoint] [PreservesFiniteLimits L'.leftAdjoint]
    [PreservesFiniteColimits L'.leftAdjoint] :
    L.leftAdjoint.mapDerivedPlus ⋙ T.mapDerivedPlus ≅
      T'.mapDerivedPlus ⋙ L'.leftAdjoint.mapDerivedPlus :=
  derivedSquare (leftAdjointSquare α)

end FurtherNotions.WebsterWilliamson
