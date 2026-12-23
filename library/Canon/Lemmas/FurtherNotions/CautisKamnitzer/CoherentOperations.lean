/-
Twists, pullbacks and tensor products on bounded derived categories of coherent sheaves.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.DerivedTensorSymmetry
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullbackExternal
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullbackUnit
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientCoherent
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TensorUnit
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TwistAdd
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TwistDerivedTensor
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TwistPullback
import Canon.Lemmas.StatementNotions.EquivariantSheaf.CoherentPushforward

/-!
# Twists, pullbacks and tensor products on bounded derived categories

The laws of these operations on complexes of modules hold for complexes of coherent sheaves, which
lie fully faithfully among them.

## Main definitions

* `FurtherNotions.CautisKamnitzer.twistAddIso`, `twistZeroIso`
* `FurtherNotions.CautisKamnitzer.pullbackCompIso`, `pullbackIdIso`, `twistPullbackIso`
* `FurtherNotions.CautisKamnitzer.tensorSymmIso`, `tensorAssocIso`, `twistTensorIso`,
  `pullbackTensorIso`
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram

open FurtherTheory EquivariantSheaf

noncomputable section

namespace FurtherNotions.CautisKamnitzer

variable {P Q R : Type} [Preorder P] [Preorder Q] [Preorder R] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q} {Z : GradedRingDiagram R} [IsSmoothVariety X] [IsSmoothVariety Y]
  [IsSmoothVariety Z]

/-! ### Twists -/

/-- Twists add. -/
def twistAddIso {a b c : ℤ} (h : a + b = c) :
    (EquivariantSheaf.twist a : BoundedDerived X ⥤ _) ⋙ EquivariantSheaf.twist b ≅
      EquivariantSheaf.twist c :=
  Functor.fullyFaithfulCancelRight (toModules X)
    (Functor.isoWhiskerLeft (EquivariantSheaf.twist a) (twistToModules b) ≪≫
      Functor.isoWhiskerRight (twistToModules a) (X.derivedTwist (-b)) ≪≫
      Functor.isoWhiskerLeft (toModules X) (derivedTwistAddIso X (by omega)) ≪≫
      (twistToModules c).symm)

/-- The twist by zero changes nothing. -/
def twistZeroIso : (EquivariantSheaf.twist 0 : BoundedDerived X ⥤ _) ≅ 𝟭 _ :=
  Functor.fullyFaithfulCancelRight (toModules X)
    (twistToModules 0 ≪≫ Functor.isoWhiskerLeft (toModules X)
      (eqToIso (congrArg X.derivedTwist neg_zero) ≪≫ derivedTwistZeroIso X))

/-! ### Pullbacks -/

/-- The pullback along a composite is the composite of the pullbacks. -/
def pullbackCompIso (φ : Map X Y) (ψ : Map Y Z) :
    EquivariantSheaf.pullback ψ ⋙ EquivariantSheaf.pullback φ ≅
      EquivariantSheaf.pullback (φ.comp ψ) :=
  Functor.fullyFaithfulCancelRight (toModules X)
    (Functor.isoWhiskerLeft (EquivariantSheaf.pullback ψ) (pullbackToModules φ) ≪≫
      Functor.isoWhiskerRight (pullbackToModules ψ) (derivedPullback φ) ≪≫
      Functor.isoWhiskerLeft (toModules Z) (derivedPullbackCompIso φ ψ) ≪≫
      (pullbackToModules (φ.comp ψ)).symm)

/-- The pullback along the identity changes nothing. -/
def pullbackIdIso : EquivariantSheaf.pullback (Map.id X) ≅ 𝟭 _ :=
  Functor.fullyFaithfulCancelRight (toModules X)
    (pullbackToModules (Map.id X) ≪≫
      Functor.isoWhiskerLeft (toModules X) (derivedPullbackIdIso X))

/-- Pullbacks commute with twists. -/
def twistPullbackIso (φ : Map X Y) (k : ℤ) :
    EquivariantSheaf.twist k ⋙ EquivariantSheaf.pullback φ ≅
      EquivariantSheaf.pullback φ ⋙ EquivariantSheaf.twist k :=
  Functor.fullyFaithfulCancelRight (toModules X)
    (Functor.isoWhiskerLeft (EquivariantSheaf.twist k) (pullbackToModules φ) ≪≫
      Functor.isoWhiskerRight (twistToModules k) (derivedPullback φ) ≪≫
      Functor.isoWhiskerLeft (toModules Y) (derivedTwistPullbackIso φ (-k)) ≪≫
      (Functor.isoWhiskerRight (pullbackToModules φ) (X.derivedTwist (-k))).symm ≪≫
      (Functor.isoWhiskerLeft (EquivariantSheaf.pullback φ) (twistToModules k)).symm)

/-! ### Tensor products -/

/-- The tensor product of two complexes as a complex of modules. -/
def tensorObjToModules (K L : BoundedDerived X) : (toModules X).obj ((tensor L).obj K) ≅
    ((derivedTensor X).obj ((toModules X).obj K)).obj ((toModules X).obj L) :=
  (tensorToModules L).app K

/-- The tensor product is symmetric. -/
def tensorSymmIso (K L : BoundedDerived X) : (tensor L).obj K ≅ (tensor K).obj L :=
  (toModules X).preimageIso (tensorObjToModules K L ≪≫
    ((derivedTensorSymmetry X).app _).app _ ≪≫ (tensorObjToModules L K).symm)

/-- The tensor product is associative. -/
def tensorAssocIso (K L M : BoundedDerived X) :
    (tensor M).obj ((tensor L).obj K) ≅ (tensor ((tensor M).obj L)).obj K :=
  (toModules X).preimageIso (tensorObjToModules _ M ≪≫
    ((derivedTensor X).mapIso (tensorObjToModules K L)).app _ ≪≫
    (((derivedTensorAssoc X).app _).app _).app _ ≪≫
    ((derivedTensor X).obj _).mapIso (tensorObjToModules L M).symm ≪≫
    (tensorObjToModules K _).symm)

/-- A twist of one factor is a twist of the tensor product. -/
def twistTensorIso (L : BoundedDerived X) (k : ℤ) :
    EquivariantSheaf.twist k ⋙ tensor L ≅ tensor L ⋙ EquivariantSheaf.twist k :=
  Functor.fullyFaithfulCancelRight (toModules X)
    (Functor.isoWhiskerLeft (EquivariantSheaf.twist k) (tensorToModules L) ≪≫
      Functor.isoWhiskerRight (twistToModules k) ((derivedTensor X).flip.obj _) ≪≫
      Functor.isoWhiskerLeft (toModules X)
        (((flipFunctor _ _ _).mapIso (derivedTensorTwistLeftIso X (-k))).app _) ≪≫
      (Functor.isoWhiskerRight (tensorToModules L) (X.derivedTwist (-k))).symm ≪≫
      (Functor.isoWhiskerLeft (tensor L) (twistToModules k)).symm)

/-- The pullback of a tensor product is the tensor product of the pullbacks. -/
def pullbackTensorIso (φ : Map X Y) (K L : BoundedDerived Y) :
    (EquivariantSheaf.pullback φ).obj ((tensor L).obj K) ≅
      (tensor ((EquivariantSheaf.pullback φ).obj L)).obj ((EquivariantSheaf.pullback φ).obj K) :=
  (toModules X).preimageIso ((pullbackToModules φ).app _ ≪≫
    (derivedPullback φ).mapIso (tensorObjToModules K L) ≪≫
    ((derivedPullbackTensorIso φ).app _).app _ ≪≫
    ((derivedTensor X).mapIso ((pullbackToModules φ).app K).symm).app _ ≪≫
    ((derivedTensor X).obj _).mapIso ((pullbackToModules φ).app L).symm ≪≫
    (tensorObjToModules _ _).symm)

/-! ### Sheaves in one degree -/

section Single

variable (F : X.Modules) (hF : IsCoherent F)

/-- A sheaf in the degree `n`, twisted by `k`, as a complex of modules. -/
def ofSheafSingleIso (n k : ℤ) : (toModules X).obj (ofSheaf F hF n k) ≅
    (DerivedCategory.singleFunctor X.Modules n).obj ((X.twist (-k)).obj F) :=
  (twistToModules k).app _ ≪≫ (X.derivedTwist (-k)).mapIso
    (((isCoherent X).ι.mapDerivedCategorySingleFunctor n).app ⟨F, hF⟩) ≪≫
      (derivedTwistSingleIso X (-k) n).app F

/-- A sheaf in one degree, not twisted, as a complex of modules. -/
def ofSheafZeroIso (n : ℤ) : (toModules X).obj (ofSheaf F hF n 0) ≅
    (DerivedCategory.singleFunctor X.Modules n).obj F :=
  (toModules X).mapIso (twistZeroIso.app _) ≪≫
    ((isCoherent X).ι.mapDerivedCategorySingleFunctor n).app ⟨F, hF⟩

end Single

/-! ### The structure sheaf -/

variable (X) in
/-- The structure sheaf as an object of `D(X)`. -/
def structureSheaf : BoundedDerived X :=
  ofSheaf (unitSheaf X) (Subquotient.isCoherent_toModule (Subquotient.isQuasicoherent_unit X)) 0 0

/-- The structure sheaf as a complex of modules. -/
def structureSheafToModules : (toModules X).obj (structureSheaf X) ≅
    (DerivedCategory.singleFunctor X.Modules 0).obj (unitSheaf X) :=
  ofSheafZeroIso _ _ 0

/-- The structure sheaf pulls back to the structure sheaf. -/
def pullbackUnitIso (φ : Map X Y) :
    (EquivariantSheaf.pullback φ).obj (structureSheaf Y) ≅ structureSheaf X :=
  (toModules X).preimageIso ((pullbackToModules φ).app _ ≪≫
    (derivedPullback φ).mapIso structureSheafToModules ≪≫ derivedPullbackUnitIso φ ≪≫
    structureSheafToModules.symm)

/-- The structure sheaf is a unit of the tensor product. -/
def tensorUnitIso : tensor (structureSheaf X) ≅ 𝟭 _ :=
  Functor.fullyFaithfulCancelRight (toModules X) (tensorToModules (structureSheaf X) ≪≫
    Functor.isoWhiskerLeft (toModules X) ((derivedTensor X).flip.mapIso structureSheafToModules ≪≫
      (derivedTensorSymmetry X).symm.app _ ≪≫ derivedTensorUnitIso X))

end FurtherNotions.CautisKamnitzer

end
