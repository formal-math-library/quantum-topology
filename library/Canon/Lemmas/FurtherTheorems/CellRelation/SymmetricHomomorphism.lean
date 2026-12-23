/-
Symmetric monoidal homomorphisms lift along full relations between cells.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism
import Canon.Lemmas.Bicategory.SymBicatInverse
import Canon.Lemmas.FurtherTheorems.CellRelation.Homomorphism
import Canon.Lemmas.FurtherTheorems.CellRelation.Lift
import Canon.Lemmas.FurtherTheorems.CellRelation.MonoidalTransformation

/-!
# Lifting symmetric monoidal homomorphisms along a relation between cells

Let `N` and `N'` be symmetric monoidal bicategories, and let the cells of `N` be related to those of
`N'`, with the symmetric monoidal structures.  If the relation is full, then a symmetric monoidal
homomorphism `M → N'` lifts to `N` as soon as its values on objects do.  If the relation is full in
both directions, then two homomorphisms to `N` are equivalent if and only if related homomorphisms
to `N'` are.

## Main results

* `FurtherTheorems.CellRelation.exists_homomorphism`: the lift.
* `FurtherTheorems.CellRelation.isEquivalentTo_iff`: the equivalences.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory TensorComparison
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace FurtherTheorems.CellRelation

variable {M : SymMonBicat.{w, v, u}} {N : SymMonBicat.{w₁, v₁, u₁}} {N' : SymMonBicat.{w₂, v₂, u₂}}
  (R : CellRelation N.carrier N'.carrier)

/-- The relation respects the symmetric monoidal structures of `N` and `N'`. -/
class Symmetric : Prop extends
    R.Tensor N.monoidal.toTensorAssociator N'.monoidal.toTensorAssociator,
    R.Pentagonator N.monoidal.pentagonator N'.monoidal.pentagonator,
    R.Unit N.monoidal.tensorUnit N'.monoidal.tensorUnit,
    R.TwoUnitors N.monoidal.twoUnitors N'.monoidal.twoUnitors,
    R.Braided N.sylleptic.toBraidedMonoidalBicategory N'.sylleptic.toBraidedMonoidalBicategory,
    R.Syllepsis N.sylleptic.syllepsis N'.sylleptic.syllepsis

/-- Related symmetric monoidal homomorphisms: their pseudofunctors and the further cells of their
structures are related. -/
class Homomorphism (Z : SymmetricMonoidalHomomorphism M N)
    (Z' : SymmetricMonoidalHomomorphism M N') : Prop extends
    R.Functor Z.toPseudofunctor Z'.toPseudofunctor, R.Trans Z.χ.hom Z'.χ.hom where
  ι : R.Hom Z.ι.hom Z'.ι.hom
  ω (a b c : M.carrier) : R.Iso (Z.ω a b c) (Z'.ω a b c)
  γ (a : M.carrier) : R.Iso (Z.γ a) (Z'.γ a)
  δ (a : M.carrier) : R.Iso (Z.δ a) (Z'.δ a)
  u (a b : M.carrier) : R.Iso (Z.u a b) (Z'.u a b)

attribute [local instance] Functor.obj Functor.map Functor.map₂ Functor.mapId Functor.mapComp
  Trans.app Trans.naturality
  Tensor.obj Tensor.hom Tensor.cell Tensor.idIso Tensor.tensorator Tensor.assocApp Tensor.assocNat
  Tensor.assocInvApp Tensor.assocUnitIso Tensor.assocCounitIso
  Unit.unit Unit.lApp Unit.lNat Unit.rApp Unit.rNat Unit.rInvApp Unit.rCounitIso
  Pentagonator.app TwoUnitors.middleApp Braided.bApp Braided.bNat Braided.hexR Braided.hexS
  Syllepsis.fullTwistIso
  Homomorphism.ι Homomorphism.ω Homomorphism.γ Homomorphism.δ Homomorphism.u

instance [R.Symmetric] : R.symm.Symmetric := by
  have {a a'} [h : R.symm.Obj a' a] : R.Obj a a' := ⟨h.out⟩
  have {a b a' b'} {f : a ⟶ b} {f' : a' ⟶ b'} [h : R.symm.Hom f' f] : R.Hom f f' := ⟨h.out⟩
  have {a b a' b'} {f g : a ⟶ b} {f' g' : a' ⟶ b'} {η : f ⟶ g} {η' : f' ⟶ g'}
    [h : R.symm.Cell η' η] : R.Cell η η' := ⟨h.out⟩
  refine @Symmetric.mk _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ <;> constructor <;> intros <;> infer_instance

instance {Z : SymmetricMonoidalHomomorphism M N} {Z' : SymmetricMonoidalHomomorphism M N'}
    [R.Homomorphism Z Z'] : R.symm.Homomorphism Z' Z := by
  constructor <;> intros <;> infer_instance

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 20000

/-- A symmetric monoidal homomorphism to `N'` whose values are related to objects of `N` is related
to one to `N`. -/
theorem exists_homomorphism [R.Full] [R.Symmetric] (Z' : SymmetricMonoidalHomomorphism M N')
    (obj : M.carrier → N.carrier) [∀ a, R.Obj (obj a) (Z'.obj a)] :
    ∃ Z : SymmetricMonoidalHomomorphism M N, R.Homomorphism Z Z' := by
  let F := R.liftFunctor Z'.toPseudofunctor obj
  obtain ⟨χ, hχ⟩ : ∃ χ : (F.prod F).comp N.monoidal.tensor ≌ M.monoidal.tensor.comp F,
    R.Trans χ.hom Z'.χ.hom := R.exists_equivalence Z'.χ
  let ι : N.monoidal.tensorUnit.unit ≌ F.obj M.monoidal.tensorUnit.unit := R.liftEquivalence Z'.ι
  have hι : R.Hom ι.hom Z'.ι.hom := R.hom_lift₁ Z'.ι.hom
  let ω a b c : AssocCell χ.hom a b c := R.liftIso (Z'.ω a b c)
  have hω a b c : R.Iso (ω a b c) (Z'.ω a b c) := R.iso_liftIso (Z'.ω a b c)
  let γ a : LeftUnitCell χ.hom ι.hom a := R.liftIso (Z'.γ a)
  have hγ a : R.Iso (γ a) (Z'.γ a) := R.iso_liftIso (Z'.γ a)
  let δ a : RightUnitCell χ.hom ι.hom a := R.liftIso (Z'.δ a)
  have hδ a : R.Iso (δ a) (Z'.δ a) := R.iso_liftIso (Z'.δ a)
  let u a b : BraidingCell χ.hom M.sylleptic.toBraidedMonoidalBicategory
    N.sylleptic.toBraidedMonoidalBicategory a b := R.liftIso (Z'.u a b)
  have hu a b : R.Iso (u a b) (Z'.u a b) := R.iso_liftIso (Z'.u a b)
  exact ⟨
    { toPseudofunctor := F
      χ := χ
      ι := ι
      ω := ω
      ω_naturality := R.assocCellNatural_iff.2 Z'.ω_naturality
      γ := γ
      γ_naturality := R.leftUnitCellNatural_iff.2 Z'.γ_naturality
      δ := δ
      δ_naturality := R.rightUnitCellNatural_iff.2 Z'.δ_naturality
      hta1 := R.hta1_iff.2 Z'.hta1
      hta2 := R.hta2_iff.2 Z'.hta2
      u := u
      u_naturality := R.braidingCellNatural_iff.2 Z'.u_naturality
      bha1 := R.bha1_iff.2 Z'.bha1
      bha2 := R.bha2_iff.2 Z'.bha2
      sha1 := R.syllepsisCompatible_iff.2 Z'.sha1 },
    { toFunctor := inferInstanceAs (R.Functor F Z'.toPseudofunctor)
      toTrans := hχ
      ι := hι
      ω := hω
      γ := hγ
      δ := hδ
      u := hu }⟩

/-- Two homomorphisms to `N` are equivalent if related homomorphisms to `N'` are. -/
theorem isEquivalentTo_of [R.Full] [R.Symmetric] {Z Y : SymmetricMonoidalHomomorphism M N}
    {Z' Y' : SymmetricMonoidalHomomorphism M N'} [hZ : R.Homomorphism Z Z']
    [hY : R.Homomorphism Y Y'] (h : Z'.IsEquivalentTo Y') : Z.IsEquivalentTo Y := by
  obtain ⟨θ', h⟩ := h
  obtain ⟨θ, -, -, hθ⟩ := Full.exists_hom (R := R.functors M.carrier) hZ.toFunctor hY.toFunctor
    θ'.toStrongTrans
  let q a b : TensorModCell Z.χ.hom Y.χ.hom θ a b := R.liftIso (θ'.tensorMod a b)
  have hq a b : R.Iso (q a b) (θ'.tensorMod a b) := R.iso_liftIso (θ'.tensorMod a b)
  let e : UnitModCell Z.ι.hom Y.ι.hom θ := R.liftIso θ'.unitMod
  have he : R.Iso e θ'.unitMod := R.iso_liftIso θ'.unitMod
  refine ⟨
    { toStrongTrans := θ
      tensorMod := q
      tensorMod_naturality := R.tensorModNatural_iff.2 θ'.tensorMod_naturality
      unitMod := e
      mbta1 := R.mbta1_iff.2 θ'.mbta1
      mbta2 := R.mbta2_iff.2 θ'.mbta2
      mbta3 := R.mbta3_iff.2 θ'.mbta3
      bta1 := R.braidingCompatible_iff.2 θ'.bta1 },
    SymmetricMonoidalTransformation.exists_inverse _ fun a => ?_⟩
  obtain ⟨e', he'⟩ :=
    (SymmetricMonoidalTransformation.isEquivalence_iff_isPseudonaturalEquivalence θ').1 h a
  have : R.Hom (θ.app a) e'.hom := he' ▸ inferInstance
  exact R.isEquivalence_of_hom e' (θ.app a)

/-- Two homomorphisms to `N` are equivalent if and only if related homomorphisms to `N'` are. -/
theorem isEquivalentTo_iff [R.Full] [R.symm.Full] [R.Symmetric]
    {Z Y : SymmetricMonoidalHomomorphism M N} {Z' Y' : SymmetricMonoidalHomomorphism M N'}
    [R.Homomorphism Z Z'] [R.Homomorphism Y Y'] : Z.IsEquivalentTo Y ↔ Z'.IsEquivalentTo Y' :=
  ⟨R.symm.isEquivalentTo_of, R.isEquivalentTo_of⟩

end FurtherTheorems.CellRelation
