/-
The laws of symmetric monoidal homomorphisms with related cells.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.BraidedHomomorphism
import Canon.Lemmas.FurtherTheorems.CellRelation.Monoidal

/-!
# The laws of symmetric monoidal homomorphisms, read through a relation

Let the cells of `C` be related to those of `D`, with the monoidal structures, and let the cells of
a homomorphism from a monoidal bicategory `M` to `C` be related to those of one to `D`.  Then each
law of symmetric monoidal homomorphisms holds for the cells in `C` if and only if it holds for those
in `D`.
-/

open CategoryTheory Bicategory TensorComparison
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace FurtherTheorems.CellRelation

attribute [local instance] Functor.obj Functor.map Functor.map₂ Functor.mapId Functor.mapComp
  Trans.app Trans.naturality
  Tensor.obj Tensor.hom Tensor.cell Tensor.idIso Tensor.tensorator Tensor.assocApp Tensor.assocNat
  Tensor.assocInvApp Tensor.assocUnitIso Tensor.assocCounitIso
  Unit.unit Unit.lApp Unit.lNat Unit.rApp Unit.rNat Unit.rInvApp Unit.rCounitIso
  Pentagonator.app TwoUnitors.middleApp Braided.bApp Braided.bNat Braided.hexR Braided.hexS
  Syllepsis.fullTwistIso

variable {M : Type*} [Bicategory M] {C : Type*} [Bicategory C] {D : Type*} [Bicategory D]
  (R : CellRelation C D) {T : TensorAssociator M} {S : TensorAssociator C}
  {S' : TensorAssociator D} [R.Tensor S S'] {F : M ⥤ᵖ C} {F' : M ⥤ᵖ D} [R.Functor F F']
  {χ : (F.prod F).comp S.tensor ⟶ T.tensor.comp F}
  {χ' : (F'.prod F').comp S'.tensor ⟶ T.tensor.comp F'} [R.Trans χ χ']
  {ω : ∀ A B C, AssocCell χ A B C} {ω' : ∀ A B C, AssocCell χ' A B C}
  [∀ A B C, R.Iso (ω A B C) (ω' A B C)] {ϖ : Bicategory.Pentagonator T}
  {π : Bicategory.Pentagonator S} {π' : Bicategory.Pentagonator S'}

include R

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 20000

theorem assocCellNatural_iff : AssocCellNatural χ ω ↔ AssocCellNatural χ' ω' := by
  unfold AssocCellNatural pasteNat TensorAssociator.tensorNat idNat tensorComparisonNat
    Pseudofunctor.mapSquare
  exact forall₃_congr fun _ _ _ => forall₃_congr fun _ _ _ => forall₃_congr fun _ _ _ => R.eq_iff_eq

theorem hta1_iff [R.Pentagonator π π'] : HTA1 χ ω ϖ π ↔ HTA1 χ' ω' ϖ π' := by
  unfold HTA1 hta1Left hta1Right hta1Source hta1Target TensorAssociator.tensorIso33 χNat ωFig
    TensorAssociator.tensorNat idNat tensorComparisonNat Pseudofunctor.mapComp₃ χApp
  exact forall₄_congr fun _ _ _ _ => R.eq_iff_eq

variable {I : TensorUnit T} {U : TensorUnit S} {U' : TensorUnit S'} {o : Bicategory.TwoUnitors I}
  {ν : Bicategory.TwoUnitors U} {ν' : Bicategory.TwoUnitors U'}

section Unit

variable [R.Unit U U'] {ι : U.unit ⟶ F.obj I.unit} {ι' : U'.unit ⟶ F'.obj I.unit} [R.Hom ι ι']
  {γ : ∀ A, LeftUnitCell χ ι A} {γ' : ∀ A, LeftUnitCell χ' ι' A} [∀ A, R.Iso (γ A) (γ' A)]
  {δ : ∀ A, RightUnitCell χ ι A} {δ' : ∀ A, RightUnitCell χ' ι' A} [∀ A, R.Iso (δ A) (δ' A)]

theorem leftUnitCellNatural_iff : LeftUnitCellNatural χ ι γ ↔ LeftUnitCellNatural χ' ι' γ' := by
  unfold LeftUnitCellNatural pasteNat TensorAssociator.tensorNat idNat tensorComparisonNat
    Pseudofunctor.mapSquare
  exact forall₃_congr fun _ _ _ => R.eq_iff_eq

theorem rightUnitCellNatural_iff : RightUnitCellNatural χ ι δ ↔ RightUnitCellNatural χ' ι' δ' := by
  unfold RightUnitCellNatural pasteNat TensorAssociator.tensorNat idNat tensorComparisonNat
    Pseudofunctor.mapSquare
  exact forall₃_congr fun _ _ _ => R.eq_iff_eq

theorem hta2_iff [R.TwoUnitors ν ν'] : HTA2 χ ι ω γ δ o ν ↔ HTA2 χ' ι' ω' γ' δ' o ν' := by
  unfold HTA2 hta2Left hta2Right hta2Source TensorAssociator.tensorIso13 χNat ωFig γFig δFig
    tensorComparisonNat Pseudofunctor.mapComp₃ χApp Bicategory.TwoUnitors.μFig
  exact forall₂_congr fun _ _ => R.eq_iff_eq

end Unit

section Braiding

variable {hϖ : ϖ.Associahedron} {hπ : π.Associahedron} {hπ' : π'.Associahedron}
  {Bo : BraidedMonoidalBicategory T ϖ hϖ I o} {Br : BraidedMonoidalBicategory S π hπ U ν}
  {Br' : BraidedMonoidalBicategory S' π' hπ' U' ν'} [R.Braided Br Br']
  {u : ∀ A B, BraidingCell χ Bo Br A B} {u' : ∀ A B, BraidingCell χ' Bo Br' A B}
  [∀ A B, R.Iso (u A B) (u' A B)]

theorem braidingCellNatural_iff : BraidingCellNatural χ u ↔ BraidingCellNatural χ' u' := by
  unfold BraidingCellNatural pasteNat tensorComparisonNat Pseudofunctor.mapSquare
  exact forall₃_congr fun _ _ _ => forall₃_congr fun _ _ _ => R.eq_iff_eq

theorem bha1_iff : (∀ A B C, (bha1a χ ω u A B C).hom = (bha1b χ ω u A B C).hom) ↔
    ∀ A B C, (bha1a χ' ω' u' A B C).hom = (bha1b χ' ω' u' A B C).hom := by
  unfold bha1a bha1b TensorAssociator.tensorNat tensorComparisonNat Pseudofunctor.mapComp₃
  exact forall₃_congr fun _ _ _ => R.eq_iff_eq

theorem bha2_iff : (∀ A B C, (bha2a χ ω u A B C).hom = (bha2b χ ω u A B C).hom) ↔
    ∀ A B C, (bha2a χ' ω' u' A B C).hom = (bha2b χ' ω' u' A B C).hom := by
  unfold bha2a bha2b ωStar TensorAssociator.tensorNat tensorComparisonNat Pseudofunctor.mapComp₃
  exact forall₃_congr fun _ _ _ => R.eq_iff_eq

end Braiding

omit [R.Tensor S S'] in
theorem syllepsisCompatible_iff {hϖ : ϖ.Associahedron} {hπ : π.Associahedron}
    {hπ' : π'.Associahedron} {So : SyllepticMonoidalBicategory T ϖ hϖ I o}
    {Sy : SyllepticMonoidalBicategory S π hπ U ν}
    {Sy' : SyllepticMonoidalBicategory S' π' hπ' U' ν'}
    [R.Braided Sy.toBraidedMonoidalBicategory Sy'.toBraidedMonoidalBicategory]
    [R.Syllepsis Sy.syllepsis Sy'.syllepsis]
    {u : ∀ A B, BraidingCell χ So.toBraidedMonoidalBicategory Sy.toBraidedMonoidalBicategory A B}
    {u' : ∀ A B, BraidingCell χ' So.toBraidedMonoidalBicategory Sy'.toBraidedMonoidalBicategory A B}
    [∀ A B, R.Iso (u A B) (u' A B)] : SyllepsisCompatible χ u ↔ SyllepsisCompatible χ' u' :=
  forall₂_congr fun _ _ => R.eq_iff_eq

end FurtherTheorems.CellRelation
