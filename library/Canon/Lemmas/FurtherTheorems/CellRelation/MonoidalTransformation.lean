/-
The laws of symmetric monoidal transformations with related cells.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalTransformation
import Canon.Lemmas.FurtherTheorems.CellRelation.Monoidal

/-!
# The laws of symmetric monoidal transformations, read through a relation

Let the cells of `C` be related to those of `D`, with the monoidal structures, and let the cells of
a transformation between monoidal homomorphisms `M → C` be related to those of one between
homomorphisms `M → D`.  Then each law of symmetric monoidal transformations holds for the cells in
`C` if and only if it holds for those in `D`.
-/

open CategoryTheory Bicategory TensorComparison
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace FurtherTheorems.CellRelation

attribute [local instance] Functor.obj Functor.map Functor.map₂ Functor.mapId Functor.mapComp
  Trans.app Trans.naturality
  Tensor.obj Tensor.hom Tensor.cell Tensor.idIso Tensor.tensorator Tensor.assocApp Tensor.assocNat
  Tensor.assocInvApp Tensor.assocUnitIso Tensor.assocCounitIso
  Unit.unit Unit.lApp Unit.lNat Unit.rApp Unit.rNat Unit.rInvApp Unit.rCounitIso
  Braided.bApp Braided.bNat

variable {M : Type*} [Bicategory M] {C : Type*} [Bicategory C] {D : Type*} [Bicategory D]
  (R : CellRelation C D) {T : TensorAssociator M} {S : TensorAssociator C}
  {S' : TensorAssociator D} [R.Tensor S S'] {F G : M ⥤ᵖ C} {F' G' : M ⥤ᵖ D} [R.Functor F F']
  [R.Functor G G'] {χ : (F.prod F).comp S.tensor ⟶ T.tensor.comp F}
  {χ' : (F'.prod F').comp S'.tensor ⟶ T.tensor.comp F'} [R.Trans χ χ']
  {ξ : (G.prod G).comp S.tensor ⟶ T.tensor.comp G}
  {ξ' : (G'.prod G').comp S'.tensor ⟶ T.tensor.comp G'} [R.Trans ξ ξ'] {θ : F ⟶ G} {θ' : F' ⟶ G'}
  [R.Trans θ θ'] {q : ∀ A B, TensorModCell χ ξ θ A B} {q' : ∀ A B, TensorModCell χ' ξ' θ' A B}
  [∀ A B, R.Iso (q A B) (q' A B)]

include R

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 20000

theorem tensorModNatural_iff : TensorModNatural θ q ↔ TensorModNatural θ' q' := by
  unfold TensorModNatural pasteNat TensorAssociator.tensorNat tensorComparisonNat
  exact forall₃_congr fun _ _ _ => forall₃_congr fun _ _ _ => R.eq_iff_eq

variable {ω : ∀ A B C, AssocCell χ A B C} {ω' : ∀ A B C, AssocCell χ' A B C}
  [∀ A B C, R.Iso (ω A B C) (ω' A B C)] {φ : ∀ A B C, AssocCell ξ A B C}
  {φ' : ∀ A B C, AssocCell ξ' A B C} [∀ A B C, R.Iso (φ A B C) (φ' A B C)]

theorem mbta1_iff : MBTA1 θ q ω φ ↔ MBTA1 θ' q' ω' φ' := by
  unfold MBTA1 mbta1a mbta1b splitTensorMod TensorAssociator.tensorNat TensorAssociator.tensorIso3
    idNat
  exact forall₃_congr fun _ _ _ => R.eq_iff_eq

variable {I : TensorUnit T} {U : TensorUnit S} {U' : TensorUnit S'} [R.Unit U U']
  {ι : U.unit ⟶ F.obj I.unit} {ι' : U'.unit ⟶ F'.obj I.unit} [R.Hom ι ι']
  {κ : U.unit ⟶ G.obj I.unit} {κ' : U'.unit ⟶ G'.obj I.unit} [R.Hom κ κ'] {e : UnitModCell ι κ θ}
  {e' : UnitModCell ι' κ' θ'} [R.Iso e e'] {γ : ∀ A, LeftUnitCell χ ι A}
  {γ' : ∀ A, LeftUnitCell χ' ι' A} [∀ A, R.Iso (γ A) (γ' A)] {ζ : ∀ A, LeftUnitCell ξ κ A}
  {ζ' : ∀ A, LeftUnitCell ξ' κ' A} [∀ A, R.Iso (ζ A) (ζ' A)]

theorem mbta2_iff : MBTA2 θ q e γ ζ ↔ MBTA2 θ' q' e' γ' ζ' := by
  unfold MBTA2 mbta2a mbta2b splitTensorMod TensorAssociator.tensorNat idNat
  exact forall_congr' fun _ => R.eq_iff_eq

variable {δ : ∀ A, RightUnitCell χ ι A} {δ' : ∀ A, RightUnitCell χ' ι' A}
  [∀ A, R.Iso (δ A) (δ' A)] {ε : ∀ A, RightUnitCell ξ κ A} {ε' : ∀ A, RightUnitCell ξ' κ' A}
  [∀ A, R.Iso (ε A) (ε' A)]

omit [R.Hom κ κ'] in
theorem mbta3_iff : MBTA3 θ q e δ ε ↔ MBTA3 θ' q' e' δ' ε' := by
  unfold MBTA3 mbta3a mbta3b splitTensorMod TensorAssociator.tensorNat idNat
  exact forall_congr' fun _ => R.eq_iff_eq

variable {ϖ : Bicategory.Pentagonator T} {π : Bicategory.Pentagonator S}
  {π' : Bicategory.Pentagonator S'} {hϖ : ϖ.Associahedron} {hπ : π.Associahedron}
  {hπ' : π'.Associahedron} {o : Bicategory.TwoUnitors I} {ν : Bicategory.TwoUnitors U}
  {ν' : Bicategory.TwoUnitors U'} {Bo : BraidedMonoidalBicategory T ϖ hϖ I o}
  {Br : BraidedMonoidalBicategory S π hπ U ν} {Br' : BraidedMonoidalBicategory S' π' hπ' U' ν'}
  [R.Braided Br Br'] {u : ∀ A B, BraidingCell χ Bo Br A B} {u' : ∀ A B, BraidingCell χ' Bo Br' A B}
  [∀ A B, R.Iso (u A B) (u' A B)] {v : ∀ A B, BraidingCell ξ Bo Br A B}
  {v' : ∀ A B, BraidingCell ξ' Bo Br' A B} [∀ A B, R.Iso (v A B) (v' A B)]

omit [R.Unit U U'] in
theorem braidingCompatible_iff : BraidingCompatible θ q u v ↔ BraidingCompatible θ' q' u' v' :=
  forall₂_congr fun _ _ => R.eq_iff_eq

end FurtherTheorems.CellRelation
