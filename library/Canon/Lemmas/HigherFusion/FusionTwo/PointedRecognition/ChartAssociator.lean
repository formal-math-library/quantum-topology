/-
The associator on charts.
-/
import Canon.Lemmas.Bicategory.PointwiseEquivalence
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.CoherentLifts

/-!
# Charts with their tensor product and associator

A lift of an equivalence is an equivalence, so the transformation of lifts of the associator is
one and charts have a tensor product with an associator.

## Main definitions and results

* `HigherFusion.Chart.isEquivalence_of_hom`: lifts of equivalences.
* `HigherFusion.IsSimpleGroup.CoherentLifts.chartAssociator`: the tensor product with its associator.
-/

universe w w' v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace HigherFusion

open GradedTwoVect

variable {D : Type u} [Bicategory.{w', v} D] [∀ a b : D, Preadditive (a ⟶ b)]
  {k : Type w} [Field k] [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D]
  [∀ a b : D, HasFiniteBiproducts (a ⟶ b)] {MD : MonoidalBicategory D}
  {G : Type} {X : G → D}

/-- A lift is an equivalence when its 1-morphism is one. -/
theorem Chart.isEquivalence_of_hom (hX : IsSimpleFamily k X) {A B : Chart k X} {p : A ⟶ B}
    (h : Bicategory.IsEquivalence p.hom) : Bicategory.IsEquivalence p := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := h
  obtain ⟨q, rfl⟩ := Chart.exists_lift (A := B) (B := A) g hX
  obtain ⟨e, -⟩ := Chart.exists_iso_of_hom hX (p := 𝟙 A) (q := p ≫ q) η
  obtain ⟨e', -⟩ := Chart.exists_iso_of_hom hX (p := q ≫ p) (q := 𝟙 B) ε
  exact ⟨q, ⟨e⟩, ⟨e'⟩⟩

namespace IsSimpleGroup

variable [Group G] (hS : IsSimpleGroup k MD X) (hM : MD.IsLinear k)

namespace CoherentLifts

variable {hS hM} (L : hS.CoherentLifts hM)

theorem isEquivalence_assocTrans : Bicategory.IsEquivalence L.assocTrans :=
  Pseudofunctor.StrongTrans.isEquivalence_of_app _ fun a =>
    Chart.isEquivalence_of_hom hS.isSimpleFamily
      (isEquivalence_assocApp a.1.1.obj a.1.2.obj a.2.obj)

/-- Charts with their tensor product and its associator. -/
@[implicit_reducible]
def chartAssociator : TensorAssociator (Chart k X) where
  tensor := hS.chartTensor hM
  associator := Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := L.assocTrans)
    L.isEquivalence_assocTrans.choose_spec.1.some
    L.isEquivalence_assocTrans.choose_spec.2.some

theorem assocApp_hom (A B C : Chart k X) :
    (L.chartAssociator.assocApp A B C).hom = MD.assocApp A.obj B.obj C.obj :=
  rfl

theorem assocApp_shape (A B C : Chart k X) :
    (L.chartAssociator.assocApp A B C).shape =
      (GradedTwoVect.tensorAssociator k G).assocApp A.shape B.shape C.shape :=
  rfl

theorem assocNat_hom {A B C A' B' C' : Chart k X} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    Chart.Cell.hom (L.chartAssociator.assocNat f g h).hom =
      (MD.assocNat f.hom g.hom h.hom).hom :=
  rfl

theorem assocNat_shape {A B C A' B' C' : Chart k X} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    Chart.Cell.shape (L.chartAssociator.assocNat f g h).hom =
      ((GradedTwoVect.tensorAssociator k G).assocNat f.shape g.shape h.shape).hom :=
  rfl

end CoherentLifts

end IsSimpleGroup

end HigherFusion

end
