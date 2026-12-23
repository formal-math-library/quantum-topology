/-
Coherent lifts of the associator and the unitors.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.AssocNatural
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.UnitNatural

/-!
# Coherent lifts

Lifts of the associator and of the two unitors are coherent when their naturality squares with
those of graded 2-vector spaces are cells. They then make transformations on charts. Twisting
by scalars that depend on the degrees of the summands keeps them coherent.

## Main definitions and results

* `HigherFusion.IsSimpleGroup.CoherentLifts`: the lifts.
* `HigherFusion.IsSimpleGroup.nonempty_coherentLifts`: they exist.
* `HigherFusion.Chart.IsOver.twist`: twisting keeps squares cells.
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

omit [LocallyLinear k D] in
/-- A square of lifts stays a cell when twisted by automorphisms that commute with it. -/
theorem Chart.IsOver.twist {A A' B B' : Chart k X} {p : A ⟶ A'} {q : B ⟶ B'}
    {f : A.obj ⟶ B.obj} {φ : A.shape ⟶ B.shape} {f' : A'.obj ⟶ B'.obj}
    {φ' : A'.shape ⟶ B'.shape} {r : Chart.LiftOver f φ} {r' : Chart.LiftOver f' φ'}
    {η : p.hom ≫ f' ⟶ f ≫ q.hom} {ξ : p.shape ≫ φ' ⟶ φ ≫ q.shape}
    (h : Chart.IsOver (p ≫ r'.lift) (r.lift ≫ q) η ξ) (ζ : φ ≅ φ) (ζ' : φ' ≅ φ')
    (hc : ξ ≫ ζ.hom ▷ q.shape = p.shape ◁ ζ'.hom ≫ ξ) :
    Chart.IsOver (p ≫ (r'.twist ζ').lift) ((r.twist ζ).lift ≫ q) η ξ := by
  let θ : p ≫ (r'.twist ζ').lift ⟶ (r.twist ζ).lift ≫ q :=
    p ◁ (r'.twistIso ζ').inv ≫ (⟨η, ξ, h⟩ : p ≫ r'.lift ⟶ r.lift ≫ q) ≫
      (r.twistIso ζ).hom ▷ q
  have h1 : Chart.Cell.hom θ = η := by
    change p.hom ◁ 𝟙 f' ≫ η ≫ 𝟙 f ▷ q.hom = η
    simp
  have h2 : Chart.Cell.shape θ = ξ := by
    change p.shape ◁ ζ'.inv ≫ ξ ≫ ζ.hom ▷ q.shape = ξ
    rw [hc, whiskerLeft_inv_hom_assoc]
  intro g u
  rw [← h1, ← h2]
  exact θ.over g u

namespace IsSimpleGroup

variable [Group G] (hS : IsSimpleGroup k MD X) (hM : MD.IsLinear k)

/-- Lifts of the associator and the unitors whose naturality squares are cells. -/
structure CoherentLifts where
  /-- The lifts of the associator. -/
  assoc : ∀ a : (Chart k X × Chart k X) × Chart k X,
    Chart.LiftOver (A := (tensorLeftAssoc (hS.chartTensor hM)).obj a)
        (B := (tensorRightAssoc (hS.chartTensor hM)).obj a)
      (MD.assocApp a.1.1.obj a.1.2.obj a.2.obj)
      ((tensorAssociator k G).assocApp a.1.1.shape a.1.2.shape a.2.shape)
  /-- Their squares are cells. -/
  assoc_isOver : ∀ {a b : (Chart k X × Chart k X) × Chart k X} (f : a ⟶ b),
    Chart.IsOver ((tensorLeftAssoc (hS.chartTensor hM)).map f ≫ (assoc b).lift)
      ((assoc a).lift ≫ (tensorRightAssoc (hS.chartTensor hM)).map f)
      (MD.assocNat f.1.1.hom f.1.2.hom f.2.hom).hom
      ((tensorAssociator k G).assocNat f.1.1.shape f.1.2.shape f.2.shape).hom
  /-- The lifts of the left unitor. -/
  left : ∀ a : Chart k X, Chart.LiftOver (A := (hS.leftUnitFunctor hM).obj a) (B := a)
    (MD.tensorUnit.lApp a.obj) ((tensorUnit k G).lApp a.shape)
  /-- Their squares are cells. -/
  left_isOver : ∀ {a b : Chart k X} (f : a ⟶ b),
    Chart.IsOver ((hS.leftUnitFunctor hM).map f ≫ (left b).lift) ((left a).lift ≫ f)
      (MD.tensorUnit.lNat f.hom).hom ((tensorUnit k G).lNat f.shape).hom
  /-- The lifts of the right unitor. -/
  right : ∀ a : Chart k X, Chart.LiftOver (A := (hS.rightUnitFunctor hM).obj a) (B := a)
    (MD.tensorUnit.rApp a.obj) ((tensorUnit k G).rApp a.shape)
  /-- Their squares are cells. -/
  right_isOver : ∀ {a b : Chart k X} (f : a ⟶ b),
    Chart.IsOver ((hS.rightUnitFunctor hM).map f ≫ (right b).lift) ((right a).lift ≫ f)
      (MD.tensorUnit.rNat f.hom).hom ((tensorUnit k G).rNat f.shape).hom

/-- Coherent lifts exist. -/
theorem nonempty_coherentLifts : Nonempty (hS.CoherentLifts hM) := by
  obtain ⟨a, ha⟩ := hS.exists_assocLift hM
  obtain ⟨l, hl⟩ := hS.exists_leftUnitLift hM
  obtain ⟨r, hr⟩ := hS.exists_rightUnitLift hM
  exact ⟨⟨a, ha, l, hl, r, hr⟩⟩

namespace CoherentLifts

variable {hS hM} (L : hS.CoherentLifts hM)

/-- The associator on charts, as a transformation. -/
@[implicit_reducible]
def assocTrans : tensorLeftAssoc (hS.chartTensor hM) ⟶ tensorRightAssoc (hS.chartTensor hM) where
  app a := (L.assoc a).lift
  naturality f := Chart.isoMk (MD.assocNat f.1.1.hom f.1.2.hom f.2.hom)
    ((tensorAssociator k G).assocNat f.1.1.shape f.1.2.shape f.2.shape) (L.assoc_isOver f)
  naturality_naturality {_ _ f g} η := Chart.Cell.ext_shape
    ((tensorAssociator k G).associator.hom.naturality_naturality
      (f := (f.1.1.shape ×ₘ f.1.2.shape) ×ₘ f.2.shape)
      (g := (g.1.1.shape ×ₘ g.1.2.shape) ×ₘ g.2.shape)
      ((η.1.1.shape ×ₘ η.1.2.shape) ×ₘ η.2.shape))
  naturality_id a := Chart.Cell.ext_shape
    ((tensorAssociator k G).associator.hom.naturality_id ((a.1.1.shape, a.1.2.shape), a.2.shape))
  naturality_comp f g := Chart.Cell.ext_shape
    ((tensorAssociator k G).associator.hom.naturality_comp ((f.1.1.shape ×ₘ f.1.2.shape) ×ₘ
        f.2.shape)
      ((g.1.1.shape ×ₘ g.1.2.shape) ×ₘ g.2.shape))

/-- The left unitor on charts, as a transformation. -/
@[implicit_reducible]
def leftTrans : hS.leftUnitFunctor hM ⟶ Pseudofunctor.id (Chart k X) where
  app a := (L.left a).lift
  naturality f := Chart.isoMk (MD.tensorUnit.lNat f.hom) ((tensorUnit k G).lNat f.shape)
      (L.left_isOver f)
  naturality_naturality {_ _ f g} η := Chart.Cell.ext_shape
    ((tensorUnit k G).leftUnitor.hom.naturality_naturality (f := f.shape) (g := g.shape) η.shape)
  naturality_id a := Chart.Cell.ext_shape ((tensorUnit k G).leftUnitor.hom.naturality_id a.shape)
  naturality_comp f g := Chart.Cell.ext_shape
    ((tensorUnit k G).leftUnitor.hom.naturality_comp f.shape g.shape)

/-- The right unitor on charts, as a transformation. -/
@[implicit_reducible]
def rightTrans : hS.rightUnitFunctor hM ⟶ Pseudofunctor.id (Chart k X) where
  app a := (L.right a).lift
  naturality f := Chart.isoMk (MD.tensorUnit.rNat f.hom) ((tensorUnit k G).rNat f.shape)
      (L.right_isOver f)
  naturality_naturality {_ _ f g} η := Chart.Cell.ext_shape
    ((tensorUnit k G).rightUnitor.hom.naturality_naturality (f := f.shape) (g := g.shape) η.shape)
  naturality_id a := Chart.Cell.ext_shape ((tensorUnit k G).rightUnitor.hom.naturality_id a.shape)
  naturality_comp f g := Chart.Cell.ext_shape
    ((tensorUnit k G).rightUnitor.hom.naturality_comp f.shape g.shape)

end CoherentLifts

end IsSimpleGroup

end HigherFusion

end
