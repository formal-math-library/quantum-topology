/-
The associator on charts as a transformation.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.AssocLift
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Covers

/-!
# The associator on charts

The lifts of the associator can be chosen so that its naturality squares and those of the
reassociation of summands form cells.

## Main results

* `HigherFusion.IsSimpleGroup.exists_assocLift`: the choice of lifts.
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
  {G : Type} [Group G] {X : G → D}

/-- The summands of the three degrees of a triple of charts. -/
abbrev Chart.Triples (p : (G × G) × G) (a : (Chart k X × Chart k X) × Chart k X) : Type :=
  ({x : a.1.1.shape.ι // a.1.1.shape.deg x = p.1.1} ×
    {y : a.1.2.shape.ι // a.1.2.shape.deg y = p.1.2}) ×
    {z : a.2.shape.ι // a.2.shape.deg z = p.2}

/-- The lifts that a triple of summands gives. -/
@[implicit_reducible]
def Chart.tripleLift {p : (G × G) × G} {a : (Chart k X × Chart k X) × Chart k X}
    (i : Chart.Triples p a) :
    ((Chart.member k X p.1.1, Chart.member k X p.1.2), Chart.member k X p.2) ⟶ a :=
  (a.1.1.memberLift i.1.1.1 i.1.1.2 ×ₘ a.1.2.memberLift i.1.2.1 i.1.2.2) ×ₘ
    a.2.memberLift i.2.1 i.2.2

namespace IsSimpleGroup

variable (hS : IsSimpleGroup k MD X) (hM : MD.IsLinear k)

/-- The basis of the functor of shapes of the product of three lifts of summands is one vector. -/
instance {p : (G × G) × G} {a : (Chart k X × Chart k X) × Chart k X} (i : Chart.Triples p a) :
    Unique ((tensorLeftAssoc (hS.chartTensor hM)).map (Chart.tripleLift i)).shape.basis :=
  { default := (((), ()), ()), uniq := fun _ => rfl }

/-- The lifts of the associator can be chosen so that its naturality squares are cells. -/
theorem exists_assocLift :
    ∃ r : ∀ a : (Chart k X × Chart k X) × Chart k X,
      Chart.LiftOver (A := (tensorLeftAssoc (hS.chartTensor hM)).obj a)
          (B := (tensorRightAssoc (hS.chartTensor hM)).obj a)
        (MD.assocApp a.1.1.obj a.1.2.obj a.2.obj)
        ((tensorAssociator k G).assocApp a.1.1.shape a.1.2.shape a.2.shape),
      ∀ {a b : (Chart k X × Chart k X) × Chart k X} (f : a ⟶ b),
        Chart.IsOver ((tensorLeftAssoc (hS.chartTensor hM)).map f ≫ (r b).lift)
          ((r a).lift ≫ (tensorRightAssoc (hS.chartTensor hM)).map f)
          (MD.assocNat f.1.1.hom f.1.2.hom f.2.hom).hom
          ((tensorAssociator k G).assocNat f.1.1.shape f.1.2.shape f.2.shape).hom := by
  refine Chart.exists_liftOver_natural hS.isSimpleFamily (tensorLeftAssoc (hS.chartTensor hM))
      (tensorRightAssoc (hS.chartTensor hM))
    (fun a => MD.assocApp a.1.1.obj a.1.2.obj a.2.obj)
    (fun f => MD.assocNat f.1.1.hom f.1.2.hom f.2.hom)
    (fun a => (tensorAssociator k G).assocApp a.1.1.shape a.1.2.shape a.2.shape)
    (fun f => (tensorAssociator k G).assocNat f.1.1.shape f.1.2.shape f.2.shape)
    ?_ ?_ ?_ ?_ (I := Chart.Triples) (fun i => Chart.tripleLift i) ?_ ?_ ?_ ?_
  · intro a b f g η
    exact MD.associator.hom.naturality_naturality
      (f := (f.1.1.hom ×ₘ f.1.2.hom) ×ₘ f.2.hom) (g := (g.1.1.hom ×ₘ g.1.2.hom) ×ₘ g.2.hom)
      ((η.1.1.hom ×ₘ η.1.2.hom) ×ₘ η.2.hom)
  · intro a b f g η
    exact (tensorAssociator k G).associator.hom.naturality_naturality
      (f := (f.1.1.shape ×ₘ f.1.2.shape) ×ₘ f.2.shape)
      (g := (g.1.1.shape ×ₘ g.1.2.shape) ×ₘ g.2.shape)
      ((η.1.1.shape ×ₘ η.1.2.shape) ×ₘ η.2.shape)
  · intro a b c f g
    exact MD.associator.hom.naturality_comp ((f.1.1.hom ×ₘ f.1.2.hom) ×ₘ f.2.hom)
      ((g.1.1.hom ×ₘ g.1.2.hom) ×ₘ g.2.hom)
  · intro a b c f g
    exact (tensorAssociator k G).associator.hom.naturality_comp ((f.1.1.shape ×ₘ f.1.2.shape) ×ₘ
        f.2.shape)
      ((g.1.1.shape ×ₘ g.1.2.shape) ×ₘ g.2.shape)
  · intro a Y φ ψ η θ h
    exact eq_of_whiskerLeft_cover
      (fun i : Σ p, Chart.Triples p a => ((tensorLeftAssoc (hS.chartTensor hM)).map
          (Chart.tripleLift i.2)).shape)
      (fun x => ⟨⟨((_, _), _), ((⟨x.1.1, rfl⟩, ⟨x.1.2, rfl⟩), ⟨x.2, rfl⟩)⟩, rfl⟩)
      fun i => h i.1 i.2
  · intro a Y φ ψ m
    have hinj : Function.Injective fun i : Σ p, Chart.Triples p a =>
        ((tensorLeftAssoc (hS.chartTensor hM)).map (Chart.tripleLift i.2)).shape.tgt default := by
      intro i j hij
      obtain ⟨⟨⟨g, h⟩, l⟩, ⟨⟨x, hx⟩, ⟨y, hy⟩⟩, ⟨z, hz⟩⟩ := i
      obtain ⟨⟨⟨g', h'⟩, l'⟩, ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩, ⟨z', hz'⟩⟩ := j
      cases hij
      cases hx; cases hy; cases hz; cases hx'; cases hy'; cases hz'
      rfl
    obtain ⟨η, hη⟩ := exists_whiskerLeft_cover
      (fun i : Σ p, Chart.Triples p a => ((tensorLeftAssoc (hS.chartTensor hM)).map
          (Chart.tripleLift i.2)).shape)
      ⟨hinj, fun x => ⟨⟨((_, _), _), ((⟨x.1.1, rfl⟩, ⟨x.1.2, rfl⟩), ⟨x.2, rfl⟩)⟩, rfl⟩⟩
      fun i => m i.1 i.2
    exact ⟨η, fun p i => hη ⟨p, i⟩⟩
  · intro p a f
    let u := f.1.1.shape
    let v := f.1.2.shape
    let w := f.2.shape
    let E := Fintype.equivFin ((u.basis × v.basis) × w.basis)
    let T : (u.basis × v.basis) × w.basis → Chart.Triples p a := fun t =>
      ((⟨u.tgt t.1.1, u.deg_tgt t.1.1⟩, ⟨v.tgt t.1.2, v.deg_tgt t.1.2⟩), ⟨w.tgt t.2, w.deg_tgt t.2⟩)
    refine ⟨_, fun l => T (E.symm l), fun l => ((
        Chart.Cell.ofShape hS.isSimpleFamily _ f.1.1 (vectorι u (E.symm l).1.1) ×ₘ
        Chart.Cell.ofShape hS.isSimpleFamily _ f.1.2 (vectorι v (E.symm l).1.2)) ×ₘ
        Chart.Cell.ofShape hS.isSimpleFamily _ f.2 (vectorι w (E.symm l).2)),
      fun l => tensorMap₂ (tensorMap₂ (vectorπ u (E.symm l).1.1) (vectorπ v (E.symm l).1.2))
        (vectorπ w (E.symm l).2), ?_⟩
    refine (E.symm.sum_comp fun t : (u.basis × v.basis) × w.basis =>
      tensorMap₂ (tensorMap₂ (vectorπ u t.1.1) (vectorπ v t.1.2)) (vectorπ w t.2) ≫
        tensorMap₂ (tensorMap₂ (vectorι u t.1.1) (vectorι v t.1.2)) (vectorι w t.2)).trans ?_
    have hc : ∀ {A A' B B' : GradedTwoVect k G} {φ φ' φ'' : A ⟶ A'} {ψ ψ' ψ'' : B ⟶ B'}
        (η : φ ⟶ φ') (η' : φ' ⟶ φ'') (θ : ψ ⟶ ψ') (θ' : ψ' ⟶ ψ''),
        tensorMap₂ η θ ≫ tensorMap₂ η' θ' = tensorMap₂ (η ≫ η') (θ ≫ θ') :=
      fun η η' θ θ' => ((GradedTwoVect.tensor k G).map₂_comp (f := _ ×ₘ _) (g := _ ×ₘ _)
        (h := _ ×ₘ _) (η ×ₘ θ) (η' ×ₘ θ')).symm
    have hi : ∀ {A A' B B' : GradedTwoVect k G} (φ : A ⟶ A') (ψ : B ⟶ B'),
        tensorMap₂ (𝟙 φ) (𝟙 ψ) = 𝟙 (tensorMap φ ψ) :=
      fun φ ψ => (GradedTwoVect.tensor k G).map₂_id (φ ×ₘ ψ)
    simp only [hc]
    rw [Fintype.sum_prod_type]
    refine (tensorMap₂_sum_sum Finset.univ Finset.univ
      (fun t : u.basis × v.basis => tensorMap₂ (vectorπ u t.1 ≫ vectorι u t.1)
        (vectorπ v t.2 ≫ vectorι v t.2)) (fun z => vectorπ w z ≫ vectorι w z)).symm.trans ?_
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← tensorMap₂_sum_sum, sum_vectorπ_ι, sum_vectorπ_ι, sum_vectorπ_ι,
      hi, hi]
    rfl
  · intro a
    exact hS.nonempty_assocLiftOver hM a.1.1 a.1.2 a.2

end IsSimpleGroup

end HigherFusion

end
