/-
The unitors on charts.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.ChartUnit
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Covers

/-!
# The unitors on charts

The lifts of the unitors can be chosen so that their naturality squares and those of graded
2-vector spaces form cells.

## Main definitions and results

* `HigherFusion.IsSimpleGroup.exists_leftUnitLift`,
  `HigherFusion.IsSimpleGroup.exists_rightUnitLift`: the choices of lifts.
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

namespace GradedTwoVect

variable {A A' B B' : GradedTwoVect k G}

/-- The projections to basis vectors decompose a tensor product on the right. -/
theorem sum_tensorMap₂_right (u : B ⟶ B') (φ : A ⟶ A') :
    ∑ b, tensorMap₂ (𝟙 φ) (vectorπ u b ≫ vectorι u b) = 𝟙 (tensorMap φ u) := by
  have h := tensorMap₂_sum_sum (Finset.univ : Finset Unit) Finset.univ (fun _ => 𝟙 φ)
    fun b => vectorπ u b ≫ vectorι u b
  rw [sum_vectorπ_ι] at h
  simp only [Finset.univ_unique, Finset.sum_singleton] at h
  exact h.symm.trans ((GradedTwoVect.tensor k G).map₂_id (φ ×ₘ u))

/-- The projections to basis vectors decompose a tensor product on the left. -/
theorem sum_tensorMap₂_left (u : A ⟶ A') (ψ : B ⟶ B') :
    ∑ b, tensorMap₂ (vectorπ u b ≫ vectorι u b) (𝟙 ψ) = 𝟙 (tensorMap u ψ) := by
  have h := tensorMap₂_sum_sum Finset.univ (Finset.univ : Finset Unit)
    (fun b => vectorπ u b ≫ vectorι u b) fun _ => 𝟙 ψ
  simp only [Fintype.sum_unique, sum_vectorπ_ι] at h
  exact h.symm.trans ((GradedTwoVect.tensor k G).map₂_id (u ×ₘ ψ))

end GradedTwoVect

namespace IsSimpleGroup

variable (hS : IsSimpleGroup k MD X) (hM : MD.IsLinear k)

/-- Tensoring with the unit chart on the left. -/
@[implicit_reducible]
def leftUnitFunctor : Chart k X ⥤ᵖ Chart k X :=
  (Bicategory.Prod.sectR hS.unitChart (Chart k X)).toPseudofunctor.comp (hS.chartTensor hM)

/-- Tensoring with the unit chart on the right. -/
@[implicit_reducible]
def rightUnitFunctor : Chart k X ⥤ᵖ Chart k X :=
  (Bicategory.Prod.sectL (Chart k X) hS.unitChart).toPseudofunctor.comp (hS.chartTensor hM)

/-- The basis of the functor of shapes of the product with the lift of a summand is one vector. -/
instance {g : G} {a : Chart k X} (x : {x : a.shape.ι // a.shape.deg x = g}) :
    Unique ((hS.leftUnitFunctor hM).map (a.memberLift x.1 x.2)).shape.basis :=
  { default := ((), ()), uniq := fun _ => rfl }

/-- The lifts of the left unitor can be chosen so that its naturality squares are cells. -/
theorem exists_leftUnitLift :
    ∃ r : ∀ a : Chart k X, Chart.LiftOver (A := (hS.leftUnitFunctor hM).obj a) (B := a)
        (MD.tensorUnit.lApp a.obj) ((tensorUnit k G).lApp a.shape),
      ∀ {a b : Chart k X} (f : a ⟶ b),
        Chart.IsOver ((hS.leftUnitFunctor hM).map f ≫ (r b).lift) ((r a).lift ≫ f)
          (MD.tensorUnit.lNat f.hom).hom ((tensorUnit k G).lNat f.shape).hom := by
  refine Chart.exists_liftOver_natural hS.isSimpleFamily (hS.leftUnitFunctor hM)
    (Pseudofunctor.id (Chart k X))
    (fun a => MD.tensorUnit.lApp a.obj) (fun f => MD.tensorUnit.lNat f.hom)
    (fun a => (tensorUnit k G).lApp a.shape) (fun f => (tensorUnit k G).lNat f.shape)
    ?_ ?_ ?_ ?_ (I := fun g a => {x : a.shape.ι // a.shape.deg x = g})
    (fun {_ a} i => a.memberLift i.1 i.2) ?_ ?_ ?_ ?_
  · intro a b f g η
    exact MD.tensorUnit.leftUnitor.hom.naturality_naturality (f := f.hom) (g := g.hom) η.hom
  · intro a b f g η
    exact (tensorUnit k G).leftUnitor.hom.naturality_naturality (f := f.shape) (g := g.shape)
        η.shape
  · intro a b c f g
    exact MD.tensorUnit.leftUnitor.hom.naturality_comp f.hom g.hom
  · intro a b c f g
    exact (tensorUnit k G).leftUnitor.hom.naturality_comp f.shape g.shape
  · intro a Y φ ψ η θ h
    exact eq_of_whiskerLeft_cover
      (fun i : Σ g, {x : a.shape.ι // a.shape.deg x = g} =>
        ((hS.leftUnitFunctor hM).map (a.memberLift i.2.1 i.2.2)).shape)
      (fun w => ⟨⟨_, w.2, rfl⟩, rfl⟩) fun i => h i.1 i.2
  · intro a Y φ ψ m
    have hinj : Function.Injective fun i : Σ g, {x : a.shape.ι // a.shape.deg x = g} =>
        ((hS.leftUnitFunctor hM).map (a.memberLift i.2.1 i.2.2)).shape.tgt default := by
      intro i j hij
      obtain ⟨g, x, hx⟩ := i
      obtain ⟨g', x', hx'⟩ := j
      cases hij
      cases hx; cases hx'
      rfl
    obtain ⟨η, hη⟩ := exists_whiskerLeft_cover
      (fun i : Σ g, {x : a.shape.ι // a.shape.deg x = g} =>
        ((hS.leftUnitFunctor hM).map (a.memberLift i.2.1 i.2.2)).shape)
      ⟨hinj, fun w => ⟨⟨_, w.2, rfl⟩, rfl⟩⟩ fun i => m i.1 i.2
    exact ⟨η, fun g i => hη ⟨g, i⟩⟩
  · intro g a f
    let u := f.shape
    let E := Fintype.equivFin u.basis
    refine ⟨_, fun l => ⟨u.tgt (E.symm l), u.deg_tgt _⟩,
      fun l => Chart.Cell.ofShape hS.isSimpleFamily _ f (vectorι u (E.symm l)),
      fun l => tensorMap₂ (𝟙 (𝟙 (GradedTwoVect.unitObj k G))) (vectorπ u (E.symm l)), ?_⟩
    refine (E.symm.sum_comp fun b => tensorMap₂ (𝟙 (𝟙 (GradedTwoVect.unitObj k G))) (vectorπ u b) ≫
        tensorMap₂ (𝟙 (𝟙 (GradedTwoVect.unitObj k G))) (vectorι u b)).trans ?_
    have hb : ∀ b, tensorMap₂ (𝟙 (𝟙 (GradedTwoVect.unitObj k G))) (vectorπ u b) ≫ tensorMap₂
        (𝟙 (𝟙 (GradedTwoVect.unitObj k G))) (vectorι u b) = tensorMap₂
        (𝟙 (𝟙 (GradedTwoVect.unitObj k G))) (vectorπ u b ≫ vectorι u b) := fun b => by
      exact ((GradedTwoVect.tensor k G).map₂_comp (f := _ ×ₘ _) (g := _ ×ₘ _) (h := _ ×ₘ _)
        (𝟙 (𝟙 (GradedTwoVect.unitObj k G)) ×ₘ vectorπ u b) (𝟙 (𝟙 (GradedTwoVect.unitObj k G)) ×ₘ
            vectorι u b)).symm.trans
          (congrArg (tensorMap₂ · (vectorπ u b ≫ vectorι u b))
            (Category.comp_id (𝟙 (𝟙 (GradedTwoVect.unitObj k G)))))
    rw [Finset.sum_congr rfl fun b _ => hb b]
    exact sum_tensorMap₂_right u (𝟙 (GradedTwoVect.unitObj k G))
  · intro a
    exact hS.nonempty_leftUnitLiftOver hM a

/-- The basis of the functor of shapes of the product with the lift of a summand is one vector. -/
instance {g : G} {a : Chart k X} (x : {x : a.shape.ι // a.shape.deg x = g}) :
    Unique ((hS.rightUnitFunctor hM).map (a.memberLift x.1 x.2)).shape.basis :=
  { default := ((), ()), uniq := fun _ => rfl }

/-- The lifts of the right unitor can be chosen so that its naturality squares are cells. -/
theorem exists_rightUnitLift :
    ∃ r : ∀ a : Chart k X, Chart.LiftOver (A := (hS.rightUnitFunctor hM).obj a) (B := a)
        (MD.tensorUnit.rApp a.obj) ((tensorUnit k G).rApp a.shape),
      ∀ {a b : Chart k X} (f : a ⟶ b),
        Chart.IsOver ((hS.rightUnitFunctor hM).map f ≫ (r b).lift) ((r a).lift ≫ f)
          (MD.tensorUnit.rNat f.hom).hom ((tensorUnit k G).rNat f.shape).hom := by
  refine Chart.exists_liftOver_natural hS.isSimpleFamily (hS.rightUnitFunctor hM)
    (Pseudofunctor.id (Chart k X))
    (fun a => MD.tensorUnit.rApp a.obj) (fun f => MD.tensorUnit.rNat f.hom)
    (fun a => (tensorUnit k G).rApp a.shape) (fun f => (tensorUnit k G).rNat f.shape)
    ?_ ?_ ?_ ?_ (I := fun g a => {x : a.shape.ι // a.shape.deg x = g})
    (fun {_ a} i => a.memberLift i.1 i.2) ?_ ?_ ?_ ?_
  · intro a b f g η
    exact MD.tensorUnit.rightUnitor.hom.naturality_naturality (f := f.hom) (g := g.hom) η.hom
  · intro a b f g η
    exact (tensorUnit k G).rightUnitor.hom.naturality_naturality (f := f.shape) (g := g.shape)
        η.shape
  · intro a b c f g
    exact MD.tensorUnit.rightUnitor.hom.naturality_comp f.hom g.hom
  · intro a b c f g
    exact (tensorUnit k G).rightUnitor.hom.naturality_comp f.shape g.shape
  · intro a Y φ ψ η θ h
    exact eq_of_whiskerLeft_cover
      (fun i : Σ g, {x : a.shape.ι // a.shape.deg x = g} =>
        ((hS.rightUnitFunctor hM).map (a.memberLift i.2.1 i.2.2)).shape)
      (fun w => ⟨⟨_, w.1, rfl⟩, rfl⟩) fun i => h i.1 i.2
  · intro a Y φ ψ m
    have hinj : Function.Injective fun i : Σ g, {x : a.shape.ι // a.shape.deg x = g} =>
        ((hS.rightUnitFunctor hM).map (a.memberLift i.2.1 i.2.2)).shape.tgt default := by
      intro i j hij
      obtain ⟨g, x, hx⟩ := i
      obtain ⟨g', x', hx'⟩ := j
      cases hij
      cases hx; cases hx'
      rfl
    obtain ⟨η, hη⟩ := exists_whiskerLeft_cover
      (fun i : Σ g, {x : a.shape.ι // a.shape.deg x = g} =>
        ((hS.rightUnitFunctor hM).map (a.memberLift i.2.1 i.2.2)).shape)
      ⟨hinj, fun w => ⟨⟨_, w.1, rfl⟩, rfl⟩⟩ fun i => m i.1 i.2
    exact ⟨η, fun g i => hη ⟨g, i⟩⟩
  · intro g a f
    let u := f.shape
    let E := Fintype.equivFin u.basis
    refine ⟨_, fun l => ⟨u.tgt (E.symm l), u.deg_tgt _⟩,
      fun l => Chart.Cell.ofShape hS.isSimpleFamily _ f (vectorι u (E.symm l)),
      fun l => tensorMap₂ (vectorπ u (E.symm l)) (𝟙 (𝟙 (GradedTwoVect.unitObj k G))), ?_⟩
    refine (E.symm.sum_comp fun b => tensorMap₂ (vectorπ u b) (𝟙 (𝟙 (GradedTwoVect.unitObj k G))) ≫
        tensorMap₂ (vectorι u b) (𝟙 (𝟙 (GradedTwoVect.unitObj k G)))).trans ?_
    have hb : ∀ b, tensorMap₂ (vectorπ u b) (𝟙 (𝟙 (GradedTwoVect.unitObj k G))) ≫ tensorMap₂
        (vectorι u b) (𝟙 (𝟙 (GradedTwoVect.unitObj k G))) = tensorMap₂ (vectorπ u b ≫ vectorι u b)
        (𝟙 (𝟙 (GradedTwoVect.unitObj k G))) := fun b => by
      exact ((GradedTwoVect.tensor k G).map₂_comp (f := _ ×ₘ _) (g := _ ×ₘ _) (h := _ ×ₘ _)
        (vectorπ u b ×ₘ 𝟙 (𝟙 (GradedTwoVect.unitObj k G)))
            (vectorι u b ×ₘ 𝟙 (𝟙 (GradedTwoVect.unitObj k G)))).symm.trans
          (congrArg (tensorMap₂ (vectorπ u b ≫ vectorι u b))
            (Category.comp_id (𝟙 (𝟙 (GradedTwoVect.unitObj k G)))))
    rw [Finset.sum_congr rfl fun b _ => hb b]
    exact sum_tensorMap₂_left u (𝟙 (GradedTwoVect.unitObj k G))
  · intro a
    exact hS.nonempty_rightUnitLiftOver hM a

end IsSimpleGroup

end HigherFusion

end
