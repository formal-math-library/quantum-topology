/-
The 2-unitors on charts.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.ChartTensorUnit
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Covers
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.ScalarTwoUnitors

/-!
# The 2-unitors on charts

Lifted to charts, the three 2-unitors of the bicategory are on shapes scalar 2-unitors: their
naturality reduces them to the charts of members.

## Main results

* `HigherFusion.IsSimpleGroup.CoherentLifts.exists_isOver_lambda`, `exists_isOver_mu`,
  `exists_isOver_rho`: the functions of two degrees.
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

namespace IsSimpleGroup.CoherentLifts

variable {hS : IsSimpleGroup k MD X} {hM : MD.IsLinear k} (L : hS.CoherentLifts hM)

/-- On shapes, `λ` lifted to charts multiplies by a function of two degrees. -/
theorem exists_isOver_lambda : ∃ c : G → G → kˣ, ∀ A B : Chart k X,
    Chart.IsOver (L.chartAssociator.tensorHom (L.chartTensorUnit.lApp A) (𝟙 B))
        (L.chartAssociator.assocApp L.chartTensorUnit.unit A B ≫ L.chartTensorUnit.lApp
        (L.chartAssociator.tensorObj A B))
      (MD.twoUnitors.lambda A.obj B.obj).hom
      ((scalarTwoUnitors c 1 1).lambda A.shape B.shape).hom := by
  choose τ hτ using fun A B : Chart k X => Chart.exists_iso_of_hom hS.isSimpleFamily
    (p := L.chartAssociator.tensorHom (L.chartTensorUnit.lApp A) (𝟙 B))
        (q := L.chartAssociator.assocApp L.chartTensorUnit.unit A B ≫ L.chartTensorUnit.lApp
        (L.chartAssociator.tensorObj A B)) (MD.twoUnitors.lambda A.obj B.obj)
  let M := fun g : G => Chart.member k X g
  choose c hc using fun g h : G => exists_eq_monoIso
    (lambdaEquiv (M g).shape (M h).shape) (lambdaEquiv_src _ _) (lambdaEquiv_tgt _ _)
    (injective_src_comp Function.injective_id Function.injective_id)
    (⟨Chart.Cell.shape (τ (M g) (M h)).hom, Chart.Cell.shape (τ (M g) (M h)).inv,
      congrArg Chart.Cell.shape (τ (M g) (M h)).hom_inv_id,
      congrArg Chart.Cell.shape (τ (M g) (M h)).inv_hom_id⟩ : _ ≅ _)
  refine ⟨fun g h => c g h (((), ()), ()), fun A B => ?_⟩
  have hp : ∀ g h : G, Chart.Cell.shape (τ (M g) (M h)).hom =
      ((scalarTwoUnitors (fun g h => c g h (((), ()), ())) 1 1).lambda (M g).shape (M h).shape).hom
          := fun g h => by
    refine (congrArg Iso.hom (hc g h)).trans ?_
    rw [monoIso_hom]
    refine monoHom_congr (hs' := lambdaEquiv_src _ _) (ht' := lambdaEquiv_tgt _ _) (fun _ => rfl)
      fun p => ?_
    exact congrArg (fun z => (c g h z : k)) (Subsingleton.elim (α := (Unit × Unit) × Unit) p
        (((), ()), ()))
  suffices hs : Chart.Cell.shape (τ A B).hom =
      ((scalarTwoUnitors (fun g h => c g h (((), ()), ())) 1 1).lambda A.shape B.shape).hom by
    rw [← hs, ← hτ]
    exact (τ A B).hom.over
  let u := fun x : (Unit × A.shape.ι) × B.shape.ι => (tensorAssociator k G).tensorHom
      ((tensorAssociator k G).tensorHom (𝟙 (tensorUnit k G).unit)
    (single (pointPlace x.1.2 rfl))) (single (pointPlace x.2 rfl))
  have : ∀ x, Unique (u x).basis := fun x => { default := (((), ()), ()), uniq := fun _ => rfl }
  refine eq_of_whiskerLeft_cover u (fun x => ⟨x, rfl⟩) fun x => ?_
  let f₁ := A.memberLift x.1.2 rfl
  let f₂ := B.memberLift x.2 rfl
  have h : L.chartAssociator.tensorHom (L.chartAssociator.tensorHom (𝟙 L.chartTensorUnit.unit) f₁)
      f₂ ◁ (τ A B).hom ≫ (pasteNat (L.chartAssociator.assocNat (𝟙 L.chartTensorUnit.unit) f₁ f₂)
      (L.chartTensorUnit.lNat (L.chartAssociator.tensorHom f₁ f₂))).hom =
      (L.chartAssociator.tensorNat (L.chartTensorUnit.lNat f₁) (idNat f₂)).hom ≫ (τ _ _).hom ▷
      L.chartAssociator.tensorHom f₁ f₂ :=
    Chart.Cell.ext_hom hS.isSimpleFamily (by
      change _ ◁ _ ≫ _ = _ ≫ _ ▷ _
      rw [hτ, hτ]
      exact MD.twoUnitors.lambda_naturality f₁.hom f₂.hom)
  have h' := congrArg Chart.Cell.shape h
  change u x ◁ _ ≫ (pasteNat ((tensorAssociator k G).assocNat (𝟙 (tensorUnit k G).unit) f₁.shape
      f₂.shape)
      ((tensorUnit k G).lNat ((tensorAssociator k G).tensorHom f₁.shape f₂.shape))).hom =
          ((tensorAssociator k G).tensorNat ((tensorUnit k G).lNat f₁.shape) (idNat f₂.shape)).hom
          ≫ _ ▷ _ at h'
  rw [hp] at h'
  exact (cancel_mono (pasteNat ((tensorAssociator k G).assocNat (𝟙 (tensorUnit k G).unit) f₁.shape
      f₂.shape)
      ((tensorUnit k G).lNat ((tensorAssociator k G).tensorHom f₁.shape f₂.shape))).hom).1
    (h'.trans ((scalarTwoUnitors (fun g h => c g h (((), ()), ())) 1 1).lambda_naturality f₁.shape
        f₂.shape).symm)

/-- On shapes, `μ` lifted to charts multiplies by a function of two degrees. -/
theorem exists_isOver_mu : ∃ c : G → G → kˣ, ∀ A B : Chart k X,
    Chart.IsOver (L.chartAssociator.tensorHom (L.chartTensorUnit.rApp A) (𝟙 B))
        (L.chartAssociator.assocApp A L.chartTensorUnit.unit B ≫ L.chartAssociator.tensorHom (𝟙 A)
        (L.chartTensorUnit.lApp B))
      (MD.twoUnitors.mu A.obj B.obj).hom
      ((scalarTwoUnitors 1 c 1).mu A.shape B.shape).hom := by
  choose τ hτ using fun A B : Chart k X => Chart.exists_iso_of_hom hS.isSimpleFamily
    (p := L.chartAssociator.tensorHom (L.chartTensorUnit.rApp A) (𝟙 B))
        (q := L.chartAssociator.assocApp A L.chartTensorUnit.unit B ≫ L.chartAssociator.tensorHom
        (𝟙 A) (L.chartTensorUnit.lApp B)) (MD.twoUnitors.mu A.obj B.obj)
  let M := fun g : G => Chart.member k X g
  choose c hc using fun g h : G => exists_eq_monoIso
    (muEquiv (M g).shape (M h).shape) (muEquiv_src _ _) (muEquiv_tgt _ _)
    (injective_src_comp Function.injective_id Function.injective_id)
    (⟨Chart.Cell.shape (τ (M g) (M h)).hom, Chart.Cell.shape (τ (M g) (M h)).inv,
      congrArg Chart.Cell.shape (τ (M g) (M h)).hom_inv_id,
      congrArg Chart.Cell.shape (τ (M g) (M h)).inv_hom_id⟩ : _ ≅ _)
  refine ⟨fun g h => c g h (((), ()), ()), fun A B => ?_⟩
  have hp : ∀ g h : G, Chart.Cell.shape (τ (M g) (M h)).hom =
      ((scalarTwoUnitors 1 (fun g h => c g h (((), ()), ())) 1).mu (M g).shape (M h).shape).hom :=
          fun g h => by
    refine (congrArg Iso.hom (hc g h)).trans ?_
    rw [monoIso_hom]
    refine monoHom_congr (hs' := muEquiv_src _ _) (ht' := muEquiv_tgt _ _) (fun _ => rfl)
      fun p => ?_
    exact congrArg (fun z => (c g h z : k)) (Subsingleton.elim (α := (Unit × Unit) × Unit) p
        (((), ()), ()))
  suffices hs : Chart.Cell.shape (τ A B).hom =
      ((scalarTwoUnitors 1 (fun g h => c g h (((), ()), ())) 1).mu A.shape B.shape).hom by
    rw [← hs, ← hτ]
    exact (τ A B).hom.over
  let u := fun x : (A.shape.ι × Unit) × B.shape.ι => (tensorAssociator k G).tensorHom
      ((tensorAssociator k G).tensorHom
    (single (pointPlace x.1.1 rfl)) (𝟙 (tensorUnit k G).unit)) (single (pointPlace x.2 rfl))
  have : ∀ x, Unique (u x).basis := fun x => { default := (((), ()), ()), uniq := fun _ => rfl }
  refine eq_of_whiskerLeft_cover u (fun x => ⟨x, rfl⟩) fun x => ?_
  let f₁ := A.memberLift x.1.1 rfl
  let f₂ := B.memberLift x.2 rfl
  have h : L.chartAssociator.tensorHom (L.chartAssociator.tensorHom f₁ (𝟙 L.chartTensorUnit.unit))
      f₂ ◁ (τ A B).hom ≫ (pasteNat (L.chartAssociator.assocNat f₁ (𝟙 L.chartTensorUnit.unit) f₂)
      (L.chartAssociator.tensorNat (idNat f₁) (L.chartTensorUnit.lNat f₂))).hom =
      (L.chartAssociator.tensorNat (L.chartTensorUnit.rNat f₁) (idNat f₂)).hom ≫ (τ _ _).hom ▷
      L.chartAssociator.tensorHom f₁ f₂ :=
    Chart.Cell.ext_hom hS.isSimpleFamily (by
      change _ ◁ _ ≫ _ = _ ≫ _ ▷ _
      rw [hτ, hτ]
      exact MD.twoUnitors.mu_naturality f₁.hom f₂.hom)
  have h' := congrArg Chart.Cell.shape h
  change u x ◁ _ ≫ (pasteNat ((tensorAssociator k G).assocNat f₁.shape (𝟙 (tensorUnit k G).unit)
      f₂.shape)
      ((tensorAssociator k G).tensorNat (idNat f₁.shape) ((tensorUnit k G).lNat f₂.shape))).hom =
          ((tensorAssociator k G).tensorNat ((tensorUnit k G).rNat f₁.shape) (idNat f₂.shape)).hom
          ≫ _ ▷ _ at h'
  rw [hp] at h'
  exact (cancel_mono (pasteNat ((tensorAssociator k G).assocNat f₁.shape (𝟙 (tensorUnit k G).unit)
      f₂.shape)
      ((tensorAssociator k G).tensorNat (idNat f₁.shape) ((tensorUnit k G).lNat f₂.shape))).hom).1
    (h'.trans ((scalarTwoUnitors 1 (fun g h => c g h (((), ()), ())) 1).mu_naturality f₁.shape
        f₂.shape).symm)

/-- On shapes, `ρ` lifted to charts multiplies by a function of two degrees. -/
theorem exists_isOver_rho : ∃ c : G → G → kˣ, ∀ A B : Chart k X,
    Chart.IsOver (L.chartTensorUnit.rApp (L.chartAssociator.tensorObj A B))
        (L.chartAssociator.assocApp A B L.chartTensorUnit.unit ≫ L.chartAssociator.tensorHom (𝟙 A)
        (L.chartTensorUnit.rApp B))
      (MD.twoUnitors.rho A.obj B.obj).hom
      ((scalarTwoUnitors 1 1 c).rho A.shape B.shape).hom := by
  choose τ hτ using fun A B : Chart k X => Chart.exists_iso_of_hom hS.isSimpleFamily
    (p := L.chartTensorUnit.rApp (L.chartAssociator.tensorObj A B))
        (q := L.chartAssociator.assocApp A B L.chartTensorUnit.unit ≫ L.chartAssociator.tensorHom
        (𝟙 A) (L.chartTensorUnit.rApp B)) (MD.twoUnitors.rho A.obj B.obj)
  let M := fun g : G => Chart.member k X g
  choose c hc using fun g h : G => exists_eq_monoIso
    (rhoEquiv (M g).shape (M h).shape) (rhoEquiv_src _ _) (rhoEquiv_tgt _ _)
    (injective_src_comp Function.injective_id Function.injective_id)
    (⟨Chart.Cell.shape (τ (M g) (M h)).hom, Chart.Cell.shape (τ (M g) (M h)).inv,
      congrArg Chart.Cell.shape (τ (M g) (M h)).hom_inv_id,
      congrArg Chart.Cell.shape (τ (M g) (M h)).inv_hom_id⟩ : _ ≅ _)
  refine ⟨fun g h => c g h (((), ()), ()), fun A B => ?_⟩
  have hp : ∀ g h : G, Chart.Cell.shape (τ (M g) (M h)).hom =
      ((scalarTwoUnitors 1 1 (fun g h => c g h (((), ()), ()))).rho (M g).shape (M h).shape).hom :=
          fun g h => by
    refine (congrArg Iso.hom (hc g h)).trans ?_
    rw [monoIso_hom]
    refine monoHom_congr (hs' := rhoEquiv_src _ _) (ht' := rhoEquiv_tgt _ _) (fun _ => rfl)
      fun p => ?_
    exact congrArg (fun z => (c g h z : k)) (Subsingleton.elim (α := (Unit × Unit) × Unit) p
        (((), ()), ()))
  suffices hs : Chart.Cell.shape (τ A B).hom =
      ((scalarTwoUnitors 1 1 (fun g h => c g h (((), ()), ()))).rho A.shape B.shape).hom by
    rw [← hs, ← hτ]
    exact (τ A B).hom.over
  let u := fun x : (A.shape.ι × B.shape.ι) × Unit => (tensorAssociator k G).tensorHom
      ((tensorAssociator k G).tensorHom
    (single (pointPlace x.1.1 rfl)) (single (pointPlace x.1.2 rfl))) (𝟙 (tensorUnit k G).unit)
  have : ∀ x, Unique (u x).basis := fun x => { default := (((), ()), ()), uniq := fun _ => rfl }
  refine eq_of_whiskerLeft_cover u (fun x => ⟨x, rfl⟩) fun x => ?_
  let f₁ := A.memberLift x.1.1 rfl
  let f₂ := B.memberLift x.1.2 rfl
  have h : L.chartAssociator.tensorHom (L.chartAssociator.tensorHom f₁ f₂)
      (𝟙 L.chartTensorUnit.unit) ◁ (τ A B).hom ≫ (pasteNat (L.chartAssociator.assocNat f₁ f₂
      (𝟙 L.chartTensorUnit.unit)) (L.chartAssociator.tensorNat (idNat f₁) (L.chartTensorUnit.rNat
      f₂))).hom = (L.chartTensorUnit.rNat (L.chartAssociator.tensorHom f₁ f₂)).hom ≫ (τ _ _).hom ▷
      L.chartAssociator.tensorHom f₁ f₂ :=
    Chart.Cell.ext_hom hS.isSimpleFamily (by
      change _ ◁ _ ≫ _ = _ ≫ _ ▷ _
      rw [hτ, hτ]
      exact MD.twoUnitors.rho_naturality f₁.hom f₂.hom)
  have h' := congrArg Chart.Cell.shape h
  change u x ◁ _ ≫ (pasteNat ((tensorAssociator k G).assocNat f₁.shape f₂.shape
      (𝟙 (tensorUnit k G).unit))
      ((tensorAssociator k G).tensorNat (idNat f₁.shape) ((tensorUnit k G).rNat f₂.shape))).hom =
          ((tensorUnit k G).rNat ((tensorAssociator k G).tensorHom f₁.shape f₂.shape)).hom ≫ _ ▷ _
          at h'
  rw [hp] at h'
  exact (cancel_mono (pasteNat ((tensorAssociator k G).assocNat f₁.shape f₂.shape
      (𝟙 (tensorUnit k G).unit))
      ((tensorAssociator k G).tensorNat (idNat f₁.shape) ((tensorUnit k G).rNat f₂.shape))).hom).1
    (h'.trans ((scalarTwoUnitors 1 1 (fun g h => c g h (((), ()), ()))).rho_naturality f₁.shape
        f₂.shape).symm)

end IsSimpleGroup.CoherentLifts

end HigherFusion

end
