/-
The pentagonator on charts.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.ChartAssociator
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Coefficients

/-!
# The pentagonator on charts

Lifted to charts, the pentagonator of the bicategory is on shapes the pentagonator of a function
of four degrees: its naturality reduces it to the charts of members.

## Main results

* `HigherFusion.IsSimpleGroup.CoherentLifts.exists_isOver_pentagonator`: the function of four
  degrees.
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

/-- The long side of the pentagon on charts. -/
abbrev chartPentagonSource (A B C E : Chart k X) :=
  L.chartAssociator.tensorHom (L.chartAssociator.assocApp A B C) (𝟙 E) ≫ L.chartAssociator.assocApp
      A (L.chartAssociator.tensorObj B C) E ≫
    L.chartAssociator.tensorHom (𝟙 A) (L.chartAssociator.assocApp B C E)

/-- The short side of the pentagon on charts. -/
abbrev chartPentagonTarget (A B C E : Chart k X) :=
  L.chartAssociator.assocApp (L.chartAssociator.tensorObj A B) C E ≫ L.chartAssociator.assocApp A B
      (L.chartAssociator.tensorObj C E)

/-- On shapes, the pentagonator lifted to charts multiplies by a function of four degrees. -/
theorem exists_isOver_pentagonator : ∃ ω : (Fin 4 → G) → kˣ, ∀ A B C E : Chart k X,
    Chart.IsOver (L.chartPentagonSource A B C E) (L.chartPentagonTarget A B C E)
      (MD.pentagonator.app A.obj B.obj C.obj E.obj).hom
      ((GradedTwoVect.pentagonator ω).app A.shape B.shape C.shape E.shape).hom := by
  choose τ hτ using fun A B C E : Chart k X => Chart.exists_iso_of_hom hS.isSimpleFamily
    (p := L.chartPentagonSource A B C E) (q := L.chartPentagonTarget A B C E)
    (MD.pentagonator.app A.obj B.obj C.obj E.obj)
  let ξ : ∀ A B C E : Chart k X, pentagonSource A.shape B.shape C.shape E.shape ≅
      pentagonTarget A.shape B.shape C.shape E.shape := fun A B C E =>
    ⟨Chart.Cell.shape (τ A B C E).hom, Chart.Cell.shape (τ A B C E).inv,
      congrArg Chart.Cell.shape (τ A B C E).hom_inv_id,
      congrArg Chart.Cell.shape (τ A B C E).inv_hom_id⟩
  -- the coefficients at members
  let M := fun (v : Fin 4 → G) (i : Fin 4) => Chart.member k X (v i)
  choose c hc using fun v : Fin 4 → G => exists_eq_monoIso
    (pentagonEquiv (M v 0).shape (M v 1).shape (M v 2).shape (M v 3).shape)
    (pentagonEquiv_src _ _ _ _) (pentagonEquiv_tgt _ _ _ _)
    (injective_src_comp Function.injective_id Function.injective_id)
    (ξ (M v 0) (M v 1) (M v 2) (M v 3))
  have hu : ∀ v : Fin 4 → G,
      Subsingleton (pentagonSource (M v 0).shape (M v 1).shape (M v 2).shape (M v 3).shape).basis :=
    fun v => (pentagonEquiv _ _ _ _).subsingleton_congr.2
      ⟨fun _ _ => injective_src_comp Function.injective_id Function.injective_id
        (Subsingleton.elim (α := ((Unit × Unit) × Unit) × Unit) _ _)⟩
  let ω : (Fin 4 → G) → kˣ := fun v => c v ((pentagonEquiv (M v 0).shape (M v 1).shape
    (M v 2).shape (M v 3).shape).symm
      (Meet.mk ((((), ()), ()), ()) (((), ()), ((), ())) rfl))
  refine ⟨ω, fun A B C E => ?_⟩
  have hω : ∀ a b g h : G,
      Chart.Cell.shape (τ (Chart.member k X a) (Chart.member k X b) (Chart.member k X g)
        (Chart.member k X h)).hom =
      ((GradedTwoVect.pentagonator ω).app (Chart.member k X a).shape (Chart.member k X b).shape
        (Chart.member k X g).shape (Chart.member k X h).shape).hom := by
    intro a b g h
    refine (congrArg Iso.hom (hc ![a, b, g, h])).trans ?_
    rw [monoIso_hom]
    refine monoHom_congr (hs' := pentagonEquiv_src _ _ _ _) (ht' := pentagonEquiv_tgt _ _ _ _)
      (fun _ => rfl) fun p => ?_
    exact congrArg (fun z => (c ![a, b, g, h] z : k)) ((hu ![a, b, g, h]).elim p _)
  suffices hs : Chart.Cell.shape (τ A B C E).hom =
      ((GradedTwoVect.pentagonator ω).app A.shape B.shape C.shape E.shape).hom by
    rw [← hs, ← hτ]
    exact (τ A B C E).hom.over
  let u := fun x : ((A.shape.ι × B.shape.ι) × C.shape.ι) × E.shape.ι =>
    (tensorAssociator k G).tensorHom ((tensorAssociator k G).tensorHom
        ((tensorAssociator k G).tensorHom
      (single (pointPlace x.1.1.1 rfl)) (single (pointPlace x.1.1.2 rfl)))
      (single (pointPlace x.1.2 rfl))) (single (pointPlace x.2 rfl))
  have : ∀ x, Unique (u x).basis := fun x => { default := ((((), ()), ()), ()), uniq := fun _ =>
      rfl }
  refine eq_of_whiskerLeft_cover u (fun x => ⟨x, rfl⟩) fun x => ?_
  let f₁ := A.memberLift x.1.1.1 rfl
  let f₂ := B.memberLift x.1.1.2 rfl
  let f₃ := C.memberLift x.1.2 rfl
  let f₄ := E.memberLift x.2 rfl
  have h : L.chartAssociator.tensorHom (L.chartAssociator.tensorHom (L.chartAssociator.tensorHom f₁
      f₂) f₃) f₄ ◁ (τ A B C E).hom ≫
        (L.chartAssociator.pentagonTargetNat f₁ f₂ f₃ f₄).hom =
      (L.chartAssociator.pentagonSourceNat f₁ f₂ f₃ f₄).hom ≫ (τ _ _ _ _).hom ▷
        L.chartAssociator.tensorHom f₁ (L.chartAssociator.tensorHom f₂ (L.chartAssociator.tensorHom
            f₃ f₄)) :=
    Chart.Cell.ext_hom hS.isSimpleFamily (by
      change _ ◁ _ ≫ (MD.pentagonTargetNat f₁.hom f₂.hom f₃.hom f₄.hom).hom =
        (MD.pentagonSourceNat f₁.hom f₂.hom f₃.hom f₄.hom).hom ≫ _ ▷ _
      rw [hτ, hτ]
      exact MD.pentagonator.naturality f₁.hom f₂.hom f₃.hom f₄.hom)
  have h' := congrArg Chart.Cell.shape h
  change u x ◁ _ ≫ ((tensorAssociator k G).pentagonTargetNat f₁.shape f₂.shape f₃.shape
      f₄.shape).hom =
    ((tensorAssociator k G).pentagonSourceNat f₁.shape f₂.shape f₃.shape f₄.shape).hom ≫ _ ▷ _ at h'
  rw [hω] at h'
  exact (cancel_mono ((tensorAssociator k G).pentagonTargetNat f₁.shape f₂.shape f₃.shape
      f₄.shape).hom).1
    (h'.trans ((GradedTwoVect.pentagonator ω).naturality f₁.shape f₂.shape f₃.shape
      f₄.shape).symm)

end IsSimpleGroup.CoherentLifts

end HigherFusion

end
