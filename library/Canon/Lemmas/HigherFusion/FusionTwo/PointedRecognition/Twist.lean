/-
Twisting coherent lifts by scalars of degrees.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.ChartPrisms

/-!
# Twisting coherent lifts

A function of three degrees rescales the associator of graded 2-vector spaces by a natural
automorphism and a scalar rescales the left unitor, so they twist coherent lifts. The
coefficients of the 2-unitors change accordingly.

## Main definitions and results

* `HigherFusion.IsSimpleGroup.CoherentLifts.twist`: the twisted lifts.
* `HigherFusion.IsSimpleGroup.CoherentLifts.chartLambda_twist`,
  `HigherFusion.IsSimpleGroup.CoherentLifts.chartMu_twist`,
  `HigherFusion.IsSimpleGroup.CoherentLifts.chartRho_twist`: the new coefficients.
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

/-- The automorphism of the associator by a function of three degrees. -/
def assocScalar (φ : G → G → G → kˣ) (A B C : GradedTwoVect k G) :
    (tensorAssociator k G).assocApp A B C ≅ (tensorAssociator k G).assocApp A B C :=
  monoIso (Equiv.refl _) (fun p => φ (A.deg p.1.1) (B.deg p.1.2) (C.deg p.2)) (refl_src _)
    (refl_tgt _)

theorem assocNat_assocScalar (φ : G → G → G → kˣ) {A B C A' B' C' : GradedTwoVect k G}
    (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    ((tensorAssociator k G).assocNat f g h).hom ≫
        (assocScalar φ A B C).hom ▷
          (tensorAssociator k G).tensorHom f ((tensorAssociator k G).tensorHom g h) =
      (tensorAssociator k G).tensorHom ((tensorAssociator k G).tensorHom f g) h ◁
          (assocScalar φ A' B' C').hom ≫ ((tensorAssociator k G).assocNat f g h).hom := by
  simp only [assocScalar, assocNat_eq, monoIso_hom, monoHom_whiskerRight, whiskerLeft_monoHom,
    monoHom_comp]
  refine monoHom_congr (fun _ => rfl) fun p => ?_
  simp only [Units.val_one, one_mul, mul_one]
  refine congrArg Units.val ?_
  have hp : _ = p.snd := p.meet
  rw [← hp]
  exact congr (congrArg₂ φ (deg_eq f p.fst.1.1).symm (deg_eq g p.fst.1.2).symm)
    (deg_eq h p.fst.2).symm

/-- The automorphism of the left unitor by a scalar. -/
def leftScalar (s : kˣ) (A : GradedTwoVect k G) :
    (tensorUnit k G).lApp A ≅ (tensorUnit k G).lApp A :=
  monoIso (Equiv.refl _) (fun _ => s) (refl_src _) (refl_tgt _)

theorem lNat_leftScalar (s : kˣ) {A A' : GradedTwoVect k G} (f : A ⟶ A') :
    ((tensorUnit k G).lNat f).hom ≫ (leftScalar s A).hom ▷ f =
      (tensorAssociator k G).tensorHom (𝟙 (tensorUnit k G).unit) f ◁ (leftScalar s A').hom ≫
        ((tensorUnit k G).lNat f).hom := by
  simp only [leftScalar, lNat_eq, monoIso_hom, monoHom_whiskerRight, whiskerLeft_monoHom,
    monoHom_comp]
  exact monoHom_congr (fun _ => rfl) fun _ => by simp

end GradedTwoVect

namespace IsSimpleGroup.CoherentLifts

variable {hS : IsSimpleGroup k MD X} {hM : MD.IsLinear k} (L : hS.CoherentLifts hM)

/-- Coherent lifts twisted by a function of three degrees and a scalar. -/
@[implicit_reducible]
def twist (φ : G → G → G → kˣ) (s : kˣ) : hS.CoherentLifts hM where
  assoc a := (L.assoc a).twist (assocScalar φ a.1.1.shape a.1.2.shape a.2.shape)
  assoc_isOver {a b} f := (L.assoc_isOver f).twist
    (assocScalar φ a.1.1.shape a.1.2.shape a.2.shape)
    (assocScalar φ b.1.1.shape b.1.2.shape b.2.shape)
    (assocNat_assocScalar φ f.1.1.shape f.1.2.shape f.2.shape)
  left a := (L.left a).twist (leftScalar s a.shape)
  left_isOver {a b} f := (L.left_isOver f).twist (leftScalar s a.shape) (leftScalar s b.shape)
    (lNat_leftScalar s f.shape)
  right := L.right
  right_isOver := L.right_isOver

variable (φ : G → G → G → kˣ) (s : kˣ)

/-- The lifts of the left unitor and the twisted ones are isomorphic. -/
abbrev leftTwistIso (A : Chart k X) :
    L.chartTensorUnit.lApp A ≅ (L.twist φ s).chartTensorUnit.lApp A :=
  (L.left A).twistIso (leftScalar s A.shape)

/-- The lifts of the associator and the twisted ones are isomorphic. -/
abbrev assocTwistIso (A B C : Chart k X) :
    L.chartAssociator.assocApp A B C ≅ (L.twist φ s).chartAssociator.assocApp A B C :=
  (L.assoc ((A, B), C)).twistIso (assocScalar φ A.shape B.shape C.shape)

/-- The twisted coefficient of `λ`. -/
theorem chartLambda_twist (a b : G) :
    (L.twist φ s).chartLambda a b = L.chartLambda a b * φ 1 a b := by
  let A := Chart.member k X a
  let B := Chart.member k X b
  have h : ((L.twist φ s).chartTwoUnitors.lambda A B).hom =
      (L.chartAssociator.tensorHomIso (L.leftTwistIso φ s A) (Iso.refl (𝟙 B))).inv ≫
        (L.chartTwoUnitors.lambda A B).hom ≫
        (L.assocTwistIso φ s _ A B).hom ▷ L.chartTensorUnit.lApp (L.chartAssociator.tensorObj A B) ≫
        (L.twist φ s).chartAssociator.assocApp hS.unitChart A B ◁
          (L.leftTwistIso φ s (L.chartAssociator.tensorObj A B)).hom :=
    Chart.Cell.ext_hom hS.isSimpleFamily (by
      change (MD.twoUnitors.lambda A.obj B.obj).hom =
        MD.tensorHom₂ (𝟙 _) (𝟙 _) ≫ (MD.twoUnitors.lambda A.obj B.obj).hom ≫ 𝟙 _ ▷ _ ≫ _ ◁ 𝟙 _
      simp)
  have h' := congrArg Chart.Cell.shape h
  change ((scalarTwoUnitors (L.twist φ s).chartLambda 1 1).lambda A.shape B.shape).hom =
    tensor₂ (leftScalar s A.shape).inv (𝟙 _) ≫
    ((scalarTwoUnitors L.chartLambda 1 1).lambda A.shape B.shape).hom ≫
        (assocScalar φ (tensorUnit k G).unit A.shape B.shape).hom ▷
      (tensorUnit k G).lApp ((tensorAssociator k G).tensorObj A.shape B.shape) ≫
    (tensorAssociator k G).assocApp (tensorUnit k G).unit A.shape B.shape ◁
        (leftScalar s ((tensorAssociator k G).tensorObj A.shape B.shape)).hom at h'
  simp only [scalarTwoUnitors, assocScalar, leftScalar, monoIso_hom, monoIso_inv, id_eq_monoHom,
    monoHom_whiskerRight, whiskerLeft_monoHom, tensor₂_monoHom, monoHom_comp] at h'
  have h'' := coefficient_eq_of_monoHom_eq _ _ _
    (injective_src_comp Function.injective_id Function.injective_id) h' (((), ()), ())
  simp only [mul_one] at h''
  refine Units.ext (h''.trans ?_)
  change (↑s⁻¹ : k) * (↑(L.chartLambda a b) * (↑(φ 1 a b) * ↑s)) =
    ↑(L.chartLambda a b * φ 1 a b)
  rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul]
  congr 1
  rw [mul_comm, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]

/-- The twisted coefficient of `μ`. -/
theorem chartMu_twist (a b : G) :
    (L.twist φ s).chartMu a b = L.chartMu a b * φ a 1 b * s := by
  let A := Chart.member k X a
  let B := Chart.member k X b
  have h : ((L.twist φ s).chartTwoUnitors.mu A B).hom =
      (L.chartTwoUnitors.mu A B).hom ≫
        (L.assocTwistIso φ s A hS.unitChart B).hom ▷ L.chartAssociator.tensorHom (𝟙 A)
            (L.chartTensorUnit.lApp B) ≫
        (L.twist φ s).chartAssociator.assocApp A hS.unitChart B ◁
          (L.chartAssociator.tensorHomIso (Iso.refl (𝟙 A)) (L.leftTwistIso φ s B)).hom :=
    Chart.Cell.ext_hom hS.isSimpleFamily (by
      change (MD.twoUnitors.mu A.obj B.obj).hom =
        (MD.twoUnitors.mu A.obj B.obj).hom ≫ 𝟙 _ ▷ _ ≫ _ ◁ MD.tensorHom₂ (𝟙 _) (𝟙 _)
      simp)
  have h' := congrArg Chart.Cell.shape h
  change ((scalarTwoUnitors 1 (L.twist φ s).chartMu 1).mu A.shape B.shape).hom =
    ((scalarTwoUnitors 1 L.chartMu 1).mu A.shape B.shape).hom ≫
    (assocScalar φ A.shape (tensorUnit k G).unit B.shape).hom ▷
      (tensorAssociator k G).tensorHom (𝟙 A.shape) ((tensorUnit k G).lApp B.shape) ≫
    (tensorAssociator k G).assocApp A.shape (tensorUnit k G).unit B.shape ◁
      tensor₂ (𝟙 (𝟙 A.shape)) (leftScalar s B.shape).hom at h'
  simp only [scalarTwoUnitors, assocScalar, leftScalar, monoIso_hom, id_eq_monoHom,
    monoHom_whiskerRight, whiskerLeft_monoHom, tensor₂_monoHom, monoHom_comp] at h'
  have h'' := coefficient_eq_of_monoHom_eq _ _ _
    (injective_src_comp Function.injective_id Function.injective_id) h' (((), ()), ())
  simp only [one_mul] at h''
  refine Units.ext (h''.trans ?_)
  change (↑(L.chartMu a b) : k) * (↑(φ a 1 b) * ↑s) = ↑(L.chartMu a b * φ a 1 b * s)
  rw [← Units.val_mul, ← Units.val_mul, mul_assoc]

/-- The twisted coefficient of `ρ`. -/
theorem chartRho_twist (a b : G) :
    (L.twist φ s).chartRho a b = L.chartRho a b * φ a b 1 := by
  let A := Chart.member k X a
  let B := Chart.member k X b
  have h : ((L.twist φ s).chartTwoUnitors.rho A B).hom =
      (L.chartTwoUnitors.rho A B).hom ≫
        (L.assocTwistIso φ s A B hS.unitChart).hom ▷ L.chartAssociator.tensorHom (𝟙 A)
            (L.chartTensorUnit.rApp B) :=
    Chart.Cell.ext_hom hS.isSimpleFamily (by
      change (MD.twoUnitors.rho A.obj B.obj).hom =
        (MD.twoUnitors.rho A.obj B.obj).hom ≫ 𝟙 _ ▷ _
      simp)
  have h' := congrArg Chart.Cell.shape h
  change ((scalarTwoUnitors 1 1 (L.twist φ s).chartRho).rho A.shape B.shape).hom =
    ((scalarTwoUnitors 1 1 L.chartRho).rho A.shape B.shape).hom ≫
    (assocScalar φ A.shape B.shape (tensorUnit k G).unit).hom ▷
      (tensorAssociator k G).tensorHom (𝟙 A.shape) ((tensorUnit k G).rApp B.shape) at h'
  simp only [scalarTwoUnitors, assocScalar, monoIso_hom,
    monoHom_whiskerRight, monoHom_comp] at h'
  have h'' := coefficient_eq_of_monoHom_eq _ _ _
    (injective_src_comp Function.injective_id Function.injective_id) h' (((), ()), ())
  refine Units.ext (h''.trans ?_)
  change (↑(L.chartRho a b) : k) * ↑(φ a b 1) = ↑(L.chartRho a b * φ a b 1)
  rw [Units.val_mul]

end IsSimpleGroup.CoherentLifts

end HigherFusion

end
