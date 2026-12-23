/-
Lifts of the associator components.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric
import Canon.Lemmas.Bicategory.MonoidalTransformationTransport
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Gauge
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Members
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.TensorFunctor

/-!
# Lifts of the associator

On the legs of a triple tensor product the associator of the bicategory and the reassociation of
summands agree up to isomorphism, as parallel equivalences out of a member are isomorphic.

## Main results

* `HigherFusion.IsSimpleGroup.nonempty_assocLiftOver`: the associator has lifts.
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

namespace IsSimpleGroup

variable (hS : IsSimpleGroup k MD X) (hM : MD.IsLinear k)

omit [LocallyLinear k D] [∀ a b : D, HasFiniteBiproducts (a ⟶ b)] in
theorem isEquivalence_pairHom (g h : G) : IsEquivalence (hS.pairHom g h) :=
  (hS.mul g h).choose_spec

omit [∀ a b : D, Preadditive (a ⟶ b)] [LocallyLinear k D]
  [∀ a b : D, HasFiniteBiproducts (a ⟶ b)] in
/-- The components of the associator are equivalences. -/
theorem isEquivalence_assocApp (a b c : D) : IsEquivalence (MD.assocApp a b c) :=
  ⟨_, ⟨MD.assocUnitIso a b c⟩, ⟨MD.assocCounitIso a b c⟩⟩

omit [∀ a b : D, HasFiniteBiproducts (a ⟶ b)] in
/-- The leg of a product on the right is any equivalence followed by the product of the legs. -/
theorem nonempty_iso_legAt_right {A B C : GradedTwoVect k G} {a b c : D} (LA : Legs X A a)
    (LB : Legs X B b) (LC : Legs X C c) (x : A.ι) (y : B.ι) (z : C.ι) {g : G}
    (h : (GradedTwoVect.tensorObj A (GradedTwoVect.tensorObj B C)).deg (x, (y, z)) = g)
    {u : X g ⟶ MD.tensorObj (X (A.deg x)) (MD.tensorObj (X (B.deg y)) (X (C.deg z)))}
    (hu : IsEquivalence u) :
    Nonempty ((hS.tensorLegs hM LA (hS.tensorLegs hM LB LC)).legAt (x, (y, z)) h ≅
      u ≫ MD.tensorHom (LA.leg x) (MD.tensorHom (LB.leg y) (LC.leg z))) := by
  subst h
  let P := hS.pairHom (A.deg x) (B.deg y * C.deg z)
  let P' := hS.pairHom (B.deg y) (C.deg z)
  obtain ⟨e⟩ := hS.parallel _ hu (u' := P ≫ MD.tensorHom (𝟙 _) P')
    (IsEquivalence.comp (hS.isEquivalence_pairHom _ _)
      (SymBicatGeneral.isEquivalence_tensorHom MD.toTensorAssociator (IsEquivalence.id _)
        (hS.isEquivalence_pairHom _ _)))
  exact ⟨whiskerLeftIso P ((MD.tensorHomIso (λ_ (LA.leg x)).symm (Iso.refl _)) ≪≫
      (tensorator MD.tensor (𝟙 _) (LA.leg x) P' _).symm) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso e.symm _⟩

omit [∀ a b : D, HasFiniteBiproducts (a ⟶ b)] in
/-- The legs of a triple product followed by the associator are the legs of the reassociated
product. -/
theorem nonempty_iso_leg_assoc {A B C : GradedTwoVect k G} {a b c : D} (LA : Legs X A a)
    (LB : Legs X B b) (LC : Legs X C c) (x : A.ι) (y : B.ι) (z : C.ι) :
    Nonempty ((hS.tensorLegs hM (hS.tensorLegs hM LA LB) LC).leg ((x, y), z) ≫
        MD.assocApp a b c ≅
      (hS.tensorLegs hM LA (hS.tensorLegs hM LB LC)).legAt (x, (y, z))
        (show (GradedTwoVect.tensorObj A (GradedTwoVect.tensorObj B C)).deg (x, (y, z)) =
          A.deg x * B.deg y * C.deg z from (mul_assoc _ _ _).symm)) := by
  let Q := hS.pairHom (A.deg x * B.deg y) (C.deg z)
  let Q' := hS.pairHom (A.deg x) (B.deg y)
  obtain ⟨e⟩ := hS.nonempty_iso_legAt_right hM LA LB LC x y z
    (g := A.deg x * B.deg y * C.deg z) (mul_assoc _ _ _).symm
    (u := (Q ≫ MD.tensorHom Q' (𝟙 _)) ≫ MD.assocApp _ _ _)
    (IsEquivalence.comp (IsEquivalence.comp (hS.isEquivalence_pairHom _ _)
      (SymBicatGeneral.isEquivalence_tensorHom MD.toTensorAssociator (hS.isEquivalence_pairHom _ _)
        (IsEquivalence.id _))) (isEquivalence_assocApp _ _ _))
  exact ⟨whiskerRightIso (whiskerLeftIso Q (MD.tensorHomIso (Iso.refl _) (λ_ (LC.leg z)).symm ≪≫
      (tensorator MD.tensor Q' _ (𝟙 _) (LC.leg z)).symm) ≪≫ (α_ _ _ _).symm) _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (MD.assocNat _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ e.symm⟩

/-- The associator and the reassociation of summands have lifts. -/
theorem nonempty_assocLiftOver (A B C : Chart k X) :
    Nonempty (Chart.LiftOver (A := hS.tensorChart hM (hS.tensorChart hM A B) C)
      (B := hS.tensorChart hM A (hS.tensorChart hM B C))
      (MD.assocApp A.obj B.obj C.obj)
      ((GradedTwoVect.tensorAssociator k G).assocApp A.shape B.shape C.shape)) := by
  let P := hS.tensorChart hM (hS.tensorChart hM A B) C
  let Q := hS.tensorChart hM A (hS.tensorChart hM B C)
  suffices t : ∀ w : P.shape.ι, Nonempty (P.legs.leg w ≫ MD.assocApp A.obj B.obj C.obj ≅
      (Q.eval _).obj (single (pointPlace w rfl) ≫
        (GradedTwoVect.tensorAssociator k G).assocApp A.shape B.shape C.shape)) from
    ⟨Chart.liftOver (Chart.liftOfLegs (A := P) (B := Q) _ _ t)⟩
  rintro ⟨⟨x, y⟩, z⟩
  obtain ⟨e⟩ := hS.nonempty_iso_leg_assoc hM A.legs B.legs C.legs x y z
  have hw : Nonempty (single (pointPlace (A := P.shape) ((x, y), z) rfl) ≫
      (GradedTwoVect.tensorAssociator k G).assocApp A.shape B.shape C.shape ≅
      single (pointPlace (A := Q.shape) (x, (y, z)) (mul_assoc _ _ _).symm)) :=
    ⟨relabel
      { toFun := fun _ => ()
        invFun := fun _ => Meet.mk () ((x, y), z) rfl
        left_inv := fun p => Meet.ext (Subsingleton.elim (α := Unit) _ _) p.meet
        right_inv := fun _ => Subsingleton.elim (α := Unit) _ _ }
      (fun _ => Subsingleton.elim (α := Unit) _ _)
      fun p => congrArg (Equiv.prodAssoc A.shape.ι B.shape.ι C.shape.ι) p.meet⟩
  obtain ⟨hw⟩ := hw
  exact ⟨e ≪≫ (Q.evalSingle (x, (y, z)) (mul_assoc _ _ _).symm).symm ≪≫
    (Q.eval _).mapIso hw.symm⟩

end IsSimpleGroup

end HigherFusion

end
