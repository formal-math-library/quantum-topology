/-
The unit chart and lifts of the unitors.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.AssocLift

/-!
# The unit chart

The monoidal unit is a member, so it has a chart over the unit of graded 2-vector spaces. On the
legs of a tensor product with it the unitors of the bicategory and those of graded 2-vector
spaces agree up to isomorphism.

## Main definitions and results

* `HigherFusion.IsSimpleGroup.unitChart`: the chart of the unit.
* `HigherFusion.IsSimpleGroup.shapeChart`: a chart of a given shape.
* `HigherFusion.IsSimpleGroup.nonempty_leftUnitLiftOver`,
  `HigherFusion.IsSimpleGroup.nonempty_rightUnitLiftOver`: the unitors have lifts.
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

omit [∀ a b : D, Preadditive (a ⟶ b)] [LocallyLinear k D]
  [∀ a b : D, HasFiniteBiproducts (a ⟶ b)] in
/-- The components of the left unitor are equivalences. -/
theorem isEquivalence_lApp (a : D) : IsEquivalence (MD.tensorUnit.lApp a) :=
  ⟨MD.tensorUnit.leftUnitor.inv.app a,
    ⟨{ hom := MD.tensorUnit.leftUnitor.unit.hom.as.app a
       inv := MD.tensorUnit.leftUnitor.unit.inv.as.app a
       hom_inv_id := congrArg (fun m => m.as.app a) MD.tensorUnit.leftUnitor.unit.hom_inv_id
       inv_hom_id := congrArg (fun m => m.as.app a) MD.tensorUnit.leftUnitor.unit.inv_hom_id }⟩,
    ⟨{ hom := MD.tensorUnit.leftUnitor.counit.hom.as.app a
       inv := MD.tensorUnit.leftUnitor.counit.inv.as.app a
       hom_inv_id := congrArg (fun m => m.as.app a) MD.tensorUnit.leftUnitor.counit.hom_inv_id
       inv_hom_id := congrArg (fun m => m.as.app a) MD.tensorUnit.leftUnitor.counit.inv_hom_id }⟩⟩

omit [∀ a b : D, Preadditive (a ⟶ b)] [LocallyLinear k D]
  [∀ a b : D, HasFiniteBiproducts (a ⟶ b)] in
/-- The components of the right unitor are equivalences. -/
theorem isEquivalence_rApp (a : D) : IsEquivalence (MD.tensorUnit.rApp a) :=
  ⟨MD.tensorUnit.rInvApp a, ⟨(MD.tensorUnit.rUnitIso a).symm⟩, ⟨MD.tensorUnit.rCounitIso a⟩⟩

/-- The legs of the unit over the unit of graded 2-vector spaces. -/
def unitLegs : Legs X (GradedTwoVect.unitObj k G) MD.tensorUnit.unit where
  leg _ := hS.one.choose
  proj _ := hS.one.choose_spec.choose
  unit _ := ⟨hS.one.choose_spec.choose_spec.1.some.symm⟩
  orth x y h := absurd (Subsingleton.elim (α := Unit) x y) h
  total := ⟨fun _ => hS.one.choose_spec.choose_spec.2.some.inv,
    fun _ => hS.one.choose_spec.choose_spec.2.some.hom, by
      change ∑ _x : Unit, _ = _
      rw [Fintype.sum_unique]
      exact Iso.inv_hom_id _⟩

/-- The chart of the unit. -/
@[implicit_reducible]
def unitChart : Chart k X :=
  ⟨GradedTwoVect.unitObj k G, MD.tensorUnit.unit, hS.unitLegs⟩

/-- A chart of a given shape. -/
@[implicit_reducible]
def shapeChart (A : GradedTwoVect k G) : Chart k X :=
  ⟨A, (hS.exists_obj A).choose, (hS.exists_obj A).choose_spec.some⟩

omit [LocallyLinear k D] [∀ a b : D, HasFiniteBiproducts (a ⟶ b)] in
include hS in
/-- A leg is any equivalence of members followed by the leg. -/
theorem nonempty_iso_legAt {A : GradedTwoVect k G} {a : D} (L : Legs X A a) (x : A.ι) {g : G}
    (h : A.deg x = g) {u : X g ⟶ X (A.deg x)} (hu : IsEquivalence u) :
    Nonempty (L.legAt x h ≅ u ≫ L.leg x) := by
  subst h
  exact (hS.parallel _ hu (IsEquivalence.id _)).map fun e =>
    (λ_ _).symm ≪≫ whiskerRightIso e.symm _

/-- The left unitor and the one of graded 2-vector spaces have lifts. -/
theorem nonempty_leftUnitLiftOver (A : Chart k X) :
    Nonempty (Chart.LiftOver (A := hS.tensorChart hM hS.unitChart A) (B := A)
      (MD.tensorUnit.lApp A.obj) ((GradedTwoVect.tensorUnit k G).lApp A.shape)) := by
  let P := hS.tensorChart hM hS.unitChart A
  suffices t : ∀ w : P.shape.ι, Nonempty (P.legs.leg w ≫ MD.tensorUnit.lApp A.obj ≅
      (A.eval _).obj (single (pointPlace w rfl) ≫
        (GradedTwoVect.tensorUnit k G).lApp A.shape)) from
    ⟨Chart.liftOver (Chart.liftOfLegs (A := P) (B := A) _ _ t)⟩
  rintro ⟨⟨⟩, x⟩
  let E := hS.pairHom 1 (A.shape.deg x) ≫
    MD.tensorHom hS.one.choose (𝟙 (X (A.shape.deg x)))
  obtain ⟨e⟩ := hS.nonempty_iso_legAt A.legs x (g := 1 * A.shape.deg x) (one_mul _).symm
    (u := E ≫ MD.tensorUnit.lApp _)
    (IsEquivalence.comp (IsEquivalence.comp (hS.isEquivalence_pairHom _ _)
      (SymBicatGeneral.isEquivalence_tensorHom MD.toTensorAssociator
        ⟨_, hS.one.choose_spec.choose_spec⟩ (IsEquivalence.id _))) (isEquivalence_lApp _))
  have hw : Nonempty (single (pointPlace (A := P.shape) ((), x) rfl) ≫
      (GradedTwoVect.tensorUnit k G).lApp A.shape ≅
      single (pointPlace (A := A.shape) x (one_mul _).symm)) :=
    ⟨relabel
      { toFun := fun _ => ()
        invFun := fun _ => Meet.mk () ((), x) rfl
        left_inv := fun p => Meet.ext (Subsingleton.elim (α := Unit) _ _) p.meet
        right_inv := fun _ => Subsingleton.elim (α := Unit) _ _ }
      (fun _ => Subsingleton.elim (α := Unit) _ _)
      fun p => congrArg (Equiv.punitProd A.shape.ι) p.meet⟩
  obtain ⟨hw⟩ := hw
  exact ⟨whiskerRightIso (whiskerLeftIso _ (MD.tensorHomIso (ρ_ _).symm (λ_ _).symm ≪≫
      (tensorator MD.tensor hS.one.choose (𝟙 _) (𝟙 _) (A.legs.leg x)).symm) ≪≫
        (α_ _ _ _).symm) _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (MD.tensorUnit.lNat _) ≪≫ (α_ _ _ _).symm ≪≫ e.symm ≪≫
    (A.evalSingle x (one_mul _).symm).symm ≪≫ (A.eval _).mapIso hw.symm⟩

/-- The right unitor and the one of graded 2-vector spaces have lifts. -/
theorem nonempty_rightUnitLiftOver (A : Chart k X) :
    Nonempty (Chart.LiftOver (A := hS.tensorChart hM A hS.unitChart) (B := A)
      (MD.tensorUnit.rApp A.obj) ((GradedTwoVect.tensorUnit k G).rApp A.shape)) := by
  let P := hS.tensorChart hM A hS.unitChart
  suffices t : ∀ w : P.shape.ι, Nonempty (P.legs.leg w ≫ MD.tensorUnit.rApp A.obj ≅
      (A.eval _).obj (single (pointPlace w rfl) ≫
        (GradedTwoVect.tensorUnit k G).rApp A.shape)) from
    ⟨Chart.liftOver (Chart.liftOfLegs (A := P) (B := A) _ _ t)⟩
  rintro ⟨x, ⟨⟩⟩
  let E := hS.pairHom (A.shape.deg x) 1 ≫
    MD.tensorHom (𝟙 (X (A.shape.deg x))) hS.one.choose
  obtain ⟨e⟩ := hS.nonempty_iso_legAt A.legs x (g := A.shape.deg x * 1) (mul_one _).symm
    (u := E ≫ MD.tensorUnit.rApp _)
    (IsEquivalence.comp (IsEquivalence.comp (hS.isEquivalence_pairHom _ _)
      (SymBicatGeneral.isEquivalence_tensorHom MD.toTensorAssociator
        (IsEquivalence.id _) ⟨_, hS.one.choose_spec.choose_spec⟩)) (isEquivalence_rApp _))
  have hw : Nonempty (single (pointPlace (A := P.shape) (x, ()) rfl) ≫
      (GradedTwoVect.tensorUnit k G).rApp A.shape ≅
      single (pointPlace (A := A.shape) x (mul_one _).symm)) :=
    ⟨relabel
      { toFun := fun _ => ()
        invFun := fun _ => Meet.mk () (x, ()) rfl
        left_inv := fun p => Meet.ext (Subsingleton.elim (α := Unit) _ _) p.meet
        right_inv := fun _ => Subsingleton.elim (α := Unit) _ _ }
      (fun _ => Subsingleton.elim (α := Unit) _ _)
      fun p => congrArg (Equiv.prodPUnit A.shape.ι) p.meet⟩
  obtain ⟨hw⟩ := hw
  exact ⟨whiskerRightIso (whiskerLeftIso _ (MD.tensorHomIso (λ_ _).symm (ρ_ _).symm ≪≫
      (tensorator MD.tensor (𝟙 _) (A.legs.leg x) hS.one.choose (𝟙 _)).symm) ≪≫
        (α_ _ _ _).symm) _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (MD.tensorUnit.rNat _) ≪≫ (α_ _ _ _).symm ≪≫ e.symm ≪≫
    (A.evalSingle x (mul_one _).symm).symm ≪≫ (A.eval _).mapIso hw.symm⟩

end IsSimpleGroup

end HigherFusion

end
