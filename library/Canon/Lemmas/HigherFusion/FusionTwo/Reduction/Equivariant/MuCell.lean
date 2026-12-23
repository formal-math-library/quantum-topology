/-
The middle triangle of equivariant objects.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.SplitSquares
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Unit

/-!
# The middle triangle on equivariant objects

The middle triangle cells commute with the squares over the given 1-morphisms: a face of the
action and the unit equation of a module 2-functor.

* `HigherFusion.Reduction.ModuleMerge.isCompat_mu`: compatibility.
-/

universe w₁ v₁ u₁ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- Invertible 2-cells commute with two squares when their inverses do with the inverse squares. -/
theorem legsComm_of_inv {a a' b b' : B} {x : a ⟶ b} {x' : a' ⟶ b'} {u u₂ : a ⟶ a'}
    {v v₂ : b ⟶ b'} {n : u ≫ x' ≅ x ≫ v} {m : u₂ ≫ x' ≅ x ≫ v₂} (s : u ≅ u₂) (t : v ≅ v₂)
    (h : m.inv ≫ s.inv ▷ x' = x ◁ t.inv ≫ n.inv) : LegsComm n m s.hom t.hom := by
  have := congrArg (fun z => n.hom ≫ x ◁ t.hom ≫ z ≫ s.hom ▷ x' ≫ m.hom) h
  simpa [LegsComm] using this.symm

/-- An equation between pasted cells, read between a pasted square and two 2-cells. -/
theorem sqVPaste_step_eq {P Q R S T O V : B} {u : P ⟶ S} {Fα : S ⟶ T} {FG : T ⟶ O}
    {α : P ⟶ Q} {x : Q ⟶ R} {χ₁ : R ⟶ T} {y : R ⟶ V} {χ : V ⟶ O} {xy η : Q ⟶ V}
    {r : P ⟶ V} {Fr : S ⟶ O} (ω : u ≫ Fα ≅ α ≫ x ≫ χ₁) (N : y ≫ χ ≅ χ₁ ≫ FG)
    (mc : xy ≅ x ≫ y) (γ : η ≅ xy) {s : α ≫ η ⟶ r} {t : Fα ≫ FG ⟶ Fr} {n : u ≫ Fr ⟶ r ≫ χ}
    (h : ω.hom ▷ FG ⊗≫ (α ≫ x) ◁ N.inv ⊗≫ α ◁ (mc.inv ≫ γ.inv) ▷ χ ⊗≫ s ▷ χ =
      𝟙 _ ⊗≫ u ◁ t ⊗≫ n) :
    (sqVPaste ω.symm (whiskerRightIso (γ ≪≫ mc) χ ≪≫ α_ x y χ ≪≫ whiskerLeftIso x N ≪≫
        (α_ x χ₁ FG).symm)).inv ≫ s ▷ χ = u ◁ t ≫ n := by
  simp only [sqVPaste, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv,
    Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ (ω.hom ▷ FG ⊗≫ (α ≫ x) ◁ N.inv ⊗≫ α ◁ (mc.inv ≫ γ.inv) ▷ χ ⊗≫ s ▷ χ) ⊗≫
          𝟙 _ := by bicategory
    _ = _ := by rw [h]; bicategory

end CategoryTheory.Bicategory

namespace HigherFusion.Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u} [Bicategory.{w, v} M] {A : ModuleTwoCategory MC M}

/-- The composition comparison and a left unitor, as the comparison of acting with an object. -/
theorem actComp_leftUnitor (c : C) {X Y Z : M} {x : X ⟶ Y} {y : Y ⟶ Z} {z : X ⟶ Z}
    (e : x ≫ y ≅ z) :
    (A.actComp (𝟙 c) (𝟙 c) x y ≪≫ A.actHomIso (λ_ (𝟙 c)) e).hom =
      ((actLeft A c).mapComp x y).inv ≫ (actLeft A c).map₂ e.hom := by
  have h : A.act.map₂ (f := (𝟙 c ≫ 𝟙 c) ×ₘ (x ≫ y)) (g := 𝟙 c ×ₘ z)
        ((λ_ (𝟙 c)).hom ×ₘ e.hom) =
      A.act.map₂ (f := (𝟙 c ≫ 𝟙 c) ×ₘ (x ≫ y)) (g := 𝟙 c ×ₘ (x ≫ y))
          ((λ_ (𝟙 c)).hom ×ₘ 𝟙 (x ≫ y)) ≫
        A.act.map₂ (f := 𝟙 c ×ₘ (x ≫ y)) (g := 𝟙 c ×ₘ z) (𝟙 (𝟙 c) ×ₘ e.hom) := by
    rw [← A.act.map₂_comp]
    exact congrArg A.act.map₂ (Prod.ext (Category.comp_id _).symm (Category.id_comp _).symm)
  rw [actLeft_mapComp_inv, actLeft_map₂]
  exact (congrArg (_ ≫ ·) h).trans (Category.assoc _ _ _).symm

namespace ModuleMerge

variable {K : Type} [Mul K] (W : ModuleMerge A K)

/-- The unit equation of a module 2-functor between the squares of the middle triangle. -/
theorem legsComm_mu_step (c : C) (a : M) (i : K) :
    LegsComm (W.idStep (MC.tensorUnit.rApp c) a i)
      (sqVPaste ((W.F i).ω c MC.tensorUnit.unit a).symm (W.unitStep c a i))
      (A.mu c ((W.F i).obj a)).hom
      ((W.F i).toPseudofunctor.map₂Iso (A.mu c a) ≪≫ (W.F i).mapComp _ _).hom := by
  refine legsComm_of_inv _ _ ?_
  have h := (W.F i).unit_axiom c a
  rw [actComp_leftUnitor] at h
  exact sqVPaste_step_eq _ _ _ _ h

/-- The middle triangle cells are compatible. -/
theorem isCompat_mu (c : C) (a : Pointed W.mergeData.T) :
    Pointed.IsCompat (W.actPointed (MC.tensorUnit.rApp c) (𝟙 a))
      (W.assocPointed c MC.tensorUnit.unit a ≫ W.actPointed (𝟙 c) (W.unitPointed a))
      (A.mu c a.obj).hom := fun i => by
  have h₁ : LegsComm (A.actNat (idNat (MC.tensorUnit.rApp c)) (idNat (a.pt i)).symm)
      (sqVPaste (A.assocIdNat c MC.tensorUnit.unit (a.pt i)).symm
        (A.actNat (idNat (𝟙 c)) (A.unitNat (a.pt i)).symm))
      (A.mu c a.obj).hom (A.mu c ((W.F i).obj a.obj)).hom := by
    have h := LegsComm.of_squareComm (A.face_mu c (a.pt i))
    rw [show idNat (a.pt i) = (idNat (a.pt i)).symm.symm from rfl, actNat_symm,
      show A.unitNat (a.pt i) = (A.unitNat (a.pt i)).symm.symm from rfl, actNat_symm] at h
    have e := congrArg Iso.symm (sqVPaste_symm (A.assocIdNat c MC.tensorUnit.unit (a.pt i)).symm
      (A.actNat (idNat (𝟙 c)) (A.unitNat (a.pt i)).symm))
    exact (congrArg (fun z => LegsComm _ z _ _) e).mpr h
  have h := sqPaste2_legs h₁ (W.legsComm_mu_step c a.obj i)
  replace h := Eq.mp (congrArg (fun m => LegsComm _ m _ _) (pasteNat_sqVPaste _ _ _ _)) h
  replace h := (W.actSq_id (MC.tensorUnit.rApp c) a i).comp h
  erw [Category.id_comp, Category.id_comp] at h
  have hT : SquareComm
      (sqVPaste (W.assocSq c MC.tensorUnit.unit a i) (W.actSq (𝟙 c) (W.unitPointed a) i))
      (sqVPaste (pasteNat (A.assocIdNat c MC.tensorUnit.unit (a.pt i)).symm
          ((W.F i).ω c MC.tensorUnit.unit a.obj).symm)
        (pasteNat (A.actNat (idNat (𝟙 c)) (A.unitNat (a.pt i)).symm) (W.unitStep c a.obj i)))
      (Iso.refl _).hom (Iso.refl _).hom := by
    refine (W.assocSq_split c MC.tensorUnit.unit a i).sqVPaste ?_
    have h := W.actSq_unitPointed c a i
    rwa [show (splitLeg c ((W.F i).χApp c (A.actObj MC.tensorUnit.unit a.obj))
        (Iso.refl (((W.endo MC.tensorUnit.unit).pointedObj a).pt i))).hom =
      (W.splitEnd c MC.tensorUnit.unit a i).hom from congrArg (fun t => t ▷ _ ≫ (α_ _ _ _).hom)
        ((congrArg (· ≫ _) ((actLeft A c).map₂_id _)).trans (Category.id_comp _))] at h
  have hT' := SquareComm.inv (Iso.refl _) (Iso.refl _) hT
  have hfin := LegsComm.congr_ends (Iso.refl _).symm (Iso.refl _).symm
    (SquareComm.refl _) hT' h
  refine LegsComm.trans_right ((W.F i).mapComp _ _).symm ?_ hfin
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id _))

end ModuleMerge

end HigherFusion.Reduction
