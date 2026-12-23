/-
Associativity modifications commute with acting with an object.
-/
import Canon.HigherFusion.FusionTwo.EndTensor
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.ModuleMerge
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Obstruction.ModuleData

/-!
# Weak actions by module 2-functors act compatibly

The associativity modifications of a weak action by module 2-functors commute with the
comparisons of the module transformations, in the form that makes acting with each object an
endomorphism of the weak action.

* `HigherFusion.Reduction.ModuleMergeData.toModuleMerge`: the weak action in that form.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

open ModuleTwoFunctor

section

variable {B : Type u₂} [Bicategory.{w₂, v₂} B] {D : Type u₁} [Bicategory.{w₁, v₁} D] (L : B ⥤ᵖ D)
  {X Y Z : B} {P Q R : D} {x : X ⟶ Y} {y : Y ⟶ Z} {x' : P ⟶ Q} {y' : Q ⟶ R}
  {u u' : L.obj X ⟶ P} {v : L.obj Y ⟶ Q} {t : L.obj Z ⟶ R}

/-- Pasting an identity square with a changed leg before two others changes the first leg. -/
theorem squareComm_liftPaste_id (e : u ≅ u') (n : u' ≫ x' ≅ L.map x ≫ v)
    (n' : v ≫ y' ≅ L.map y ≫ t) :
    SquareComm
      (liftPaste L
        (whiskerRightIso e (𝟙 P) ≪≫ ρ_ u' ≪≫ (λ_ u').symm ≪≫
          whiskerRightIso (L.mapId X).symm u')
        (liftPaste L n n'))
      (liftPaste L (whiskerRightIso e x' ≪≫ n) n')
      (L.map₂ (λ_ (x ≫ y)).hom) (λ_ (x' ≫ y')).hom := by
  have hinv : (L.mapComp (𝟙 X) (x ≫ y)).inv ≫ L.map₂ (λ_ (x ≫ y)).hom =
      (L.mapId X).hom ▷ L.map (x ≫ y) ≫ (λ_ (L.map (x ≫ y))).hom := by
    rw [L.map₂_left_unitor, Iso.inv_hom_id_assoc]
  simp only [SquareComm, liftPaste, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]
  rw [← comp_whiskerRight (L.mapComp (𝟙 X) (x ≫ y)).inv, hinv]
  calc _ = 𝟙 _ ⊗≫ e.hom ▷ (x' ≫ y') ⊗≫ (n.hom ▷ y' ⊗≫ L.map x ◁ n'.hom) ⊗≫
        ((L.mapComp x y).inv ▷ t) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ e.hom ▷ (x' ≫ y') ⊗≫
        (𝟙 (L.obj X) ◁ (n.hom ▷ y' ⊗≫ L.map x ◁ n'.hom ⊗≫ (L.mapComp x y).inv ▷ t)) ⊗≫
        ((L.mapId X).inv ≫ (L.mapId X).hom) ▷ (L.map (x ≫ y) ≫ t) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ e.hom ▷ (x' ≫ y') ⊗≫
        (𝟙 (L.obj X) ◁ (n.hom ▷ y' ⊗≫ L.map x ◁ n'.hom ⊗≫ (L.mapComp x y).inv ▷ t) ≫
          (L.mapId X).inv ▷ (L.map (x ≫ y) ≫ t)) ⊗≫
        (L.mapId X).hom ▷ (L.map (x ≫ y) ≫ t) ⊗≫ 𝟙 _ := by
      rw [comp_whiskerRight]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

end

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {A : ModuleTwoCategory MC M}

/-- The comparison of an identity is the unit of acting with the object. -/
theorem idComparison_eq_unit (F : ModuleTwoFunctor A A) (c : C) (X : M) :
    idComparison F c X = ρ_ (F.χApp c X) ≪≫ (λ_ (F.χApp c X)).symm ≪≫
      whiskerRightIso ((actLeft A c).mapId (F.obj X)).symm (F.χApp c X) := by
  have h : (actLeft A c).mapId (F.obj X) = A.actIdIso c (F.obj X) :=
    Iso.ext (actLeft_mapId_hom A c (F.obj X))
  rw [h]
  rfl

/-- The comparison of a composite is a lift along acting with the object. -/
theorem comp_comparison_eq_liftPaste {N : Type u₃} [Bicategory.{w₃, v₃} N]
    {B : ModuleTwoCategory MC N} {F G H : ModuleTwoFunctor B A} (θ : F ⟶ G) (φ : G ⟶ H)
    (c : C) (X : N) :
    (θ ≫ φ).comparison c X = liftPaste (actLeft A c) (θ.comparison c X) (φ.comparison c X) :=
  Iso.ext ((comp_comparison_hom θ φ c X).trans
    (congrArg (fun z ↦ (pasteNat (θ.comparison c X) (φ.comparison c X)).hom ≫ z ▷ _)
      (actLeft_mapComp_inv A c (θ.trans.app X) (φ.trans.app X)).symm))

variable {k : Type w} [Field k] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)] {K : Type} [Mul K] (D : ModuleMergeData k K A)

/-- The associativity cells commute with acting with an object. -/
theorem ModuleMergeData.toMergeData_α_module {g h l u v n : K} (p : g * h = u) (q : h * l = v)
    (r : u * l = n) (s : g * v = n) (c : C) (X : M) :
    SquareComm
      (liftPaste (actLeft A c)
        (liftMap (actLeft A c) (chiLeft c (D.φ l)) ((D.m p).comparison c X))
        ((D.m r).comparison c X))
      (liftPaste (actLeft A c)
        (whiskerRightIso (assocχIso (D.φ g) (D.φ h) (D.φ l) c X) _ ≪≫
          sqVPaste ((D.m q).comparison c ((D.φ g).obj X))
            ((D.m q).trans.naturality ((D.φ g).χApp c X)))
        ((D.m s).comparison c X))
      ((actLeft A c).map₂ (D.toMergeData.α p q r s X).hom)
      (D.toMergeData.α p q r s (A.actObj c X)).hom := by
  have hΓ := (D.α p q r s).hom.2 c X
  refine lift_comp (actLeft A c) (n₂ := liftPaste (actLeft A c)
    (whiskerRightIso (assocχIso (D.φ g) (D.φ h) (D.φ l) c X) (𝟙 _) ≪≫
      idComparison ((D.φ g).comp ((D.φ h).comp (D.φ l))) c X)
    (liftPaste (actLeft A c) (preComparison (D.φ g) (D.m q) c X) ((D.m s).comparison c X)))
    ?_ ?_
  · refine Eq.trans ?_ (hΓ.trans ?_)
    · refine congrArg (_ ≫ ·) ?_
      rw [comp_comparison_eq_liftPaste, comp_comparison_eq_liftPaste]
      rfl
    · rw [comp_comparison_eq_liftPaste]
      rfl
  · rw [idComparison_eq_unit]
    exact squareComm_liftPaste_id (actLeft A c) (assocχIso (D.φ g) (D.φ h) (D.φ l) c X)
      (preComparison (D.φ g) (D.m q) c X) ((D.m s).comparison c X)

/-- The weak action, in the form that makes acting with an object an endomorphism. -/
def ModuleMergeData.toModuleMerge : ModuleMerge A K where
  F := D.φ
  m p := D.m p
  α p q r s X := D.toMergeData.α p q r s X
  α_natural p q r s _ _ f := D.toMergeData.α_natural p q r s f
  α_module p q r s c X := D.toMergeData_α_module p q r s c X

end HigherFusion.Reduction
