/-
The squares of the unit of induction commute with acting.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.InductionSquares

/-!
# The squares of the unit of induction commute with acting

For an object `c` of the monoidal bicategory, the comparisons of the unit with acting with `c`
lift the projections to those of the tautological transformations, so they carry the squares at
an equivariant object to those at its image.

* `HigherFusion.Reduction.ModuleMergeData.unitProj_lift`: the projections.
* `HigherFusion.Reduction.ModuleMergeData.unitSquare_lift`: the squares.
* `HigherFusion.Reduction.ModuleMergeData.isCompat_comparison`: compatibility.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

/-- A square pasted onto the image of a cell out of an identity. -/
theorem sqVPaste_mapSquare_trans {M : Type u₂} [Bicategory.{w₂, v₂} M] (T : M ⥤ᵖ M)
    {p a b q s : M} {c : p ⟶ T.obj a} {x : a ⟶ b} {v : b ⟶ q} {g : p ⟶ s} {c' : s ⟶ T.obj b}
    {x' : a ⟶ q} (n : g ≫ c' ≅ c ≫ T.map x) (κ : x' ≅ x ≫ v) :
    ((ρ_ c).inv ≫ c ◁ (T.mapId a).inv) ▷ T.map x' ≫
        (sqVPaste n.symm (T.mapSquare (λ_ x' ≪≫ κ))).hom =
      c ◁ (T.map₂Iso κ ≪≫ T.mapComp x v).hom ≫ (α_ _ _ _).inv ≫ n.inv ▷ T.map v ≫
        (α_ _ _ _).hom := by
  have hu : (T.mapId a).inv ▷ T.map x' ≫ (T.mapComp (𝟙 a) x').inv ≫ T.map₂ (λ_ x').hom =
      (λ_ (T.map x')).hom := by
    rw [T.map₂_left_unitor]; simp
  simp only [sqVPaste, Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, Category.assoc]
  calc _ = 𝟙 _ ⊗≫ c ◁ ((T.mapId a).inv ▷ T.map x' ≫ (T.mapComp (𝟙 a) x').inv ≫
        T.map₂ (λ_ x').hom) ⊗≫ c ◁ T.map₂ κ.hom ⊗≫ c ◁ (T.mapComp x v).hom ⊗≫
        n.inv ▷ T.map v ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [hu]; bicategory

/-- The image of a lift out of an identity leg, through the image of a cell. -/
theorem liftMapUnit_trans_hom {M : Type u₂} [Bicategory.{w₂, v₂} M] {L T : M ⥤ᵖ M}
    (χ : T.comp L ⟶ L.comp T) {X Y Q : M} {x : X ⟶ Y} {v : L.obj Y ⟶ Q}
    {x' : L.obj X ⟶ Q} (κ : x' ≅ L.map x ≫ v) :
    (liftMapUnit χ (λ_ x' ≪≫ κ)).hom =
      χ.app X ◁ (T.map₂Iso κ ≪≫ T.mapComp (L.map x) v).hom ≫ (α_ _ _ _).inv ≫
        (χ.naturality x).inv ▷ T.map v ≫ (α_ _ _ _).hom :=
  sqVPaste_mapSquare_trans T (χ.naturality x) κ

end HigherFusion.Reduction

namespace CategoryTheory.Bicategory

variable {B : Type u₂} [Bicategory.{w₂, v₂} B]

/-- The unitor of a composite against the square of an identity, split. -/
theorem legsComm_idSq_split {a b c : B} (p : a ⟶ b) (χ : b ⟶ c) {j : c ⟶ c} (i : 𝟙 c ≅ j) :
    LegsComm (λ_ (p ≫ χ))
      (((λ_ (p ≫ χ) ≪≫ (ρ_ (p ≫ χ)).symm) ≪≫ whiskerLeftIso (p ≫ χ) i) ≪≫ α_ p χ j)
      (𝟙 _) ((ρ_ χ).symm ≪≫ whiskerLeftIso χ i).hom := by
  simp [LegsComm]

/-- A lifted square out of identity legs, as commuting legs of the pasted squares. -/
theorem legsComm_of_lifted {a b a₁ b₁ Z Z₁ Va Vb : B} {x' : a ⟶ Z} {x : a ⟶ b} {v : b ⟶ Z}
    {P' : Z ⟶ Z₁} {P : b ⟶ b₁} {χb : b₁ ⟶ Vb} {Fv : Vb ⟶ Z₁} {p : a ⟶ a₁} {χa : a₁ ⟶ Va}
    {Fx : Va ⟶ Vb} {g : a₁ ⟶ b₁} {Fx' : Va ⟶ Z₁} (κ : x' ≅ x ≫ v) (n : v ≫ P' ≅ P ≫ χb ≫ Fv)
    (A : x ≫ P ≅ p ≫ g) (N : g ≫ χb ≅ χa ≫ Fx) (mk : Fx' ≅ Fx ≫ Fv)
    {σ : x' ≫ P' ≅ (p ≫ χa) ≫ Fx'} {m : χa ≫ Fx' ≅ g ≫ χb ≫ Fv}
    (hm : m.hom = χa ◁ mk.hom ≫ (α_ _ _ _).inv ≫ N.inv ▷ Fv ≫ (α_ _ _ _).hom)
    (h : SquareComm (pasteNat (λ_ x' ≪≫ κ) n) (pasteNat (λ_ (p ≫ χa)) m) A.hom σ.hom) :
    LegsComm σ (sqVPaste (pasteNat A N) (n ≪≫ (α_ _ _ _).symm)) κ.hom mk.hom := by
  simp only [SquareComm, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, hm] at h
  simp only [LegsComm, sqVPaste, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  symm
  calc
    _ = 𝟙 _ ⊗≫ σ.hom ⊗≫ (p ≫ χa) ◁ mk.hom ⊗≫ p ◁ (N.inv ≫ N.hom) ▷ Fv ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 a ◁ σ.hom ≫ (α_ _ _ _).inv ≫ (λ_ (p ≫ χa)).hom ▷ Fx' ≫ (α_ _ _ _).hom ≫
          p ◁ (χa ◁ mk.hom ≫ (α_ _ _ _).inv ≫ N.inv ▷ Fv ≫ (α_ _ _ _).hom) ≫
          (α_ _ _ _).inv) ⊗≫ p ◁ N.hom ▷ Fv ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [h]; bicategory

end CategoryTheory.Bicategory

namespace HigherFusion.Reduction.ModuleMergeData

open ModuleTwoFunctor

variable {k : Type w} [Field k] {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, CategoryTheory.Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, CategoryTheory.Linear k (a ⟶ b)]
  [LocallyLinear k M] [A.IsLinear k]
  [IsLocallyAdditive M] [IsLocallyAdditive (LinearModuleEnd k A)]
  {K : Type} [Group K] [Fintype K] (D : ModuleMergeData k K A)
  (hm : ∀ {g h u : K} (p : g * h = u) (X : M), IsEquivalence ((D.m p).trans.app X))
  (S : FamilyDirectSum D.part)
  (e : D.toModuleMerge.forgetModule ⟶ D.toModuleMerge.forgetModule.comp S.pt.1)
  (η : ∀ f, e ≫ preTransformation D.toModuleMerge.forgetModule (S.π f).hom ≅
    D.toModuleMerge.ptTransformation f)

/-- The comparison of the unit, lifting its component. -/
def unitLift (c : C) (X : D.toModuleMerge.mergeData.Equivariant) :
    𝟙 (A.actObj c X.obj) ≫ e.trans.app (D.toModuleMerge.equivariantModule.actObj c X) ≅
      (actLeft A c).map (e.trans.app X) ≫ S.pt.1.χApp c X.obj :=
  e.comparison c X ≪≫ whiskerLeftIso _ (unitLeg (chiLeft c S.pt.1) X.obj).symm

omit [IsLocallyAdditive M] [IsLocallyAdditive (LinearModuleEnd k A)] in
/-- The lift of a component against the comparison. -/
theorem unitLift_legs (c : C) (X : D.toModuleMerge.mergeData.Equivariant) :
    LegsComm (D.unitLift S e c X) (e.comparison c X) (𝟙 _)
      (unitLeg (chiLeft c S.pt.1) X.obj).hom := by
  unfold LegsComm
  refine ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)).trans ?_
  exact ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (whiskerLeft_inv_hom _ _)).trans (Category.comp_id _))).symm

omit [IsLocallyAdditive M] [IsLocallyAdditive (LinearModuleEnd k A)]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, CategoryTheory.Linear k (a ⟶ b)] [LocallyLinear k M]
  [A.IsLinear k] [Fintype K] in
/-- The comparison of a transformation against that of its restriction to equivariant objects. -/
theorem preComparison_forget_legs {F G : ModuleTwoFunctor A A} (θ : F ⟶ G) (c : C)
    (X : D.toModuleMerge.mergeData.Equivariant) :
    LegsComm (θ.comparison c X.obj)
      (preComparison D.toModuleMerge.forgetModule θ c X)
      (unitLeg (chiLeft c F) X.obj).hom (unitLeg (chiLeft c G) X.obj).hom :=
  LegsComm.sqVPaste_unit _ (LegsComm.inv (F.mapId (A.actObj c X.obj))
    (G.mapId (A.actObj c X.obj)) (θ.trans.legsComm_mapId (A.actObj c X.obj)))

omit [IsLocallyAdditive M] [IsLocallyAdditive (LinearModuleEnd k A)]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, CategoryTheory.Linear k (a ⟶ b)] [LocallyLinear k M]
  [A.IsLinear k] [Fintype K] in
/-- The tautological transformation against the lift of its component. -/
theorem ptTransformation_legs (f : K) (c : C) (X : D.toModuleMerge.mergeData.Equivariant) :
    LegsComm ((D.toModuleMerge.endo c).ptLift X.toPointed f)
      ((D.toModuleMerge.ptTransformation f).comparison c X) (𝟙 _)
      (unitLeg (chiLeft c (D.φ f)) X.obj).hom := by
  exact legsComm_idSq_split ((actLeft A c).map (X.pt f)) ((D.φ f).χApp c X.obj)
    ((D.φ f).mapId (A.actObj c X.obj)).symm

omit [IsLocallyAdditive M] [IsLocallyAdditive (LinearModuleEnd k A)] in
/-- The projections of the unit lift those at an object to those at its image. -/
theorem unitProj_lift (f : K) (c : C) (X : D.toModuleMerge.mergeData.Equivariant) :
    SquareComm
      (liftPaste (actLeft A c) (D.unitLift S e c X) ((S.π f).hom.comparison c X.obj))
      ((D.toModuleMerge.endo c).ptLift X.toPointed f)
      ((actLeft A c).map₂ (D.unitProj S e η f X).hom)
      (D.unitProj S e η f (D.toModuleMerge.equivariantModule.actObj c X)).hom := by
  refine SquareComm.of_split_legs (unitLeg (chiLeft c (D.φ f)) X.obj).hom_inv_id
    (liftPaste_legs (actLeft A c) (D.unitLift_legs S e c X)
      (D.preComparison_forget_legs (S.π f).hom c X))
    (D.ptTransformation_legs f c X) ?_
  refine Eq.trans ((η f).hom.2 c X) (congrArg (· ≫ _) (congrArg Iso.hom ?_))
  exact comp_comparison_eq_liftPaste _ _ c X

/-- The squares of the unit at an object lift to those at its image. -/
theorem unitSquare_lift (c : C) (X : D.toModuleMerge.mergeData.Equivariant) (h : K) :
    SquareComm
      (liftPaste (actLeft A c) (D.unitLift S e c X) ((D.shift hm S h).hom.comparison c X.obj))
      (liftPaste (actLeft A c) ((D.toModuleMerge.endo c).ptLift X.toPointed h)
        (liftMapUnit (chiLeft c (D.φ h)) (D.unitLift S e c X)))
      ((actLeft A c).map₂ (D.unitSquare hm S e η X h).hom)
      (D.unitSquare hm S e η (D.toModuleMerge.equivariantModule.actObj c X) h).hom := by
  unfold SquareComm
  refine D.eq_of_whiskerRight_image hm S (A.actObj c X.obj) fun {f u} p ↦ ?_
  refine lift_of_whiskerRight (actLeft A c)
    (r := liftPaste (actLeft A c)
      (liftMap (actLeft A c) (chiLeft c (D.φ h)) ((S.π f).hom.comparison c X.obj))
      ((D.m p).comparison c X.obj)) ?_
  refine (congr (congrArg (fun z ↦ SquareComm _ _ ((actLeft A c).map₂ z))
    (D.whiskerRight_unitSquare hm S e η X p))
    (D.whiskerRight_unitSquare hm S e η (D.toModuleMerge.equivariantModule.actObj c X) p)).mpr ?_
  let L := actLeft A c
  have hT : SquareComm (liftMapUnit (chiLeft c (D.φ h))
        ((D.toModuleMerge.endo c).ptLift X.toPointed f))
      (liftPaste L (liftMapUnit (chiLeft c (D.φ h)) (D.unitLift S e c X))
        (liftMap L (chiLeft c (D.φ h)) ((S.π f).hom.comparison c X.obj)))
      (L.map₂ (((D.φ h).map₂Iso (D.unitProj S e η f X).symm) ≪≫
        (D.φ h).mapComp _ _).hom)
      (((D.φ h).map₂Iso
        (D.unitProj S e η f (D.toModuleMerge.equivariantModule.actObj c X)).symm) ≪≫
        (D.φ h).mapComp _ _).hom :=
    SquareComm.of_split_legs (r := 𝟙 _) (Category.comp_id _)
      (liftMapUnit_legs (chiLeft c (D.φ h)) _)
      (liftPaste_legs L (liftMapUnit_legs (chiLeft c (D.φ h)) _) (LegsComm.refl _))
      (lift_comp L
        (liftMap_map₂ (chiLeft c (D.φ h)) (SquareComm.inv
          (L.map₂Iso (D.unitProj S e η f X))
          (D.unitProj S e η f (D.toModuleMerge.equivariantModule.actObj c X))
          (D.unitProj_lift S e η f c X)))
        (liftMap_liftPaste (chiLeft c (D.φ h)) _ _))
  exact lift_comp L (lift_associator_hom L _ _ _) <|
    lift_comp L (lift_whiskerLeft L _
      (lift_comp L (lift_associator_inv L _ _ _) (D.shiftIso_module hm S p c X.obj))) <|
    lift_comp L (D.unitProj_lift S e η u c X) <|
    lift_comp L (SquareComm.inv (L.map₂Iso (X.μ p))
      ((D.toModuleMerge.endo c).imageμ X p)
      ((D.toModuleMerge.endo c).imageμ_lift X p)) <|
    lift_comp L (lift_whiskerRight L (lift_whiskerLeft L _ hT) _) <|
    lift_comp L (lift_whiskerRight L (lift_associator_inv L _ _ _) _)
      (lift_associator_hom L _ _ _)

variable (hD : D.toMergeData.Defect fun _ _ _ _ ↦ (1 : k))

/-- The unit at the image of an object, as the image of the unit followed by the comparison. -/
theorem isCompat_unitLift (c : C) (X : D.toModuleMerge.mergeData.Equivariant) :
    Pointed.IsCompat
      (⟨e.trans.app (D.toModuleMerge.equivariantModule.actObj c X),
          D.unitSquare hm S e η (D.toModuleMerge.equivariantModule.actObj c X)⟩ :
        Pointed.Hom ((D.toModuleMerge.endo c).pointedObj X.toPointed)
          (D.inductionCone hm S (A.actObj c X.obj)).pointed)
      (D.toModuleMerge.actPointed (𝟙 c)
          (⟨e.trans.app X, D.unitSquare hm S e η X⟩ :
            Pointed.Hom X.toPointed (D.inductionCone hm S X.obj).pointed) ≫
        ((D.inductionLift hm S hD).χHom c X.obj).1)
      ((λ_ _).symm ≪≫ D.unitLift S e c X).hom := fun h ↦ by
  have e₀ : D.unitLift S e c X = λ_ _ ≪≫ ((λ_ _).symm ≪≫ D.unitLift S e c X) :=
    (Iso.self_symm_id_assoc _ _).symm
  have h₁ := pasteNat_of_lift (D.unitSquare_lift hm S e η c X h)
  replace h₁ := (congrArg (fun z ↦ SquareComm _ _ z _) (actLeft_actNat A c _)).mp h₁
  replace h₁ := (congrArg
    (fun z ↦ SquareComm (pasteNat z ((D.shift hm S h).hom.comparison c X.obj))
      (pasteNat ((D.toModuleMerge.endo c).ptLift X.toPointed h)
        (liftMapUnit (chiLeft c (D.φ h)) z))
      (A.actNat (idNat (𝟙 c)) (D.unitSquare hm S e η X h)).hom
      (D.unitSquare hm S e η (D.toModuleMerge.equivariantModule.actObj c X) h).hom) e₀).mp h₁
  have h₂ := legsComm_of_lifted ((λ_ _).symm ≪≫ D.unitLift S e c X)
    ((D.shift hm S h).hom.comparison c X.obj)
    (A.actNat (idNat (𝟙 c)) (D.unitSquare hm S e η X h))
    ((D.φ h).χNat (𝟙 c) (e.trans.app X))
    ((D.φ h).map₂Iso ((λ_ _).symm ≪≫ D.unitLift S e c X) ≪≫ (D.φ h).mapComp _ _)
    (liftMapUnit_trans_hom (chiLeft c (D.φ h)) _) h₁
  refine LegsComm.trans_right ((D.φ h).mapComp _ _).symm ?_ h₂
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id _))

/-- The unit's comparisons commute with the squares. -/
theorem isCompat_comparison (c : C) (X : D.toModuleMerge.mergeData.Equivariant) :
    Pointed.IsCompat
      ((𝟙 ((D.toModuleMerge.endo c).pointedObj X.toPointed)) ≫
        (⟨e.trans.app (D.toModuleMerge.equivariantModule.actObj c X),
            D.unitSquare hm S e η (D.toModuleMerge.equivariantModule.actObj c X)⟩ :
          Pointed.Hom ((D.toModuleMerge.endo c).pointedObj X.toPointed)
            (D.inductionCone hm S (A.actObj c X.obj)).pointed))
      (D.toModuleMerge.actPointed (𝟙 c)
          (⟨e.trans.app X, D.unitSquare hm S e η X⟩ :
            Pointed.Hom X.toPointed (D.inductionCone hm S X.obj).pointed) ≫
        ((D.inductionLift hm S hD).χHom c X.obj).1 ≫
          ((D.inductionLift hm S hD).map (𝟙 (A.actObj c X.obj))).1)
      (e.comparison c X).hom := by
  let L := D.inductionLift hm S hD
  let κ := Pointed.isoMk _ (D.isCompat_unitLift hm S e η hD c X)
  let ι : (L.map (𝟙 (A.actObj c X.obj))).1 ≅ 𝟙 _ :=
    Pointed.isoMk (S.pt.1.mapId (A.actObj c X.obj)) (L.isCompat_mapId (A.actObj c X.obj))
  let i := λ_ _ ≪≫ κ ≪≫ whiskerLeftIso _ ((ρ_ _).symm ≪≫ whiskerLeftIso _ ι.symm)
  have hi : i.hom.1 = (e.comparison c X).hom := by
    change (λ_ _).hom ≫ ((λ_ _).inv ≫ (D.unitLift S e c X).hom) ≫
      (actLeft A c).map (e.trans.app X) ◁ (unitLeg (chiLeft c S.pt.1) X.obj).hom = _
    refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
      ((Iso.hom_inv_id_assoc _ _).trans ?_)
    exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (whiskerLeft_inv_hom _ _)).trans (Category.comp_id _))
  exact hi ▸ i.hom.2

end HigherFusion.Reduction.ModuleMergeData
