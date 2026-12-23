/-
The squares of the unit of induction.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Induction
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.PointTransformation

/-!
# The squares of the unit of induction

Let a module transformation from forgetting to forgetting followed by the sum have the
1-morphisms into the images as composites with the projections.  It then has squares over the
1-morphisms that permute the summands: after a projection they are the merging cells.  They are
natural.

* `HigherFusion.Reduction.ModuleMergeData.unitSquare`: the squares.
* `HigherFusion.Reduction.ModuleMergeData.isCompat_unitSquare`: naturality.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace CategoryTheory.Bicategory

variable {B : Type u₂} [Bicategory.{w₂, v₂} B]

/-- A commuting square of cells between squares, as commuting legs of the squares. -/
theorem legsComm_of_squareComm_cells {a a' b b' c c' a₀ b₀ : B} {F : a ⟶ b} {θa : a ⟶ a'}
    {θb : b ⟶ b'} {Sa : a' ⟶ c} {Sb : b' ⟶ c'} {F' : a' ⟶ b'} {G : c ⟶ c'} {P : a ⟶ a₀}
    {P' : b ⟶ b₀} {H : a₀ ⟶ b₀} {T : a₀ ⟶ c} {T' : b₀ ⟶ c'} (ν : F ≫ θb ≅ θa ≫ F')
    (nS : F' ≫ Sb ≅ Sa ≫ G) (nP : F ≫ P' ≅ P ≫ H) (τ : H ≫ T' ≅ T ≫ G)
    (σ : θa ≫ Sa ≅ P ≫ T) (σ' : θb ≫ Sb ≅ P' ≫ T')
    (h : SquareComm (pasteNat ν nS) (pasteNat nP τ) σ.hom σ'.hom) :
    LegsComm (sqVPaste nP σ') (sqVPaste σ nS) ν.hom τ.hom := by
  simp only [SquareComm, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom] at h
  simp only [LegsComm, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ (((α_ F θb Sb).inv ≫ ν.hom ▷ Sb ≫ (α_ θa F' Sb).hom ≫ θa ◁ nS.hom ≫
          (α_ θa Sa G).inv) ≫ σ.hom ▷ G) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← h]; bicategory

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

/-- The component of the unit followed by a projection. -/
def unitProj (f : K) (X : D.toModuleMerge.mergeData.Equivariant) :
    e.trans.app X ≫ (S.π f).hom.trans.app X.obj ≅ X.pt f where
  hom := (η f).hom.1.as.app X
  inv := (η f).inv.1.as.app X
  hom_inv_id := congrArg (fun Γ ↦ Γ.1.as.app X) (η f).hom_inv_id
  inv_hom_id := congrArg (fun Γ ↦ Γ.1.as.app X) (η f).inv_hom_id

omit [IsLocallyAdditive M] [IsLocallyAdditive (LinearModuleEnd k A)] in
/-- The projections of the unit are natural. -/
theorem unitProj_natural (f : K) {X Y : D.toModuleMerge.mergeData.Equivariant} (x : X ⟶ Y) :
    SquareComm (pasteNat (e.trans.naturality x) ((S.π f).hom.trans.naturality x.1.hom))
      (x.1.sq f) (D.unitProj S e η f X).hom (D.unitProj S e η f Y).hom := by
  have h := (η f).hom.1.as.naturality x
  refine Eq.trans h (congrArg (· ≫ _) (congrArg Iso.hom ?_))
  exact naturality_comp_eq_pasteNat _ _ x

/-- The value of a square of the unit after a projection. -/
def unitSquareAfter (X : D.toModuleMerge.mergeData.Equivariant) {f h u : K} (p : f * h = u) :
    (e.trans.app X ≫ (D.shift hm S h).hom.trans.app X.obj) ≫
        (D.φ h).map ((S.π f).hom.trans.app X.obj) ≫ (D.m p).trans.app X.obj ≅
      (X.pt h ≫ (D.φ h).map (e.trans.app X)) ≫
        (D.φ h).map ((S.π f).hom.trans.app X.obj) ≫ (D.m p).trans.app X.obj :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ appIso (D.shiftIso hm S p) X.obj) ≪≫
    D.unitProj S e η u X ≪≫ (X.μ p).symm ≪≫
    whiskerRightIso (whiskerLeftIso (X.pt h)
      ((D.φ h).toPseudofunctor.map₂Iso (D.unitProj S e η f X).symm ≪≫
        (D.φ h).toPseudofunctor.mapComp _ _)) _ ≪≫
    whiskerRightIso (α_ _ _ _).symm _ ≪≫ α_ _ _ _

/-- The squares of the unit exist. -/
theorem exists_unitSquare (X : D.toModuleMerge.mergeData.Equivariant) (h : K) :
    ∃ sq : e.trans.app X ≫ (D.shift hm S h).hom.trans.app X.obj ≅
        X.pt h ≫ (D.φ h).map (e.trans.app X),
      ∀ {f u : K} (p : f * h = u),
        whiskerRightIso sq ((D.φ h).map ((S.π f).hom.trans.app X.obj) ≫
          (D.m p).trans.app X.obj) = D.unitSquareAfter hm S e η X p :=
  D.exists_whiskerRight_image hm S X.obj fun p ↦ D.unitSquareAfter hm S e η X p

/-- **The squares of the unit.** -/
def unitSquare (X : D.toModuleMerge.mergeData.Equivariant) (h : K) :
    e.trans.app X ≫ (D.shift hm S h).hom.trans.app X.obj ≅
      X.pt h ≫ (D.φ h).map (e.trans.app X) :=
  (D.exists_unitSquare hm S e η X h).choose

/-- The defining property of the squares. -/
theorem whiskerRight_unitSquare (X : D.toModuleMerge.mergeData.Equivariant) {f h u : K}
    (p : f * h = u) :
    (D.unitSquare hm S e η X h).hom ▷ ((D.φ h).map ((S.π f).hom.trans.app X.obj) ≫
      (D.m p).trans.app X.obj) = (D.unitSquareAfter hm S e η X p).hom :=
  congrArg Iso.hom ((D.exists_unitSquare hm S e η X h).choose_spec p)

/-- The squares of the unit are natural. -/
theorem unitSquare_natural {X Y : D.toModuleMerge.mergeData.Equivariant} (x : X ⟶ Y) (h : K) :
    SquareComm (pasteNat (e.trans.naturality x) ((D.shift hm S h).hom.trans.naturality x.1.hom))
      (pasteNat (x.1.sq h) ((D.φ h).toPseudofunctor.mapSquare (e.trans.naturality x)))
      (D.unitSquare hm S e η X h).hom (D.unitSquare hm S e η Y h).hom := by
  unfold SquareComm
  refine D.eq_of_whiskerRight_image hm S Y.obj fun {f u} p ↦ ?_
  refine squareComm_of_whiskerRight
    (r := pasteNat ((D.φ h).toPseudofunctor.mapSquare ((S.π f).hom.trans.naturality x.1.hom))
      ((D.m p).trans.naturality x.1.hom)) ?_
  refine (congr (congrArg (fun z ↦ SquareComm _ _ z) (D.whiskerRight_unitSquare hm S e η X p))
    (D.whiskerRight_unitSquare hm S e η Y p)).mpr ?_
  have hη := SquareComm.inv _ _ (D.unitProj_natural S e η f x)
  have hT := (SquareComm.map (D.φ h).toPseudofunctor hη).comp
    (SquareComm.mapComp_hom (D.φ h).toPseudofunctor (e.trans.naturality x)
      ((S.π f).hom.trans.naturality x.1.hom))
  exact (SquareComm.associator_hom _ _ _).comp <|
    (((SquareComm.associator_inv _ _ _).comp (D.shiftIso_natural hm S p x.1.hom)).whiskerLeft
      _).comp <|
    (D.unitProj_natural S e η u x).comp <|
    (SquareComm.inv _ _ (x.2 p)).comp <|
    ((hT.whiskerLeft _).whiskerRight _).comp <|
    ((SquareComm.associator_inv _ _ _).whiskerRight _).comp (SquareComm.associator_hom _ _ _)

/-- The squares commute with the cells of naturality, as commuting legs. -/
theorem isCompat_unitSquare {X Y : D.toModuleMerge.mergeData.Equivariant} (x : X ⟶ Y) (h : K) :
    LegsComm (Pointed.compSq x.1
        (⟨e.trans.app Y, D.unitSquare hm S e η Y⟩ :
          Pointed.Hom Y.toPointed (D.inductionCone hm S Y.obj).pointed) h)
      (Pointed.compSq
        (⟨e.trans.app X, D.unitSquare hm S e η X⟩ :
          Pointed.Hom X.toPointed (D.inductionCone hm S X.obj).pointed)
        (⟨S.pt.1.map x.1.hom, fun i ↦ (D.shift hm S i).hom.trans.naturality x.1.hom⟩ :
          Pointed.Hom (D.inductionCone hm S X.obj).pointed
            (D.inductionCone hm S Y.obj).pointed) h)
      (e.trans.naturality x).hom
      ((D.φ h).map₂ (e.trans.naturality x).hom) :=
  legsComm_congr_right
    (legsComm_of_squareComm_cells _ _ _ _ _ _ (D.unitSquare_natural hm S e η x h))
    ((D.φ h).toPseudofunctor.mapComp _ _).symm ((D.φ h).toPseudofunctor.mapComp _ _).symm
    (mapSquare_hom_comp_inv (D.φ h).toPseudofunctor _).symm

end HigherFusion.Reduction.ModuleMergeData
