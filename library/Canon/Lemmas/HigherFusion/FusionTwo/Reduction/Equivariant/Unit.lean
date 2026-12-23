/-
The unit equivalence of equivariant objects.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Assoc
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.UnitHom

/-!
# The unit of the action on equivariant objects

* `HigherFusion.Reduction.ModuleMerge.isCompat_unitNat`: the naturality cells of the unit commute
  with the squares over the given 1-morphisms.
* `HigherFusion.Reduction.ModuleMerge.unitTrans`: the transformation.
-/

universe w₁ v₁ u₁ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- A cube between four squares followed by a prism between two triangles. -/
theorem legsComm_triangle {a b a₁ b₁ La Lb La₁ Lb₁ R R' : B} {pa : a ⟶ a₁} {pb : b ⟶ b₁}
    {f : a ⟶ b} {f₁ : a₁ ⟶ b₁} {qa : La ⟶ La₁} {qb : Lb ⟶ Lb₁} {g : La ⟶ Lb} {g₁ : La₁ ⟶ Lb₁}
    {u : La ⟶ a} {u' : Lb ⟶ b} {v : La₁ ⟶ a₁} {v' : Lb₁ ⟶ b₁} {χ : La₁ ⟶ R} {χ' : Lb₁ ⟶ R'}
    {Fg : R ⟶ R'} {Fu : R ⟶ a₁} {Fu' : R' ⟶ b₁} {n : f ≫ pb ≅ pa ≫ f₁}
    {A₁ : g ≫ qb ≅ qa ≫ g₁} {Nχ : g₁ ≫ χ' ≅ χ ≫ Fg} {FN : Fg ≫ Fu' ≅ Fu ≫ f₁}
    {Ua : u ≫ pa ≅ qa ≫ v} {Ub : u' ≫ pb ≅ qb ≫ v'} {N : g ≫ u' ≅ u ≫ f}
    {N₁ : g₁ ≫ v' ≅ v ≫ f₁} (γ : v ≅ χ ≫ Fu) (γ' : v' ≅ χ' ≫ Fu')
    (hface : LegsComm (sqVPaste A₁ Ub) (sqVPaste Ua n) N.hom N₁.hom)
    (hγ : g₁ ◁ γ'.hom ≫ (pasteNat Nχ FN).hom = N₁.hom ≫ γ.hom ▷ f₁) :
    LegsComm (sqVPaste (pasteNat A₁ Nχ) (Ub ≪≫ whiskerLeftIso qb γ' ≪≫ (α_ _ _ _).symm))
      (sqVPaste (Ua ≪≫ whiskerLeftIso qa γ ≪≫ (α_ _ _ _).symm) n) N.hom FN.hom := by
  unfold LegsComm at *
  simp only [pasteNat, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.assoc] at hface hγ ⊢
  symm
  calc
    _ = 𝟙 _ ⊗≫ g ◁ Ub.hom ⊗≫ ((g ≫ qb) ◁ γ'.hom ≫ A₁.hom ▷ (χ' ≫ Fu')) ⊗≫
          qa ◁ (Nχ.hom ▷ Fu' ⊗≫ χ ◁ FN.hom) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ g ◁ Ub.hom ⊗≫ A₁.hom ▷ v' ⊗≫
          qa ◁ (g₁ ◁ γ'.hom ≫ (α_ g₁ χ' Fu').inv ≫ Nχ.hom ▷ Fu' ≫ (α_ χ Fg Fu').hom ≫
            χ ◁ FN.hom ≫ (α_ χ Fu f₁).inv) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ((α_ g u' pb).hom ≫ g ◁ Ub.hom ≫ (α_ g qb v').inv ≫ A₁.hom ▷ v' ≫
          (α_ qa g₁ v').hom ≫ qa ◁ N₁.hom) ⊗≫ qa ◁ γ.hom ▷ f₁ ⊗≫ 𝟙 _ := by
      rw [hγ]; bicategory
    _ = _ := by rw [← hface]; bicategory

end CategoryTheory.Bicategory

noncomputable section

namespace HigherFusion.Reduction.ModuleMerge

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u} [Bicategory.{w, v} M] {A : ModuleTwoCategory MC M}
  {K : Type} [Mul K] (W : ModuleMerge A K)

/-- The naturality cells of the unit are compatible. -/
theorem isCompat_unitNat {a b : Pointed W.mergeData.T} (φ : a ⟶ b) :
    Pointed.IsCompat (W.actPointed (𝟙 MC.tensorUnit.unit) φ ≫ W.unitPointed b)
      (W.unitPointed a ≫ φ) (A.unitNat φ.hom).hom := fun i => by
  have hface : LegsComm
      (sqVPaste (A.actNat (idNat (𝟙 MC.tensorUnit.unit)) (φ.sq i)) (A.unitNat (b.pt i)).symm)
      (sqVPaste (A.unitNat (a.pt i)).symm (φ.sq i))
      (A.unitNat φ.hom).hom (A.unitNat ((W.F i).map φ.hom)).hom := by
    refine legsComm_of_face _ _ _ _ _ _ ?_
    rw [← actNat_symm]
    exact A.face_unitNat (φ.sq i).symm
  have h := legsComm_triangle ((W.F i).γ a.obj) ((W.F i).γ b.obj) hface
    ((W.F i).γ_naturality φ.hom)
  exact legsComm_congr_right h ((W.F i).mapComp _ _).symm ((W.F i).mapComp _ _).symm
    (mapSquare_hom_comp_inv (W.F i).toPseudofunctor _).symm

/-- The unit as a transformation from acting with the unit to the identity. -/
def unitTrans :
    (Prod.sectR MC.tensorUnit.unit W.mergeData.Equivariant).toPseudofunctor.comp W.act ⟶
      Pseudofunctor.id W.mergeData.Equivariant where
  app a := ⟨W.unitPointed a.toPointed, W.mem_unitPointed a⟩
  naturality f := MergeData.Equivariant.isoMk
    (Pointed.isoMk (A.unitNat f.1.hom) (W.isCompat_unitNat f.1))
  naturality_naturality {_ _ f g} η := Pointed.hom₂_ext
    (A.unit.hom.naturality_naturality (f := f.1.hom) (g := g.1.hom) η.1)
  naturality_id a := Pointed.hom₂_ext (A.unit.hom.naturality_id a.obj)
  naturality_comp f g := Pointed.hom₂_ext (A.unit.hom.naturality_comp f.1.hom g.1.hom)

/-- The components are equivalences. -/
theorem isEquivalence_unitTrans_app (a : W.mergeData.Equivariant) :
    Bicategory.IsEquivalence (W.unitTrans.app a) :=
  MergeData.Equivariant.isEquivalence_of_hom _
    ⟨A.unit.inv.app a.obj, ⟨modAppIso A.unit.unit a.obj⟩, ⟨modAppIso A.unit.counit a.obj⟩⟩

end HigherFusion.Reduction.ModuleMerge
