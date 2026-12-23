import Canon.HigherFusion.FusionTwo.ModuleCells
import Canon.CategoryTheory.Bicategory.Transformation
import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.Associator
import Canon.Lemmas.HigherFusion.FusionTwo.Module.SquarePasting

/-!
# The comparison `χ` of a composite of module 2-functors

The squares `compχNat` of a composite of two module 2-functors are those of a pseudonatural
transformation, and the components `compχApp` are equivalences.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {P : Type u₄} [Bicategory.{w₄, v₄} P]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {D : ModuleTwoCategory MC P}
  (F : ModuleTwoFunctor A B) (G : ModuleTwoFunctor B D)

/-- The source of `χ` of the composite, as a composite with the source of `χ^G`. -/
theorem compSource_mapId_hom (p : C × M) :
    ((((Pseudofunctor.id C).prod (F.toPseudofunctor.comp G.toPseudofunctor)).comp D.act).mapId
        p).hom =
      ((((Pseudofunctor.id C).prod F.toPseudofunctor).comp
        (((Pseudofunctor.id C).prod G.toPseudofunctor).comp D.act)).mapId p).hom := by
  obtain ⟨c, m⟩ := p
  change D.act.map₂ ((𝟙 (𝟙 c)) ×ₘ (G.map₂ (F.mapId m).hom ≫ (G.mapId _).hom)) ≫
      (D.act.mapId _).hom =
    D.act.map₂ ((𝟙 (𝟙 c)) ×ₘ G.map₂ (F.mapId m).hom) ≫
      D.act.map₂ (f := 𝟙 c ×ₘ G.map (𝟙 (F.obj m))) (g := 𝟙 (c, G.obj (F.obj m)))
        ((𝟙 (𝟙 c)) ×ₘ (G.mapId (F.obj m)).hom) ≫ (D.act.mapId _).hom
  rw [← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  exact Prod.ext (Category.id_comp _).symm rfl

/-- The source of `χ` of the composite has the composition constraints of that composite. -/
theorem compSource_mapComp_hom {p q r : C × M} (f : p ⟶ q) (g : q ⟶ r) :
    ((((Pseudofunctor.id C).prod (F.toPseudofunctor.comp G.toPseudofunctor)).comp D.act).mapComp
        f g).hom =
      ((((Pseudofunctor.id C).prod F.toPseudofunctor).comp
        (((Pseudofunctor.id C).prod G.toPseudofunctor).comp D.act)).mapComp f g).hom := by
  change D.act.map₂ ((𝟙 (f.1 ≫ g.1)) ×ₘ (G.map₂ (F.mapComp f.2 g.2).hom ≫ (G.mapComp _ _).hom)) ≫
      (D.act.mapComp _ _).hom =
    D.act.map₂ ((𝟙 (f.1 ≫ g.1)) ×ₘ G.map₂ (F.mapComp f.2 g.2).hom) ≫
      D.act.map₂ (f := (f.1 ≫ g.1) ×ₘ G.map (F.map f.2 ≫ F.map g.2))
        (g := (f.1 ×ₘ G.map (F.map f.2)) ≫ (g.1 ×ₘ G.map (F.map g.2)))
        ((𝟙 (f.1 ≫ g.1)) ×ₘ (G.mapComp (F.map f.2) (F.map g.2)).hom) ≫
        (D.act.mapComp _ _).hom
  rw [← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  exact Prod.ext (Category.id_comp _).symm rfl

/-- The pseudonatural transformation `χ` of the composite of two module 2-functors. -/
def compχ :
    ((Pseudofunctor.id C).prod (F.toPseudofunctor.comp G.toPseudofunctor)).comp D.act ⟶
      A.act.comp (F.toPseudofunctor.comp G.toPseudofunctor) where
  app p := compχApp F G p.1 p.2
  naturality f := compχNat F G f.1 f.2
  naturality_naturality η := pasteNat_natural
    ((preHom ((Pseudofunctor.id C).prod F.toPseudofunctor) G.χ).naturality_naturality η)
    ((postHom F.χ G.toPseudofunctor).naturality_naturality η)
  naturality_id p := by
    have h₁ := (preHom ((Pseudofunctor.id C).prod F.toPseudofunctor) G.χ).naturality_id p
    have h₂ := (postHom F.χ G.toPseudofunctor).naturality_id p
    rw [← compSource_mapId_hom, ← comp_comp_mapId_hom] at h₁
    rw [comp_comp_mapId_hom A.act] at h₂
    exact pasteNat_id h₁ h₂
  naturality_comp f g := by
    have h₁ := (preHom ((Pseudofunctor.id C).prod F.toPseudofunctor) G.χ).naturality_comp f g
    have h₂ := (postHom F.χ G.toPseudofunctor).naturality_comp f g
    rw [← compSource_mapComp_hom, ← comp_comp_mapComp_hom] at h₁
    rw [comp_comp_mapComp_hom A.act] at h₂
    exact pasteNat_comp h₁ h₂

/-- Every component of `χ` of a composite is an equivalence. -/
theorem compχ_isEquivalence :
    Pseudofunctor.StrongTrans.IsPseudonaturalEquivalence (compχ F G) := by
  intro p
  obtain ⟨e, he⟩ := G.χ_isEquivalence (p.1, F.obj p.2)
  obtain ⟨e', he'⟩ := F.χ_isEquivalence p
  have h₂ : IsEquivalence (G.map (F.χ.app p)) := by
    rw [← he']
    exact ⟨G.map e'.inv, ⟨(G.mapId _).symm ≪≫ G.map₂Iso e'.unit ≪≫ G.mapComp _ _⟩,
      ⟨(G.mapComp _ _).symm ≪≫ G.map₂Iso e'.counit ≪≫ G.mapId _⟩⟩
  have h₁ : IsEquivalence (G.χApp p.1 (F.obj p.2)) := by
    change IsEquivalence (G.χ.app (p.1, F.obj p.2))
    rw [← he]
    exact ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩
  obtain ⟨g₁, ⟨η₁⟩, ⟨ε₁⟩⟩ := h₁
  obtain ⟨g₂, ⟨η₂⟩, ⟨ε₂⟩⟩ := h₂
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (g := g₂ ≫ g₁)
    (η₁ ≪≫ whiskerLeftIso _ ((λ_ g₁).symm ≪≫ whiskerRightIso η₂ g₁ ≪≫ α_ _ g₂ g₁) ≪≫
      (α_ _ _ (g₂ ≫ g₁)).symm)
    (α_ g₂ g₁ _ ≪≫ whiskerLeftIso g₂ ((α_ g₁ _ _).symm ≪≫ whiskerRightIso ε₁ _ ≪≫ λ_ _) ≪≫
      ε₂), rfl⟩

end HigherFusion.ModuleTwoFunctor
