/-
Split and merged products of 1-morphisms of a bicategory.
-/
import Canon.Lemmas.Bicategory.SquareCalculus
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.TensorMonoidalityCore
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.MonadSplits

/-!
# Split and merged products

Two composable 1-morphisms that are split into two factors each are merged again after the two
middle factors have changed their order (`FarTopology.Fusion.mergeIso`). These are the plain cells
of the cocycle law of a composite half-braiding.

* `FurtherProofs.EmergentFermions.core_mapMerge`: pseudofunctors preserve the merging.
* `FurtherProofs.EmergentFermions.core_cocycleTransport`: the cocycle law along readings.
* `FurtherProofs.EmergentFermions.core_tensorCocycle`: the two ways of merging the products of
  three factors agree.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {Q : Type u₁} [Bicategory.{w₁, v₁} Q]

/-- **The two ways of splitting a product of two threefold composites agree.** -/
theorem core_tensorCocycle {o₀ o₁ o₂ o₃ p₁ p₂ p₃ q₂ q₃ s : Q} {A₁ : o₀ ⟶ o₁} {A₂ : o₁ ⟶ o₂}
    {A₃ : o₂ ⟶ o₃} {A₁₂ : o₀ ⟶ o₂} {A₂₃ : o₁ ⟶ o₃} {Al Ar : o₀ ⟶ o₃} {B₁ : o₁ ⟶ p₁}
    {B₂ : o₂ ⟶ p₂} {B₃ : o₃ ⟶ p₃} {C₂ : p₁ ⟶ p₂} {C₃ : p₂ ⟶ p₃} {C₂₃ : p₁ ⟶ p₃}
    {D₂ : p₂ ⟶ q₂} {D₃ : p₃ ⟶ q₃} {E : q₂ ⟶ q₃} {F : q₃ ⟶ s} {G : p₃ ⟶ s} {H₂ : o₂ ⟶ q₂}
    {H₃ : o₃ ⟶ q₃} {Hl Hr : o₃ ⟶ s} {K₃ : q₂ ⟶ s} {K₂ : p₁ ⟶ q₂} {K₂₃ : p₁ ⟶ s}
    (rg : Ar ≅ Al) (rh : Hr ≅ Hl) (gl : Al ≅ A₁₂ ≫ A₃) (g₁₂ : A₁₂ ≅ A₁ ≫ A₂)
    (gr : Ar ≅ A₁ ≫ A₂₃) (g₂₃ : A₂₃ ≅ A₂ ≫ A₃) (hl : Hl ≅ H₃ ≫ F) (h₃ : H₃ ≅ B₃ ≫ D₃)
    (hr : Hr ≅ B₃ ≫ G) (h₂₃ : G ≅ D₃ ≫ F) (h₂ : H₂ ≅ B₂ ≫ D₂) (c : C₂₃ ≅ C₂ ≫ C₃)
    (N₁₂ : A₂ ≫ B₂ ≅ B₁ ≫ C₂) (N₁₃ : A₃ ≫ B₃ ≅ B₂ ≫ C₃) (N₂₃ : C₃ ≫ D₃ ≅ D₂ ≫ E)
    (Nl : A₃ ≫ H₃ ≅ H₂ ≫ E) (Nr : A₂₃ ≫ B₃ ≅ B₁ ≫ C₂₃) (ν₃ : K₃ ≅ E ≫ F) (ν₂ : K₂ ≅ C₂ ≫ D₂)
    (ν₂₃ : K₂₃ ≅ C₂₃ ≫ G) (τ : K₂₃ ⟶ K₂ ≫ K₃)
    (hg : rg.hom ≫ gl.hom ≫ g₁₂.hom ▷ A₃ = gr.hom ≫ A₁ ◁ g₂₃.hom ≫ (α_ _ _ _).inv)
    (hh : rh.hom ≫ hl.hom ≫ h₃.hom ▷ F = hr.hom ≫ B₃ ◁ h₂₃.hom ≫ (α_ _ _ _).inv)
    (hNl : SquareComm Nl (CategoryTheory.Bicategory.pasteNat N₁₃ N₂₃) h₂.hom h₃.hom)
    (hNr : LegsComm Nr (Bicategory.sqVPaste N₁₂ N₁₃) g₂₃.hom c.hom)
    (hτ : τ = ν₂₃.hom ≫ (readComp c h₂₃ ≪≫ mergeIso N₂₃ ν₃).hom ≫ ν₂.inv ▷ K₃) :
    (readComp rg rh).hom ≫ (readComp gl hl ≪≫ mergeIso Nl ν₃).hom ≫
        (readComp g₁₂ h₂ ≪≫ mergeIso N₁₂ ν₂).hom ▷ K₃ =
      (readComp gr hr ≪≫ mergeIso Nr ν₂₃).hom ≫ (A₁ ≫ B₁) ◁ τ ≫ (α_ _ _ _).inv := by
  subst hτ
  unfold SquareComm at hNl
  unfold LegsComm at hNr
  simp only [readComp, mergeIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ rg.hom ▷ Hr ⊗≫ (Al ◁ rh.hom ≫ gl.hom ▷ Hl) ⊗≫ (A₁₂ ≫ A₃) ◁ hl.hom ⊗≫
          A₁₂ ◁ Nl.hom ▷ F ⊗≫ (A₁₂ ≫ H₂) ◁ ν₃.inv ⊗≫ g₁₂.hom ▷ (H₂ ≫ K₃) ⊗≫
          (A₁ ≫ A₂) ◁ h₂.hom ▷ K₃ ⊗≫ A₁ ◁ N₁₂.hom ▷ (D₂ ≫ K₃) ⊗≫
          (A₁ ≫ B₁) ◁ ν₂.inv ▷ K₃ ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (rg.hom ≫ gl.hom) ▷ Hr ⊗≫
          (A₁₂ ◁ (A₃ ◁ (rh.hom ≫ hl.hom) ⊗≫ Nl.hom ▷ F ⊗≫ H₂ ◁ ν₃.inv) ≫
            g₁₂.hom ▷ (H₂ ≫ K₃)) ⊗≫ (A₁ ≫ A₂) ◁ h₂.hom ▷ K₃ ⊗≫
          A₁ ◁ N₁₂.hom ▷ (D₂ ≫ K₃) ⊗≫ (A₁ ≫ B₁) ◁ ν₂.inv ▷ K₃ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (rg.hom ≫ gl.hom ≫ g₁₂.hom ▷ A₃) ▷ Hr ⊗≫
          ((A₁ ≫ A₂) ≫ A₃) ◁ (rh.hom ≫ hl.hom) ⊗≫ (A₁ ≫ A₂) ◁ Nl.hom ▷ F ⊗≫
          (A₁ ≫ A₂) ◁ (H₂ ◁ ν₃.inv ≫ h₂.hom ▷ K₃) ⊗≫
          A₁ ◁ N₁₂.hom ▷ (D₂ ≫ K₃) ⊗≫ (A₁ ≫ B₁) ◁ ν₂.inv ▷ K₃ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (rg.hom ≫ gl.hom ≫ g₁₂.hom ▷ A₃) ▷ Hr ⊗≫
          ((A₁ ≫ A₂) ≫ A₃) ◁ (rh.hom ≫ hl.hom) ⊗≫ (A₁ ≫ A₂) ◁ (Nl.hom ≫ h₂.hom ▷ E) ▷ F ⊗≫
          (A₁ ≫ A₂ ≫ B₂ ≫ D₂) ◁ ν₃.inv ⊗≫
          A₁ ◁ N₁₂.hom ▷ (D₂ ≫ K₃) ⊗≫ (A₁ ≫ B₁) ◁ ν₂.inv ▷ K₃ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (rg.hom ≫ gl.hom ≫ g₁₂.hom ▷ A₃) ▷ Hr ⊗≫
          ((A₁ ≫ A₂) ≫ A₃) ◁ (rh.hom ≫ hl.hom ≫ h₃.hom ▷ F) ⊗≫
          (A₁ ≫ A₂) ◁ N₁₃.hom ▷ (D₃ ≫ F) ⊗≫ (A₁ ≫ A₂ ≫ B₂) ◁ N₂₃.hom ▷ F ⊗≫
          (A₁ ≫ A₂ ≫ B₂ ≫ D₂) ◁ ν₃.inv ⊗≫
          A₁ ◁ N₁₂.hom ▷ (D₂ ≫ K₃) ⊗≫ (A₁ ≫ B₁) ◁ ν₂.inv ▷ K₃ ⊗≫ 𝟙 _ := by
      rw [← hNl]
      simp only [CategoryTheory.Bicategory.pasteNat, Iso.trans_hom, Iso.symm_hom,
        whiskerRightIso_hom, whiskerLeftIso_hom]
      bicategory
    _ = 𝟙 _ ⊗≫ (gr.hom ≫ A₁ ◁ g₂₃.hom) ▷ Hr ⊗≫
          (A₁ ≫ A₂ ≫ A₃) ◁ (hr.hom ≫ B₃ ◁ h₂₃.hom) ⊗≫
          (A₁ ≫ A₂) ◁ N₁₃.hom ▷ (D₃ ≫ F) ⊗≫
          A₁ ◁ ((A₂ ≫ B₂) ◁ (N₂₃.hom ▷ F ⊗≫ D₂ ◁ ν₃.inv) ≫ N₁₂.hom ▷ (D₂ ≫ K₃)) ⊗≫
          (A₁ ≫ B₁) ◁ ν₂.inv ▷ K₃ ⊗≫ 𝟙 _ := by
      rw [hg, hh]; bicategory
    _ = 𝟙 _ ⊗≫ gr.hom ▷ Hr ⊗≫ A₁ ◁ (g₂₃.hom ▷ Hr ≫ (A₂ ≫ A₃) ◁ hr.hom) ⊗≫
          (A₁ ≫ A₂) ◁ ((A₃ ≫ B₃) ◁ h₂₃.hom ≫ N₁₃.hom ▷ (D₃ ≫ F)) ⊗≫
          A₁ ◁ N₁₂.hom ▷ (C₃ ≫ D₃ ≫ F) ⊗≫ (A₁ ≫ B₁ ≫ C₂) ◁ (N₂₃.hom ▷ F ⊗≫ D₂ ◁ ν₃.inv) ⊗≫
          (A₁ ≫ B₁) ◁ ν₂.inv ▷ K₃ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ gr.hom ▷ Hr ⊗≫ (A₁ ≫ A₂₃) ◁ hr.hom ⊗≫
          A₁ ◁ (g₂₃.hom ▷ B₃ ⊗≫ A₂ ◁ N₁₃.hom) ▷ G ⊗≫
          A₁ ◁ ((A₂ ≫ B₂) ◁ C₃ ◁ h₂₃.hom ≫ N₁₂.hom ▷ (C₃ ≫ D₃ ≫ F)) ⊗≫
          (A₁ ≫ B₁ ≫ C₂) ◁ (N₂₃.hom ▷ F ⊗≫ D₂ ◁ ν₃.inv) ⊗≫
          (A₁ ≫ B₁) ◁ ν₂.inv ▷ K₃ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, whisker_exchange N₁₃.hom]; bicategory
    _ = 𝟙 _ ⊗≫ gr.hom ▷ Hr ⊗≫ (A₁ ≫ A₂₃) ◁ hr.hom ⊗≫
          A₁ ◁ (g₂₃.hom ▷ B₃ ≫ (Bicategory.sqVPaste N₁₂ N₁₃).hom) ▷ G ⊗≫
          (A₁ ≫ B₁ ≫ C₂ ≫ C₃) ◁ h₂₃.hom ⊗≫
          (A₁ ≫ B₁ ≫ C₂) ◁ (N₂₃.hom ▷ F ⊗≫ D₂ ◁ ν₃.inv) ⊗≫
          (A₁ ≫ B₁) ◁ ν₂.inv ▷ K₃ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      simp only [Bicategory.sqVPaste, Iso.trans_hom, Iso.symm_hom,
        whiskerRightIso_hom, whiskerLeftIso_hom]
      bicategory
    _ = 𝟙 _ ⊗≫ gr.hom ▷ Hr ⊗≫ (A₁ ≫ A₂₃) ◁ hr.hom ⊗≫ A₁ ◁ Nr.hom ▷ G ⊗≫
          (A₁ ≫ B₁) ◁ (ν₂₃.inv ≫ ν₂₃.hom) ⊗≫ (A₁ ≫ B₁) ◁ c.hom ▷ G ⊗≫
          (A₁ ≫ B₁ ≫ C₂ ≫ C₃) ◁ h₂₃.hom ⊗≫
          (A₁ ≫ B₁ ≫ C₂) ◁ (N₂₃.hom ▷ F ⊗≫ D₂ ◁ ν₃.inv) ⊗≫
          (A₁ ≫ B₁) ◁ ν₂.inv ▷ K₃ ⊗≫ 𝟙 _ := by
      rw [hNr, Iso.inv_hom_id]; bicategory
    _ = _ := by bicategory

section Image

variable {P : Type u₂} [Bicategory.{w₂, v₂} P] (G : P ⥤ᵖ Q)

/-- The cocycle law along readings of the 1-morphisms. -/
theorem core_cocycleTransport {o : Q} {x₁ x₂ x₃ : P} {Hr Hl Fr Fl : o ⟶ G.obj x₃}
    {H₁₂ F₁₂ : o ⟶ G.obj x₂} {H₁ F₁ : o ⟶ G.obj x₁} {y₂ f₂ : x₁ ⟶ x₂} {y₃ f₃ : x₂ ⟶ x₃}
    {y₂₃ f₂₃ : x₁ ⟶ x₃} {er : Hr ≅ Fr} {el : Hl ≅ Fl} {e₁₂ : H₁₂ ≅ F₁₂} {e₁ : H₁ ≅ F₁}
    {e₂ : y₂ ≅ f₂} {e₃ : y₃ ≅ f₃} {e₂₃ : y₂₃ ≅ f₂₃} {R : Hr ≅ Hl} {S : Hl ≅ H₁₂ ≫ G.map y₃}
    {S₁₂ : H₁₂ ≅ H₁ ≫ G.map y₂} {Sr : Hr ≅ H₁ ≫ G.map y₂₃} {S₂₃ : y₂₃ ≅ y₂ ≫ y₃}
    {R' : Fr ≅ Fl} {S' : Fl ≅ F₁₂ ≫ G.map f₃} {S₁₂' : F₁₂ ≅ F₁ ≫ G.map f₂}
    {Sr' : Fr ≅ F₁ ≫ G.map f₂₃} {S₂₃' : f₂₃ ≅ f₂ ≫ f₃} (hR : R ≪≫ el = er ≪≫ R')
    (hS : S ≪≫ readComp e₁₂ (G.map₂Iso e₃) = el ≪≫ S')
    (h₁₂ : S₁₂ ≪≫ readComp e₁ (G.map₂Iso e₂) = e₁₂ ≪≫ S₁₂')
    (hr : Sr ≪≫ readComp e₁ (G.map₂Iso e₂₃) = er ≪≫ Sr')
    (h₂₃ : S₂₃ ≪≫ readComp e₂ e₃ = e₂₃ ≪≫ S₂₃')
    (law : R'.hom ≫ S'.hom ≫ S₁₂'.hom ▷ G.map f₃ =
      Sr'.hom ≫ F₁ ◁ (G.map₂ S₂₃'.hom ≫ (G.mapComp f₂ f₃).hom) ≫ (α_ _ _ _).inv) :
    R.hom ≫ S.hom ≫ S₁₂.hom ▷ G.map y₃ =
      Sr.hom ≫ H₁ ◁ (G.map₂ S₂₃.hom ≫ (G.mapComp y₂ y₃).hom) ≫ (α_ _ _ _).inv := by
  have hR' : Reads R.hom er el R'.hom := congrArg Iso.hom hR
  have hS' : Reads S.hom el (readComp e₁₂ (G.map₂Iso e₃)) S'.hom := congrArg Iso.hom hS
  have h₁₂' : Reads S₁₂.hom e₁₂ (readComp e₁ (G.map₂Iso e₂)) S₁₂'.hom := congrArg Iso.hom h₁₂
  have hr' : Reads Sr.hom er (readComp e₁ (G.map₂Iso e₂₃)) Sr'.hom := congrArg Iso.hom hr
  have h₂₃' : Reads (G.map₂ S₂₃.hom) (G.map₂Iso e₂₃) (G.map₂Iso (readComp e₂ e₃))
      (G.map₂ S₂₃'.hom) :=
    (G.map₂_comp _ _).symm.trans ((congrArg (fun i => G.map₂ i.hom) h₂₃).trans (G.map₂_comp _ _))
  exact Reads.eq (hR'.comp (hS'.comp h₁₂'.whiskerRight))
    (hr'.comp ((h₂₃'.comp (core_reads_mapComp G e₂ e₃)).whiskerLeft.comp Reads.associator_inv))
    law

/-- The naturality of a transformation at a composite is pasted from those at the factors. -/
theorem core_legsComm_naturality {F F' : P ⥤ᵖ Q} (θ : F ⟶ F') {x y z : P} {f₂₃ : x ⟶ z}
    {f₂ : x ⟶ y} {f₃ : y ⟶ z} (s : f₂₃ ≅ f₂ ≫ f₃) :
    LegsComm (θ.naturality f₂₃) (Bicategory.sqVPaste (θ.naturality f₂) (θ.naturality f₃))
      (F.map₂Iso s ≪≫ F.mapComp f₂ f₃).hom (F'.map₂Iso s ≪≫ F'.mapComp f₂ f₃).hom := by
  have h₁ := θ.naturality_naturality s.hom
  have h₂ := θ.naturality_comp f₂ f₃
  simp only [LegsComm, Bicategory.sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, comp_whiskerRight, Bicategory.whiskerLeft_comp,
    Category.assoc]
  rw [← reassoc_of% h₁, h₂]

variable {R : Type u₃} [Bicategory.{w₃, v₃} R] (F : R ⥤ᵖ P)

/-- Splitting a 1-morphism and mapping it under a composite. -/
theorem core_compSplit {x y z : R} {f₂₃ : x ⟶ z} {f₂ : x ⟶ y} {f₃ : y ⟶ z} (s : f₂₃ ≅ f₂ ≫ f₃) :
    (F.comp G).map₂Iso s ≪≫ (F.comp G).mapComp f₂ f₃ =
      G.map₂Iso (F.map₂Iso s ≪≫ F.mapComp f₂ f₃) ≪≫ G.mapComp (F.map f₂) (F.map f₃) :=
  Iso.ext ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (G.mapComp (F.map f₂) (F.map f₃)).hom) (G.map₂_comp _ _).symm))

/-- The image of the cocycle law. -/
theorem core_mapCocycle {o : P} {x₁ x₂ x₃ : R} {Hr Hl : o ⟶ F.obj x₃} {H₁₂ : o ⟶ F.obj x₂}
    {H₁ : o ⟶ F.obj x₁} {y₂ : x₁ ⟶ x₂} {y₃ : x₂ ⟶ x₃} {y₂₃ : x₁ ⟶ x₃} {i : Hr ≅ Hl}
    {S : Hl ≅ H₁₂ ≫ F.map y₃} {S₁₂ : H₁₂ ≅ H₁ ≫ F.map y₂} {Sr : Hr ≅ H₁ ≫ F.map y₂₃}
    {S₂₃ : y₂₃ ≅ y₂ ≫ y₃}
    (law : i.hom ≫ S.hom ≫ S₁₂.hom ▷ F.map y₃ =
      Sr.hom ≫ H₁ ◁ (F.map₂ S₂₃.hom ≫ (F.mapComp y₂ y₃).hom) ≫ (α_ _ _ _).inv) :
    (G.map₂Iso i).hom ≫ (G.map₂Iso S ≪≫ G.mapComp H₁₂ (F.map y₃)).hom ≫
        (G.map₂Iso S₁₂ ≪≫ G.mapComp H₁ (F.map y₂)).hom ▷ G.map (F.map y₃) =
      (G.map₂Iso Sr ≪≫ G.mapComp H₁ (F.map y₂₃)).hom ≫
        G.map H₁ ◁ ((F.comp G).map₂Iso S₂₃ ≪≫ (F.comp G).mapComp y₂ y₃).hom ≫
          (α_ _ _ _).inv := by
  have h := congrArg (fun z => G.map₂ z ≫ (G.mapComp _ _).hom ≫ (G.mapComp _ _).hom ▷ _) law
  rw [core_compSplit]
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left, map₂_associator_inv',
    Pseudofunctor.map₂_whisker_right, Category.assoc, Iso.inv_hom_id_assoc,
    Bicategory.inv_hom_whiskerRight, Category.comp_id] at h
  simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp,
    comp_whiskerRight, Category.assoc]
  rw [← Bicategory.whiskerLeft_comp_assoc, Category.assoc] at h
  exact h

/-- The image of a split and merged product is the split and merged product of the images. -/
theorem core_mapMerge {o₀ o₁ o₂ o₃ o₄ o₅ : P} {e₁ : o₀ ⟶ o₁} {e₂ : o₁ ⟶ o₂} {e₃ : o₂ ⟶ o₃}
    {e₄ : o₃ ⟶ o₄} {f₂ : o₁ ⟶ o₅} {f₃ : o₅ ⟶ o₃} {U : o₀ ⟶ o₅} {V : o₅ ⟶ o₄} {W : o₂ ⟶ o₄}
    (i : U ≅ e₁ ≫ f₂) (j : V ≅ f₃ ≫ e₄) (N : f₂ ≫ f₃ ≅ e₂ ≫ e₃) (ν : W ≅ e₃ ≫ e₄) :
    G.map₂ (readComp i j ≪≫ mergeIso N ν).hom ≫ (G.mapComp (e₁ ≫ e₂) W).hom =
      (G.mapComp U V).hom ≫ (readComp (G.map₂Iso i ≪≫ G.mapComp e₁ f₂)
        (G.map₂Iso j ≪≫ G.mapComp f₃ e₄) ≪≫ mergeIso (G.mapSquare N)
          (G.map₂Iso ν ≪≫ G.mapComp e₃ e₄)).hom ≫ (G.mapComp e₁ e₂).inv ▷ G.map W := by
  simp only [readComp, mergeIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_associator, Pseudofunctor.mapSquare,
    map₂_associator_inv', Iso.trans_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Bicategory.whiskerLeft_inv_hom_assoc]
  rw [whisker_exchange (G.mapComp e₁ e₂).inv, whisker_exchange_assoc (G.mapComp e₁ f₂).hom]
  bicategory

end Image

end FurtherProofs.EmergentFermions

end
