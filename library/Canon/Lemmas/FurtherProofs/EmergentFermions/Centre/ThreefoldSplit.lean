/-
Isomorphisms of threefold composites of passings with composites, in two orders.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.MonadSplits
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.SplitTensor

/-!
# Splitting a threefold composite

Let `a` and `X` be homomorphisms of a bicategory to itself. A 1-morphism pasted from three factors,
each of which is isomorphic to a composite, is isomorphic to a composite of two such 1-morphisms.
The isomorphism is the same whether the two inner or the two outer factors are treated first.

* `FurtherProofs.EmergentFermions.tripleSplit`: the isomorphism.
* `FurtherProofs.EmergentFermions.core_splitRight`, `core_splitLeft`: the two orders.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory FarTopology.Fusion HigherFusion

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

section Merge

variable {o₀ o₁ o₂ o₃ o₄ o₅ : Q}

/-- The composition constraint of a homomorphism at isomorphisms. -/
theorem core_mapComp_readComp {R : Type u₁} [Bicategory.{w₁, v₁} R] (F : Q ⥤ᵖ R)
    {f f' : o₀ ⟶ o₁} {g g' : o₁ ⟶ o₂} (e : f ≅ f') (d : g ≅ g') :
    F.map₂Iso (readComp e d) ≪≫ F.mapComp f' g' =
      F.mapComp f g ≪≫ readComp (F.map₂Iso e) (F.map₂Iso d) := by
  ext
  simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_whisker_left, Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc,
    Category.comp_id]

/-- Changing the order of two middle factors is natural. -/
theorem core_mergeIso_natural {e₁ e₁' : o₀ ⟶ o₁} {e₂ e₂' : o₁ ⟶ o₂} {e₃ e₃' : o₂ ⟶ o₃}
    {e₄ e₄' : o₃ ⟶ o₄} {f₂ f₂' : o₁ ⟶ o₅} {f₃ f₃' : o₅ ⟶ o₃} {E E' : o₂ ⟶ o₄}
    {N : f₂ ≫ f₃ ≅ e₂ ≫ e₃} {N' : f₂' ≫ f₃' ≅ e₂' ≫ e₃'} {ν : E ≅ e₃ ≫ e₄} {ν' : E' ≅ e₃' ≫ e₄'}
    (i₁ : e₁ ≅ e₁') {i₂ : f₂ ≅ f₂'} {i₃ : f₃ ≅ f₃'} {i₄ : e₄ ≅ e₄'} {j₂ : e₂ ≅ e₂'}
    {j₃ : e₃ ≅ e₃'} {ε : E ≅ E'} (hN : Reads N.hom (readComp i₂ i₃) (readComp j₂ j₃) N'.hom)
    (hν : Reads ν.hom ε (readComp j₃ i₄) ν'.hom) :
    mergeIso N ν ≪≫ readComp (readComp i₁ j₂) ε =
      readComp (readComp i₁ i₂) (readComp i₃ i₄) ≪≫ mergeIso N' ν' := by
  have h : Reads (mergeIso (e₁ := e₁) N ν).hom (readComp (readComp i₁ i₂) (readComp i₃ i₄))
      (readComp (readComp i₁ j₂) ε) (mergeIso (e₁ := e₁') N' ν').hom :=
    Reads.associator.comp ((Reads.associator_inv.comp
      (hN.whiskerRight.comp Reads.associator)).whiskerLeft.comp
        (Reads.associator_inv.comp (Reads.inv hν).whiskerLeft))
  exact Iso.ext h

/-- The image of a composite whose middle factors change their order. -/
theorem core_image_mergeIso {R : Type u₁} [Bicategory.{w₁, v₁} R] (F : Q ⥤ᵖ R) {L : o₀ ⟶ o₅}
    {G : o₅ ⟶ o₄} {e₁ : o₀ ⟶ o₁} {e₂ : o₁ ⟶ o₂} {e₃ : o₂ ⟶ o₃} {e₄ : o₃ ⟶ o₄} {f₂ : o₁ ⟶ o₅}
    {f₃ : o₅ ⟶ o₃} {E : o₂ ⟶ o₄} (l : L ≅ e₁ ≫ f₂) (g : G ≅ f₃ ≫ e₄) (N : f₂ ≫ f₃ ≅ e₂ ≫ e₃)
    (ν : E ≅ e₃ ≫ e₄) :
    F.map₂Iso (readComp l g ≪≫ mergeIso N ν) ≪≫ F.mapComp (e₁ ≫ e₂) E =
      F.mapComp L G ≪≫ readComp (F.map₂Iso l ≪≫ F.mapComp e₁ f₂) (F.map₂Iso g ≪≫ F.mapComp f₃ e₄) ≪≫
        mergeIso (F.mapSquare N) (F.map₂Iso ν ≪≫ F.mapComp e₃ e₄) ≪≫
        whiskerRightIso (F.mapComp e₁ e₂).symm (F.map E) := by
  ext
  simp only [readComp, mergeIso, Pseudofunctor.mapSquare, Iso.trans_hom, Iso.trans_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, map₂_associator_inv',
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, PrelaxFunctor.map₂_comp,
    Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_associator, Category.assoc, Iso.inv_hom_id,
    Iso.inv_hom_id_assoc, Category.comp_id, comp_whiskerRight, Bicategory.whiskerLeft_comp,
    whiskerLeft_inv_hom_assoc]
  rw [whisker_exchange_assoc, ← whisker_exchange]
  bicategory

/-- Changing the order of two middle factors, with the last two not composed. -/
theorem core_mergeIso_refl {e₁ : o₀ ⟶ o₁} {e₂ : o₁ ⟶ o₂} {e₃ : o₂ ⟶ o₃} {e₄ : o₃ ⟶ o₄}
    {f₂ : o₁ ⟶ o₅} {f₃ : o₅ ⟶ o₃} {E : o₂ ⟶ o₄} (N : f₂ ≫ f₃ ≅ e₂ ≫ e₃) (ν : E ≅ e₃ ≫ e₄) :
    mergeIso (e₁ := e₁) N ν ≪≫ readComp (Iso.refl _) ν = mergeIso N (Iso.refl _) := by
  ext
  simp [mergeIso, readComp]

end Merge

section Pair

variable {o₀ o₁ o₂ o₃ o₄ o₅ q₁ q₂ q₃ q₄ : Q}
  {P : o₀ ⟶ o₂} {P₁ : o₀ ⟶ o₁} {P₂ : o₁ ⟶ o₂} {R : o₂ ⟶ o₄} {R₁ : o₂ ⟶ o₃} {R₂ : o₃ ⟶ o₄}
  {S₁ : o₁ ⟶ o₅} {S₂ : o₅ ⟶ o₃} {W : o₅ ⟶ o₄} {θ₁ : o₅ ⟶ q₁} {θ₂ : o₃ ⟶ q₂} {θ₃ : o₄ ⟶ q₃}
  {V : q₁ ⟶ q₃} {V₁ : q₁ ⟶ q₂} {V₂ : q₂ ⟶ q₃} {H : o₄ ⟶ q₄} {h : q₃ ⟶ q₄}

/-- Two factors split one after the other, the second one first. -/
theorem core_splitOuterFirst {Γ : o₂ ⟶ q₄} {Γ₁ : o₂ ⟶ q₂} {Γ₂ : q₂ ⟶ q₄} {Γ₁' : o₁ ⟶ q₁}
    (l : P ≅ P₁ ≫ P₂) (g : R ≅ R₁ ≫ R₂) (i : H ≅ θ₃ ≫ h) (N : P₂ ≫ R₁ ≅ S₁ ≫ S₂)
    (NK : S₂ ≫ θ₂ ≅ θ₁ ≫ V₁) (NG : R₂ ≫ θ₃ ≅ θ₂ ≫ V₂) (p : Γ ≅ R ≫ H) (p₁ : Γ₁ ≅ R₁ ≫ θ₂)
    (p₂ : Γ₂ ≅ V₂ ≫ h) (p₁' : Γ₁' ≅ S₁ ≫ θ₁) (D : Γ ≅ Γ₁ ≫ Γ₂)
    (hD : D ≪≫ readComp p₁ p₂ = p ≪≫ readComp g i ≪≫ mergeIso NG (Iso.refl _))
    (N' : P₂ ≫ Γ₁ ≅ Γ₁' ≫ V₁) (hN : SquareComm N' (pasteNat N NK) p₁'.hom p₁.hom) :
    (readComp l D ≪≫ mergeIso N' (Iso.refl _)).hom ≫
        (readComp (whiskerLeftIso P₁ p₁') (whiskerLeftIso V₁ p₂)).hom =
      𝟙 _ ⊗≫ P ◁ p.hom ⊗≫ l.hom ▷ R ▷ H ⊗≫ P₁ ◁ P₂ ◁ g.hom ▷ H ⊗≫
        P₁ ◁ P₂ ◁ R₁ ◁ R₂ ◁ i.hom ⊗≫ P₁ ◁ P₂ ◁ R₁ ◁ NG.hom ▷ h ⊗≫
        P₁ ◁ N.hom ▷ θ₂ ▷ V₂ ▷ h ⊗≫ P₁ ◁ S₁ ◁ NK.hom ▷ V₂ ▷ h ⊗≫ 𝟙 _ := by
  have hD' : D.hom ≫ p₁.hom ▷ Γ₂ ≫ (R₁ ≫ θ₂) ◁ p₂.hom =
      p.hom ≫ (readComp g i).hom ≫ (mergeIso NG (Iso.refl _)).hom := congrArg Iso.hom hD
  unfold SquareComm at hN
  calc
    _ = 𝟙 _ ⊗≫ l.hom ▷ Γ ⊗≫ P₁ ◁ P₂ ◁ D.hom ⊗≫ P₁ ◁ (N'.hom ≫ p₁'.hom ▷ V₁) ▷ Γ₂ ⊗≫
          (P₁ ≫ S₁ ≫ θ₁ ≫ V₁) ◁ p₂.hom ⊗≫ 𝟙 _ := by
      simp only [readComp, mergeIso, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
        Iso.symm_hom, Iso.refl_inv]
      bicategory
    _ = 𝟙 _ ⊗≫ l.hom ▷ Γ ⊗≫ P₁ ◁ P₂ ◁ D.hom ⊗≫ P₁ ◁ P₂ ◁ p₁.hom ▷ Γ₂ ⊗≫
          P₁ ◁ ((pasteNat N NK).hom ▷ Γ₂ ≫ ((S₁ ≫ θ₁) ≫ V₁) ◁ p₂.hom) ⊗≫ 𝟙 _ := by
      rw [← hN]; bicategory
    _ = 𝟙 _ ⊗≫ l.hom ▷ Γ ⊗≫ P₁ ◁ P₂ ◁ (D.hom ≫ p₁.hom ▷ Γ₂ ≫ (R₁ ≫ θ₂) ◁ p₂.hom) ⊗≫
          P₁ ◁ (pasteNat N NK).hom ▷ (V₂ ≫ h) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (l.hom ▷ Γ ≫ (P₁ ≫ P₂) ◁ p.hom) ⊗≫
          P₁ ◁ P₂ ◁ ((readComp g i).hom ≫ (mergeIso NG (Iso.refl _)).hom) ⊗≫
          P₁ ◁ (pasteNat N NK).hom ▷ (V₂ ≫ h) ⊗≫ 𝟙 _ := by
      rw [hD']
      simp only [readComp, mergeIso, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
        Iso.symm_hom, Iso.refl_inv]
      bicategory
    _ = _ := by
      rw [← whisker_exchange]
      simp only [readComp, mergeIso, pasteNat, Iso.trans_hom, whiskerRightIso_hom,
        whiskerLeftIso_hom, Iso.symm_hom, Iso.refl_inv]
      bicategory

/-- Two factors split one after the other, the first one first. -/
theorem core_splitInnerFirst {Z : q₁ ⟶ q₄}
    (l : P ≅ P₁ ≫ P₂) (g : R ≅ R₁ ≫ R₂) (i : H ≅ θ₃ ≫ h) (N : P₂ ≫ R₁ ≅ S₁ ≫ S₂)
    (NK : S₂ ≫ θ₂ ≅ θ₁ ≫ V₁) (NG : R₂ ≫ θ₃ ≅ θ₂ ≫ V₂) (μ : W ≅ S₂ ≫ R₂) (c : V ≅ V₁ ≫ V₂)
    (NW : W ≫ θ₃ ≅ θ₁ ≫ V) (κ : Z ≅ V ≫ h)
    (hW : NW.hom ≫ θ₁ ◁ c.hom = μ.hom ▷ θ₃ ≫ (α_ _ _ _).hom ≫ S₂ ◁ NG.hom ≫ (α_ _ _ _).inv ≫
      NK.hom ▷ V₂ ≫ (α_ _ _ _).hom) :
    (readComp (readComp l g ≪≫ mergeIso N μ) i ≪≫ mergeIso NW κ).hom ≫
        ((P₁ ≫ S₁) ≫ θ₁) ◁ (κ.hom ≫ c.hom ▷ h) =
      l.hom ▷ R ▷ H ⊗≫ P₁ ◁ P₂ ◁ g.hom ▷ H ⊗≫
        P₁ ◁ P₂ ◁ R₁ ◁ R₂ ◁ i.hom ⊗≫ P₁ ◁ P₂ ◁ R₁ ◁ NG.hom ▷ h ⊗≫
        P₁ ◁ N.hom ▷ θ₂ ▷ V₂ ▷ h ⊗≫ P₁ ◁ S₁ ◁ NK.hom ▷ V₂ ▷ h ⊗≫ 𝟙 _ := by
  calc
    _ = l.hom ▷ R ▷ H ⊗≫ P₁ ◁ P₂ ◁ g.hom ▷ H ⊗≫ P₁ ◁ N.hom ▷ R₂ ▷ H ⊗≫
          P₁ ◁ S₁ ◁ (μ.inv ▷ H ≫ W ◁ i.hom) ⊗≫ P₁ ◁ S₁ ◁ NW.hom ▷ h ⊗≫
          P₁ ◁ S₁ ◁ θ₁ ◁ (κ.inv ≫ κ.hom) ⊗≫ P₁ ◁ S₁ ◁ θ₁ ◁ c.hom ▷ h ⊗≫ 𝟙 _ := by
      simp only [readComp, mergeIso, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
        Iso.symm_hom]
      bicategory
    _ = l.hom ▷ R ▷ H ⊗≫ P₁ ◁ P₂ ◁ g.hom ▷ H ⊗≫ P₁ ◁ N.hom ▷ R₂ ▷ H ⊗≫
          P₁ ◁ S₁ ◁ ((S₂ ≫ R₂) ◁ i.hom ≫ μ.inv ▷ (θ₃ ≫ h)) ⊗≫
          P₁ ◁ S₁ ◁ (NW.hom ≫ θ₁ ◁ c.hom) ▷ h ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, ← whisker_exchange]; bicategory
    _ = l.hom ▷ R ▷ H ⊗≫ P₁ ◁ P₂ ◁ g.hom ▷ H ⊗≫ P₁ ◁ N.hom ▷ R₂ ▷ H ⊗≫
          P₁ ◁ S₁ ◁ S₂ ◁ R₂ ◁ i.hom ⊗≫ P₁ ◁ S₁ ◁ (μ.inv ≫ μ.hom) ▷ θ₃ ▷ h ⊗≫
          P₁ ◁ S₁ ◁ S₂ ◁ NG.hom ▷ h ⊗≫ P₁ ◁ S₁ ◁ NK.hom ▷ V₂ ▷ h ⊗≫ 𝟙 _ := by
      rw [hW]; bicategory
    _ = l.hom ▷ R ▷ H ⊗≫ P₁ ◁ P₂ ◁ g.hom ▷ H ⊗≫
          P₁ ◁ (N.hom ▷ (R₂ ≫ H) ≫ (S₁ ≫ S₂) ◁ (R₂ ◁ i.hom ⊗≫ NG.hom ▷ h)) ⊗≫
          P₁ ◁ S₁ ◁ NK.hom ▷ V₂ ▷ h ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = _ := by
      rw [← whisker_exchange]; bicategory

/-- The order in which two factors are split does not matter. -/
theorem core_splitPair {Γ : o₂ ⟶ q₄} {Γ₁ : o₂ ⟶ q₂} {Γ₂ : q₂ ⟶ q₄} {Γ₁' : o₁ ⟶ q₁} {PR : o₀ ⟶ o₄}
    {PS : o₀ ⟶ o₅} {Z Z₁ : q₁ ⟶ q₄}
    {l : P ≅ P₁ ≫ P₂} {g : R ≅ R₁ ≫ R₂} {i : H ≅ θ₃ ≫ h} {N : P₂ ≫ R₁ ≅ S₁ ≫ S₂}
    {NK : S₂ ≫ θ₂ ≅ θ₁ ≫ V₁} {NG : R₂ ≫ θ₃ ≅ θ₂ ≫ V₂} {p : Γ ≅ R ≫ H} {p₁ : Γ₁ ≅ R₁ ≫ θ₂}
    {p₂ : Γ₂ ≅ V₂ ≫ h} {p₁' : Γ₁' ≅ S₁ ≫ θ₁} {D : Γ ≅ Γ₁ ≫ Γ₂}
    (hD : D ≪≫ readComp p₁ p₂ = p ≪≫ readComp g i ≪≫ mergeIso NG (Iso.refl _))
    {N' : P₂ ≫ Γ₁ ≅ Γ₁' ≫ V₁} (hN : SquareComm N' (pasteNat N NK) p₁'.hom p₁.hom)
    {μ : W ≅ S₂ ≫ R₂} {c : V ≅ V₁ ≫ V₂} {NW : W ≫ θ₃ ≅ θ₁ ≫ V} {κ : Z ≅ V ≫ h}
    (hW : NW.hom ≫ θ₁ ◁ c.hom = μ.hom ▷ θ₃ ≫ (α_ _ _ _).hom ≫ S₂ ◁ NG.hom ≫ (α_ _ _ _).inv ≫
      NK.hom ▷ V₂ ≫ (α_ _ _ _).hom)
    (c₁ : PR ≅ P ≫ R) (c₂ : PS ≅ P₁ ≫ S₁) {κ₁ : Z₁ ≅ V₁ ≫ Γ₂} {e : Z₁ ≅ Z}
    (he : e ≪≫ κ ≪≫ whiskerRightIso c h = κ₁ ≪≫ whiskerLeftIso V₁ p₂ ≪≫ (α_ _ _ _).symm) :
    readComp l D ≪≫ mergeIso N' κ₁ ≪≫
        readComp (whiskerLeftIso P₁ p₁' ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso c₂.symm θ₁) e =
      (whiskerLeftIso P p ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso c₁.symm H) ≪≫
        readComp (c₁ ≪≫ readComp l g ≪≫ mergeIso N μ ≪≫ whiskerRightIso c₂.symm W) i ≪≫
          mergeIso NW κ := by
  have hL := core_splitOuterFirst l g i N NK NG p p₁ p₂ p₁' D hD N' hN
  have hR := core_splitInnerFirst l g i N NK NG μ c NW κ hW
  refine Iso.ext ((cancel_mono (readComp (whiskerRightIso c₂ θ₁)
    (κ ≪≫ whiskerRightIso c h)).hom).1 ?_)
  have h₁ : (readComp l D ≪≫ mergeIso N' κ₁ ≪≫ readComp (whiskerLeftIso P₁ p₁' ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso c₂.symm θ₁) e) ≪≫
        readComp (whiskerRightIso c₂ θ₁) (κ ≪≫ whiskerRightIso c h) =
      (readComp l D ≪≫ mergeIso N' (Iso.refl _)) ≪≫
        readComp (whiskerLeftIso P₁ p₁') (whiskerLeftIso V₁ p₂) ≪≫
          readComp (α_ _ _ _).symm (α_ _ _ _).symm := by
    have hc : (whiskerLeftIso P₁ p₁' ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso c₂.symm θ₁) ≪≫
        whiskerRightIso c₂ θ₁ = Iso.refl _ ≪≫ whiskerLeftIso P₁ p₁' ≪≫ (α_ _ _ _).symm := by
      ext
      simp
    calc
      _ = readComp l D ≪≫ mergeIso N' κ₁ ≪≫ (readComp (whiskerLeftIso P₁ p₁' ≪≫
            (α_ _ _ _).symm ≪≫ whiskerRightIso c₂.symm θ₁) e ≪≫
            readComp (whiskerRightIso c₂ θ₁) (κ ≪≫ whiskerRightIso c h)) := by
        simp only [Iso.trans_assoc]
      _ = readComp l D ≪≫ (mergeIso N' κ₁ ≪≫ readComp (Iso.refl _) κ₁) ≪≫
            readComp (whiskerLeftIso P₁ p₁' ≪≫ (α_ _ _ _).symm)
              (whiskerLeftIso V₁ p₂ ≪≫ (α_ _ _ _).symm) := by
        rw [← readComp_trans, hc, he, readComp_trans]
        simp only [Iso.trans_assoc]
      _ = _ := by
        rw [core_mergeIso_refl, readComp_trans]
        simp only [Iso.trans_assoc]
  have h₂ := (congrArg Iso.hom h₁).trans (Category.assoc _ _ _).symm
  refine h₂.trans ((congrArg (· ≫ (readComp (α_ _ _ _).symm (α_ _ _ _).symm).hom) hL).trans ?_)
  let Y := W ◁ i.hom ≫ (α_ _ _ _).inv ≫ NW.hom ▷ h ≫ (α_ _ _ _).hom ≫ θ₁ ◁ κ.inv
  symm
  calc
    _ = 𝟙 _ ⊗≫ P ◁ p.hom ⊗≫ (c₁.inv ≫ c₁.hom) ▷ H ⊗≫
          (readComp l g ≪≫ mergeIso N μ).hom ▷ H ⊗≫ c₂.inv ▷ (W ≫ H) ⊗≫
          (PS ◁ Y ≫ c₂.hom ▷ (θ₁ ≫ Z)) ⊗≫ (P₁ ≫ S₁) ◁ θ₁ ◁ (κ.hom ≫ c.hom ▷ h) ⊗≫ 𝟙 _ := by
      simp only [Y, readComp, mergeIso, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
        Iso.symm_hom]
      bicategory
    _ = 𝟙 _ ⊗≫ P ◁ p.hom ⊗≫ (readComp l g ≪≫ mergeIso N μ).hom ▷ H ⊗≫
          (c₂.inv ≫ c₂.hom) ▷ (W ≫ H) ⊗≫ (P₁ ≫ S₁) ◁ Y ⊗≫
          (P₁ ≫ S₁) ◁ θ₁ ◁ (κ.hom ≫ c.hom ▷ h) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, Iso.inv_hom_id]
      simp only [Y, readComp, mergeIso, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
        Iso.symm_hom]
      bicategory
    _ = 𝟙 _ ⊗≫ P ◁ p.hom ⊗≫ ((readComp (readComp l g ≪≫ mergeIso N μ) i ≪≫ mergeIso NW κ).hom ≫
          ((P₁ ≫ S₁) ≫ θ₁) ◁ (κ.hom ≫ c.hom ▷ h)) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]
      simp only [Y, readComp, mergeIso, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
        Iso.symm_hom]
      bicategory
    _ = _ := by
      rw [hR]
      simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
      bicategory

end Pair

section Triple

variable (a X : Q ⥤ᵖ Q) {x₀ x₁ x₂ y₁ y₂ y₃ z : Q} {L : x₀ ⟶ x₂} {L₁ : x₀ ⟶ x₁} {L₂ : x₁ ⟶ x₂}
  {G : x₂ ⟶ X.obj y₃} {G₁ : x₂ ⟶ X.obj y₂} {G₂ : y₂ ⟶ y₃} {K : y₁ ⟶ y₂} {G' : x₁ ⟶ X.obj y₁}
  {H : a.obj (X.obj y₃) ⟶ X.obj z} {H₂ : a.obj y₃ ⟶ z}
  {θ₁ : a.obj (X.obj y₁) ⟶ X.obj (a.obj y₁)} {θ₂ : a.obj (X.obj y₂) ⟶ X.obj (a.obj y₂)}
  {θ₃ : a.obj (X.obj y₃) ⟶ X.obj (a.obj y₃)}

/-- A 1-morphism pasted from three split factors is split. -/
def tripleSplit (l : L ≅ L₁ ≫ L₂) (g : G ≅ G₁ ≫ X.map G₂) (i : H ≅ θ₃ ≫ X.map H₂)
    (N : L₂ ≫ G₁ ≅ G' ≫ X.map K)
    (NW : a.map (X.map (K ≫ G₂)) ≫ θ₃ ≅ θ₁ ≫ X.map (a.map (K ≫ G₂))) :
    a.map (L ≫ G) ≫ H ≅ (a.map (L₁ ≫ G') ≫ θ₁) ≫ X.map (a.map (K ≫ G₂) ≫ H₂) :=
  readComp (a.map₂Iso (readComp l g ≪≫ mergeIso N (X.mapComp K G₂)) ≪≫ a.mapComp _ _) i ≪≫
    mergeIso NW (X.mapComp _ _)

variable {a X} {l : L ≅ L₁ ≫ L₂} {g : G ≅ G₁ ≫ X.map G₂} {i : H ≅ θ₃ ≫ X.map H₂}
  {N : L₂ ≫ G₁ ≅ G' ≫ X.map K}
  {NW : a.map (X.map (K ≫ G₂)) ≫ θ₃ ≅ θ₁ ≫ X.map (a.map (K ≫ G₂))} {F : a.obj x₀ ⟶ X.obj z}
  {F₁ : a.obj x₀ ⟶ X.obj (a.obj y₁)} {F₂ : a.obj y₁ ⟶ z}

/-- The splitting when the two inner factors are treated first. -/
theorem core_splitRight {I : x₀ ⟶ X.obj y₃} {I₁ : x₀ ⟶ X.obj y₁} {I₂ : y₁ ⟶ y₃} {q : I ≅ L ≫ G}
    {q₁ : I₁ ≅ L₁ ≫ G'} {q₂ : I₂ ≅ K ≫ G₂} {s : I ≅ I₁ ≫ X.map I₂}
    (hs : s ≪≫ readComp q₁ (X.map₂Iso q₂) = q ≪≫ readComp l g ≪≫ mergeIso N (X.mapComp K G₂))
    {NI : a.map (X.map I₂) ≫ θ₃ ≅ θ₁ ≫ X.map (a.map I₂)}
    (hNI : LegsComm NI NW (a.map₂ (X.map₂ q₂.hom)) (X.map₂ (a.map₂ q₂.hom)))
    {r : F ≅ a.map I ≫ H} {r₁ : F₁ ≅ a.map I₁ ≫ θ₁} {r₂ : F₂ ≅ a.map I₂ ≫ H₂}
    {t : F ≅ F₁ ≫ X.map F₂}
    (ht : t ≪≫ readComp r₁ (X.map₂Iso r₂) =
      r ≪≫ readComp (a.map₂Iso s ≪≫ a.mapComp _ _) i ≪≫ mergeIso NI (X.mapComp _ _)) :
    t ≪≫ readComp (r₁ ≪≫ whiskerRightIso (a.map₂Iso q₁) θ₁)
        (X.map₂Iso (r₂ ≪≫ whiskerRightIso (a.map₂Iso q₂) H₂)) =
      (r ≪≫ whiskerRightIso (a.map₂Iso q) H) ≪≫ tripleSplit a X l g i N NW := by
  have hX : X.map₂Iso (r₂ ≪≫ whiskerRightIso (a.map₂Iso q₂) H₂) =
      X.map₂Iso r₂ ≪≫ X.map₂Iso (whiskerRightIso (a.map₂Iso q₂) H₂) := Iso.ext (X.map₂_comp _ _)
  have hS : (a.map₂Iso s ≪≫ a.mapComp _ _) ≪≫ readComp (a.map₂Iso q₁) (a.map₂Iso (X.map₂Iso q₂)) =
      a.map₂Iso q ≪≫ a.map₂Iso (readComp l g ≪≫ mergeIso N (X.mapComp K G₂)) ≪≫ a.mapComp _ _ := by
    rw [Iso.trans_assoc, ← core_mapComp_readComp, ← Iso.trans_assoc, ← Iso.trans_assoc]
    exact congrArg (· ≪≫ a.mapComp _ _) (Iso.ext ((a.map₂_comp _ _).symm.trans
      ((congrArg (fun e ↦ a.map₂ e.hom) hs).trans (a.map₂_comp _ _))))
  have hm := core_mergeIso_natural (N := NI) (N' := NW) (ν := X.mapComp (a.map I₂) H₂)
    (ν' := X.mapComp (a.map (K ≫ G₂)) H₂) (a.map₂Iso q₁) (i₂ := a.map₂Iso (X.map₂Iso q₂))
    (i₃ := Iso.refl _) (i₄ := Iso.refl _) (j₂ := Iso.refl _) (j₃ := X.map₂Iso (a.map₂Iso q₂))
    (ε := X.map₂Iso (whiskerRightIso (a.map₂Iso q₂) H₂)) (by simpa [Reads, readComp] using hNI.symm)
    (by simp [Reads, readComp])
  have hr : ∀ {o p r : Q} {u v : o ⟶ p} (e : u ≅ v) (w : p ⟶ r),
      readComp e (Iso.refl w) = whiskerRightIso e w := fun e w ↦ by ext; simp [readComp]
  rw [hr] at hm
  calc
    _ = (t ≪≫ readComp r₁ (X.map₂Iso r₂)) ≪≫ readComp (whiskerRightIso (a.map₂Iso q₁) θ₁)
          (X.map₂Iso (whiskerRightIso (a.map₂Iso q₂) H₂)) := by
      rw [hX, readComp_trans]
      simp only [Iso.trans_assoc]
    _ = r ≪≫ readComp (a.map₂Iso s ≪≫ a.mapComp _ _) i ≪≫ mergeIso NI (X.mapComp _ _) ≪≫
          readComp (whiskerRightIso (a.map₂Iso q₁) θ₁)
            (X.map₂Iso (whiskerRightIso (a.map₂Iso q₂) H₂)) := by
      rw [ht]
      simp only [Iso.trans_assoc]
    _ = r ≪≫ (readComp (a.map₂Iso s ≪≫ a.mapComp _ _) i ≪≫
          readComp (readComp (a.map₂Iso q₁) (a.map₂Iso (X.map₂Iso q₂)))
            (readComp (Iso.refl _) (Iso.refl _))) ≪≫ mergeIso NW (X.mapComp _ _) := by
      rw [hm]
      simp only [Iso.trans_assoc]
    _ = r ≪≫ (readComp (a.map₂Iso q) (Iso.refl H) ≪≫ readComp (a.map₂Iso (readComp l g ≪≫
          mergeIso N (X.mapComp K G₂)) ≪≫ a.mapComp _ _) i) ≪≫ mergeIso NW (X.mapComp _ _) := by
      have hi : readComp (Iso.refl θ₃) (Iso.refl (X.map H₂)) = Iso.refl _ := by
        ext
        simp [readComp]
      rw [← readComp_trans, hS, ← readComp_trans, hi, Iso.trans_refl, Iso.refl_trans]
    _ = _ := by
      rw [hr]
      simp only [Iso.trans_assoc, tripleSplit]

/-- The splitting when the two outer factors are treated first. -/
theorem core_splitLeft {Γ : a.obj x₂ ⟶ X.obj z} {Γ₁ : a.obj x₂ ⟶ X.obj (a.obj y₂)}
    {Γ₂ : a.obj y₂ ⟶ z} {Γ' : a.obj x₁ ⟶ X.obj (a.obj y₁)} {p : Γ ≅ a.map G ≫ H}
    {p₁ : Γ₁ ≅ a.map G₁ ≫ θ₂} {p₂ : Γ₂ ≅ a.map G₂ ≫ H₂} {p' : Γ' ≅ a.map G' ≫ θ₁}
    {D : Γ ≅ Γ₁ ≫ X.map Γ₂} {NG : a.map (X.map G₂) ≫ θ₃ ≅ θ₂ ≫ X.map (a.map G₂)}
    {NK : a.map (X.map K) ≫ θ₂ ≅ θ₁ ≫ X.map (a.map K)}
    (hD : D ≪≫ readComp p₁ (X.map₂Iso p₂) =
      p ≪≫ readComp (a.map₂Iso g ≪≫ a.mapComp _ _) i ≪≫ mergeIso NG (X.mapComp _ _))
    {NΓ : a.map L₂ ≫ Γ₁ ≅ Γ' ≫ X.map (a.map K)}
    (hN : SquareComm NΓ (pasteNat (a.mapSquare N) NK) p'.hom p₁.hom)
    (hW : NW.hom ≫ θ₁ ◁ (X.map₂ (a.mapComp K G₂).hom ≫ (X.mapComp _ _).hom) =
      (a.map₂ (X.mapComp K G₂).hom ≫ (a.mapComp _ _).hom) ▷ θ₃ ≫ (α_ _ _ _).hom ≫
        a.map (X.map K) ◁ NG.hom ≫ (α_ _ _ _).inv ≫ NK.hom ▷ X.map (a.map G₂) ≫ (α_ _ _ _).hom)
    {r : F ≅ a.map L ≫ Γ} {r₁ : F₁ ≅ a.map L₁ ≫ Γ'} {r₂ : F₂ ≅ a.map K ≫ Γ₂}
    {t : F ≅ F₁ ≫ X.map F₂}
    (ht : t ≪≫ readComp r₁ (X.map₂Iso r₂) =
      r ≪≫ readComp (a.map₂Iso l ≪≫ a.mapComp _ _) D ≪≫ mergeIso NΓ (X.mapComp _ _)) :
    t ≪≫ readComp (r₁ ≪≫ whiskerLeftIso _ p' ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (a.mapComp L₁ G').symm θ₁)
        (X.map₂Iso (r₂ ≪≫ whiskerLeftIso _ p₂ ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (a.mapComp K G₂).symm H₂)) =
      (r ≪≫ whiskerLeftIso _ p ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (a.mapComp L G).symm H) ≪≫
        tripleSplit a X l g i N NW := by
  have hD' : D ≪≫ readComp p₁ (X.map₂Iso p₂ ≪≫ X.mapComp _ _) =
      p ≪≫ readComp (a.map₂Iso g ≪≫ a.mapComp _ _) i ≪≫ mergeIso NG (Iso.refl _) := by
    calc
      _ = (D ≪≫ readComp p₁ (X.map₂Iso p₂)) ≪≫ readComp (Iso.refl _) (X.mapComp _ _) := by
        rw [Iso.trans_assoc, ← readComp_trans, Iso.trans_refl]
      _ = p ≪≫ readComp (a.map₂Iso g ≪≫ a.mapComp _ _) i ≪≫
            (mergeIso NG (X.mapComp _ _) ≪≫ readComp (Iso.refl _) (X.mapComp _ _)) := by
        rw [hD]
        simp only [Iso.trans_assoc]
      _ = _ := by
        rw [core_mergeIso_refl]
  have he : X.map₂Iso (whiskerLeftIso _ p₂ ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (a.mapComp K G₂).symm H₂) ≪≫ X.mapComp _ _ ≪≫
        whiskerRightIso (X.map₂Iso (a.mapComp K G₂) ≪≫ X.mapComp _ _) (X.map H₂) =
      X.mapComp _ _ ≪≫ whiskerLeftIso _ (X.map₂Iso p₂ ≪≫ X.mapComp _ _) ≪≫ (α_ _ _ _).symm := by
    ext
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom,
      map₂_associator_inv', PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp,
      Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_whisker_left, Category.assoc,
      Iso.inv_hom_id_assoc, comp_whiskerRight, Bicategory.whiskerLeft_comp]
    rw [← comp_whiskerRight_assoc (X.map₂ _), ← X.map₂_comp, Iso.inv_hom_id, X.map₂_id,
      id_whiskerRight, Category.id_comp, inv_hom_whiskerRight, Category.comp_id]
  have hX : X.map₂Iso (r₂ ≪≫ whiskerLeftIso _ p₂ ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (a.mapComp K G₂).symm H₂) = X.map₂Iso r₂ ≪≫ X.map₂Iso
      (whiskerLeftIso _ p₂ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (a.mapComp K G₂).symm H₂) :=
    Iso.ext (X.map₂_comp _ _)
  calc
    _ = (t ≪≫ readComp r₁ (X.map₂Iso r₂)) ≪≫ readComp (whiskerLeftIso _ p' ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso (a.mapComp L₁ G').symm θ₁)
          (X.map₂Iso (whiskerLeftIso _ p₂ ≪≫ (α_ _ _ _).symm ≪≫
            whiskerRightIso (a.mapComp K G₂).symm H₂)) := by
      rw [hX, readComp_trans]
      simp only [Iso.trans_assoc]
    _ = r ≪≫ readComp (a.map₂Iso l ≪≫ a.mapComp _ _) D ≪≫ mergeIso NΓ (X.mapComp _ _) ≪≫
          readComp (whiskerLeftIso _ p' ≪≫ (α_ _ _ _).symm ≪≫
            whiskerRightIso (a.mapComp L₁ G').symm θ₁) (X.map₂Iso (whiskerLeftIso _ p₂ ≪≫
              (α_ _ _ _).symm ≪≫ whiskerRightIso (a.mapComp K G₂).symm H₂)) := by
      rw [ht]
      simp only [Iso.trans_assoc]
    _ = _ := congrArg (r ≪≫ ·) (core_splitPair hD' hN
      (μ := a.map₂Iso (X.mapComp K G₂) ≪≫ a.mapComp _ _)
      (c := X.map₂Iso (a.mapComp K G₂) ≪≫ X.mapComp _ _) hW (a.mapComp L G) (a.mapComp L₁ G') he)
    _ = _ := by
      rw [tripleSplit, core_image_mergeIso]
      simp only [Iso.trans_assoc]

end Triple

end FurtherProofs.EmergentFermions

end
