/-
Casimir elements, composites and images for the projection.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.MapSquare
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Projection

/-!
# Detecting the projection

The projection onto compatible 1-morphisms is an idempotent, natural in natural 2-morphisms. It
is unchanged by a compatible first factor, and the data that detect it pass along monadic squares
and pseudofunctors.

* `HigherFusion.Reduction.isCasimir_of_section`: the Casimir element of a separable monad.
* `HigherFusion.Reduction.projection_idem`, `HigherFusion.Reduction.IsNatural.projection`: the
  projection is a natural idempotent.
* `HigherFusion.Reduction.projection_pasteSquare`: a compatible first factor.
* `HigherFusion.Reduction.isFree_comp`, `HigherFusion.Reduction.isFree_map`: free actions along
  monadic squares and pseudofunctors.
-/

universe w w₁ v v₁ u u₁

open CategoryTheory Bicategory

namespace HigherFusion.Reduction

variable {D : Type u} [Bicategory.{w, v} D]

/-- A bimodule section of the multiplication gives a Casimir element. -/
theorem isCasimir_of_section {X : D} {t : X ⟶ X} {μ : t ≫ t ⟶ t} {η : 𝟙 X ⟶ t}
    (hl : η ▷ t ≫ μ = (λ_ t).hom) (hr : t ◁ η ≫ μ = (ρ_ t).hom) {c : t ⟶ t ≫ t}
    (h₁ : μ ≫ c = t ◁ c ≫ (α_ t t t).inv ≫ μ ▷ t)
    (h₂ : μ ≫ c = c ▷ t ≫ (α_ t t t).hom ≫ t ◁ μ) (h₃ : c ≫ μ = 𝟙 t) :
    IsCasimir μ η (η ≫ c) where
  comm := by
    rw [Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.assoc, ← h₁,
      ← h₂, reassoc_of% hl, reassoc_of% hr, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
  mul := by rw [Category.assoc, h₃, Category.comp_id]

/-- Pseudofunctors carry Casimir elements to Casimir elements. -/
theorem IsCasimir.map {B : Type u₁} [Bicategory.{w₁, v₁} B] (P : B ⥤ᵖ D) {X : B} {t : X ⟶ X}
    {μ : t ≫ t ⟶ t} {η : 𝟙 X ⟶ t} {c : 𝟙 X ⟶ t ≫ t} (h : IsCasimir μ η c) :
    IsCasimir ((P.mapComp t t).inv ≫ P.map₂ μ) ((P.mapId X).inv ≫ P.map₂ η)
      ((P.mapId X).inv ≫ P.map₂ c ≫ (P.mapComp t t).hom) where
  comm := by
    have e := congrArg P.map₂ h.comm
    simp [P.map₂_associator, P.map₂_whisker_left, P.map₂_whisker_right,
      P.map₂_left_unitor, P.map₂_right_unitor, P.map₂_iso_inv] at e
    rw [← cancel_mono (P.mapComp t t).inv]
    simpa using e
  mul := by simp [← P.map₂_comp, h.mul]

variable {Z W X : D} {tZ : Z ⟶ Z} {tW : W ⟶ W} {tX : X ⟶ X} {εZ : tZ ⟶ 𝟙 Z} {εW : tW ⟶ 𝟙 W}
  {εX : tX ⟶ 𝟙 X}

/-- The projection is idempotent. -/
theorem projection_idem {G : Z ⟶ W} (σ : G ≫ tW ≅ tZ ≫ G) {μZ : tZ ≫ tZ ⟶ tZ} {ηZ : 𝟙 Z ⟶ tZ}
    {μW : tW ≫ tW ⟶ tW} {ηW : 𝟙 W ⟶ tW} {c : 𝟙 W ⟶ tW ≫ tW} (hZ : IsAlgebra μZ ηZ εZ)
    (hW : IsAlgebra μW ηW εW) (hσ : IsMonadNatural μZ ηZ μW ηW σ) (hc : IsCasimir μW ηW c) :
    projection σ εZ εW c ≫ projection σ εZ εW c = projection σ εZ εW c := by
  have hs := sides_projection σ hZ hW hσ hc
  have ha := leftAct_mul σ hZ hσ
  have hπ : projection σ εZ εW c =
      (ρ_ G).inv ≫ G ◁ c ≫ (α_ _ _ _).inv ≫ leftAct σ εZ ▷ tW ≫ G ◁ εW ≫ (ρ_ G).hom := rfl
  calc _ = (ρ_ G).inv ≫ G ◁ c ≫ (α_ _ _ _).inv ≫ leftAct σ εZ ▷ tW ≫
        ((G ◁ εW ≫ (ρ_ G).hom) ≫ projection σ εZ εW c) := by
        nth_rw 1 [hπ]
        simp only [Category.assoc]
    _ = (ρ_ G).inv ≫ G ◁ c ≫ (α_ _ _ _).inv ≫
        ((leftAct σ εZ ▷ tW ≫ leftAct σ εZ) ≫ projection σ εZ εW c) := by
        rw [hs, Category.assoc]
    _ = (ρ_ G).inv ≫ G ◁ ηW ≫ (leftAct σ εZ ≫ projection σ εZ εW c) := by
        rw [ha, ← hc.mul]
        simp
    _ = _ := by
        rw [← hs, Category.assoc, ← Bicategory.whiskerLeft_comp_assoc, hW.one]
        simp

/-- The projection is natural. -/
theorem IsNatural.projection {G G' : Z ⟶ W} {σ : G ≫ tW ≅ tZ ≫ G} {σ' : G' ≫ tW ≅ tZ ≫ G'}
    {i : G ⟶ G'} (h : IsNatural σ σ' i) (c : 𝟙 W ⟶ tW ≫ tW) :
    Reduction.projection σ εZ εW c ≫ i = i ≫ Reduction.projection σ' εZ εW c := by
  obtain ⟨h₁, h₂⟩ := h.sides (εX := εZ) (εY := εW)
  unfold Reduction.projection
  calc _ = (ρ_ G).inv ≫ G ◁ c ≫ (α_ _ _ _).inv ≫ leftAct σ εZ ▷ tW ≫
        (G ◁ εW ≫ (ρ_ G).hom) ≫ i := by simp only [Category.assoc]
    _ = (ρ_ G).inv ≫ G ◁ c ≫ (α_ _ _ _).inv ≫ (leftAct σ εZ ≫ i) ▷ tW ≫
        G' ◁ εW ≫ (ρ_ G').hom := by rw [h₁, comp_whiskerRight, Category.assoc]
    _ = (ρ_ G).inv ≫ (G ◁ c ≫ i ▷ (tW ≫ tW)) ≫ (α_ _ _ _).inv ≫ leftAct σ' εZ ▷ tW ≫
        G' ◁ εW ≫ (ρ_ G').hom := by
        rw [show leftAct σ εZ ≫ i = i ▷ tW ≫ leftAct σ' εZ from h₂]
        simp
    _ = _ := by rw [whisker_exchange]; simp

/-- The action through a compatible first factor. -/
theorem leftAct_pasteSquare {F : Z ⟶ X} {G : X ⟶ W} {σ : F ≫ tX ≅ tZ ≫ F}
    (τ : G ≫ tW ≅ tX ≫ G) (h : Compat εZ εX σ) :
    leftAct (pasteSquare σ τ) εZ = (α_ F G tW).hom ≫ F ◁ leftAct τ εX := by
  unfold Compat at h
  unfold leftAct pasteSquare
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ F ◁ τ.hom ⊗≫ (σ.hom ≫ εZ ▷ F ≫ (λ_ F).hom) ▷ G ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← h]; bicategory

/-- The projection of a composite with a compatible first factor. -/
theorem projection_pasteSquare {F : Z ⟶ X} {G : X ⟶ W} {σ : F ≫ tX ≅ tZ ≫ F}
    (τ : G ≫ tW ≅ tX ≫ G) (h : Compat εZ εX σ) (c : 𝟙 W ⟶ tW ≫ tW) :
    projection (pasteSquare σ τ) εZ εW c = F ◁ projection τ εX εW c := by
  unfold projection
  rw [leftAct_pasteSquare τ h]
  bicategory

/-- A free action followed by a monadic square is free. -/
theorem isFree_comp {G : Z ⟶ X} {R : X ⟶ W} {σ : G ≫ tX ≅ tZ ≫ G} {τ : R ≫ tW ≅ tX ≫ R}
    {μX : tX ≫ tX ⟶ tX} {ηX : 𝟙 X ⟶ tX} {μW : tW ≫ tW ⟶ tW} {ηW : 𝟙 W ⟶ tW} {R' : W ⟶ X}
    (κ : R' ≫ R ≅ 𝟙 W) (hτ : IsMonadNatural μX ηX μW ηW τ) {F : X ⟶ Z} (e : F ≫ G ≅ tX)
    (he : (α_ F G tX).hom ≫ F ◁ leftAct σ εZ ≫ e.hom = e.hom ▷ tX ≫ μX) :
    let e' : (R' ≫ F) ≫ G ≫ R ≅ tW := α_ _ _ _ ≪≫
      whiskerLeftIso R' ((α_ _ _ _).symm ≪≫ whiskerRightIso e R ≪≫ τ.symm) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso κ tW ≪≫ λ_ tW
    (α_ (R' ≫ F) (G ≫ R) tW).hom ≫ (R' ≫ F) ◁ leftAct (pasteSquare σ τ) εZ ≫ e'.hom =
      e'.hom ▷ tW ≫ μW := by
  intro e'
  simp only [e', Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  have hμ : R ◁ μW = (α_ R tW tW).inv ≫ τ.hom ▷ tW ≫ (α_ tX R tW).hom ≫ tX ◁ τ.hom ≫
      (α_ tX tX R).inv ≫ μX ▷ R ≫ τ.inv := by
    rw [← cancel_mono τ.hom, hτ.mul]
    simp
  have hl : leftAct (pasteSquare σ τ) εZ = (α_ G R tW).hom ≫ G ◁ τ.hom ≫ (α_ G tX R).inv ≫
      leftAct σ εZ ▷ R := by
    simp [leftAct, pasteSquare]
  calc _ = 𝟙 _ ⊗≫ R' ◁ (F ≫ G) ◁ τ.hom ⊗≫
        R' ◁ ((α_ F G tX).hom ≫ F ◁ leftAct σ εZ ≫ e.hom) ▷ R ⊗≫ R' ◁ τ.inv ⊗≫
        κ.hom ▷ tW ⊗≫ 𝟙 _ := by rw [hl]; bicategory
    _ = 𝟙 _ ⊗≫ R' ◁ ((F ≫ G) ◁ τ.hom ≫ e.hom ▷ (tX ≫ R)) ⊗≫ R' ◁ (μX ▷ R ≫ τ.inv) ⊗≫
        κ.hom ▷ tW ⊗≫ 𝟙 _ := by rw [he]; bicategory
    _ = 𝟙 _ ⊗≫ R' ◁ e.hom ▷ (R ≫ tW) ⊗≫ R' ◁ tX ◁ τ.hom ⊗≫ R' ◁ (μX ▷ R ≫ τ.inv) ⊗≫
        κ.hom ▷ tW ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ R' ◁ e.hom ▷ (R ≫ tW) ⊗≫ R' ◁ ((τ.inv ≫ τ.hom) ▷ tW ≫ (α_ tX R tW).hom) ⊗≫
        R' ◁ tX ◁ τ.hom ⊗≫ R' ◁ (μX ▷ R ≫ τ.inv) ⊗≫ κ.hom ▷ tW ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ R' ◁ e.hom ▷ (R ≫ tW) ⊗≫ R' ◁ τ.inv ▷ tW ⊗≫
        ((R' ≫ R) ◁ μW ≫ κ.hom ▷ tW) ⊗≫ 𝟙 _ := by
        rw [show (R' ≫ R) ◁ μW = (α_ _ _ _).hom ≫ R' ◁ R ◁ μW ≫ (α_ _ _ _).inv from
          comp_whiskerLeft _ _ _, hμ]
        bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- The image of a free action is free. -/
theorem isFree_map {B : Type u₁} [Bicategory.{w₁, v₁} B] (P : B ⥤ᵖ D) {Z W : B} {tZ : Z ⟶ Z}
    {tW : W ⟶ W} {εZ : tZ ⟶ 𝟙 Z} {G : Z ⟶ W} {σ : G ≫ tW ≅ tZ ≫ G} {μW : tW ≫ tW ⟶ tW}
    {F : W ⟶ Z} (e : F ≫ G ≅ tW)
    (he : (α_ F G tW).hom ≫ F ◁ leftAct σ εZ ≫ e.hom = e.hom ▷ tW ≫ μW) :
    let e' : P.map F ≫ P.map G ≅ P.map tW := (P.mapComp F G).symm ≪≫ P.map₂Iso e
    (α_ (P.map F) (P.map G) (P.map tW)).hom ≫
        P.map F ◁ leftAct (mapSquare P σ) (P.map₂ εZ ≫ (P.mapId Z).hom) ≫ e'.hom =
      e'.hom ▷ P.map tW ≫ (P.mapComp tW tW).inv ≫ P.map₂ μW := by
  intro e'
  have hl : leftAct (mapSquare P σ) (P.map₂ εZ ≫ (P.mapId Z).hom) =
      (P.mapComp G tW).inv ≫ P.map₂ (leftAct σ εZ) := by
    simp [leftAct, mapSquare_hom, P.map₂_whisker_right, P.map₂_left_unitor]
  have h := congrArg P.map₂ he
  rw [hl]
  generalize leftAct σ εZ = y at h ⊢
  refine (cancel_epi ((P.mapComp F G).hom ▷ P.map tW)).1 ?_
  refine (cancel_epi (P.mapComp (F ≫ G) tW).hom).1 ?_
  simpa [e', P.map₂_associator, P.map₂_whisker_left, P.map₂_whisker_right] using h

end HigherFusion.Reduction
