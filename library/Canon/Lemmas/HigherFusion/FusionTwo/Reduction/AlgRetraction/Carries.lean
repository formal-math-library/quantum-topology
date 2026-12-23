/-
Squares that carry one Casimir element to another, and the projection onto compatible 1-morphisms.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Detection
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.TransSquare
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Transport

/-!
# Squares carrying Casimir elements

A square `τ : G ≫ tY ≅ tX ≫ G` carries an element of `tY ≫ tY` to one of `tX ≫ tX` when pushing
the first through `G` twice gives the second. Images of such squares and naturality squares of
strong transformations have this property, and it makes the projection commute with a compatible
second factor.

## Main definitions and results

* `HigherFusion.Reduction.Carries`: the condition.
* `HigherFusion.Reduction.Carries.map`, `HigherFusion.Reduction.Carries.conj`,
  `HigherFusion.Reduction.carries_naturality`: its sources.
* `HigherFusion.Reduction.projection_pasteSquare_right`: a compatible second factor.
* `HigherFusion.Reduction.projection_mapSquare`: the projection of an image.
* `HigherFusion.Reduction.projection_eq_id`: a compatible 1-morphism is its own image.
-/

universe w w₁ v v₁ u u₁

open CategoryTheory Bicategory

namespace HigherFusion.Reduction

variable {D : Type u} [Bicategory.{w, v} D]

/-- The square `τ` carries `cY` to `cX` when it is pushed through the 1-morphism twice. -/
def Carries {X Y : D} {tX : X ⟶ X} {tY : Y ⟶ Y} {G : X ⟶ Y} (τ : G ≫ tY ≅ tX ≫ G)
    (cX : 𝟙 X ⟶ tX ≫ tX) (cY : 𝟙 Y ⟶ tY ≫ tY) : Prop :=
  (ρ_ G).inv ≫ G ◁ cY ≫ (α_ G tY tY).inv ≫ τ.hom ▷ tY ≫ (α_ tX G tY).hom ≫ tX ◁ τ.hom ≫
      (α_ tX tX G).inv =
    (λ_ G).inv ≫ cX ▷ G

variable {X Y Z W : D} {tX : X ⟶ X} {tY : Y ⟶ Y} {tZ : Z ⟶ Z} {tW : W ⟶ W}
  {εX : tX ⟶ 𝟙 X} {εY : tY ⟶ 𝟙 Y} {εZ : tZ ⟶ 𝟙 Z} {εW : tW ⟶ 𝟙 W}

/-- The projection of a composite with a compatible second factor. -/
theorem projection_pasteSquare_right {F : Z ⟶ X} {G : X ⟶ W} (σ : F ≫ tX ≅ tZ ≫ F)
    {τ : G ≫ tW ≅ tX ≫ G} (h : Compat εX εW τ) {cX : 𝟙 X ⟶ tX ≫ tX} {cW : 𝟙 W ⟶ tW ≫ tW}
    (hc : Carries τ cX cW) :
    projection (pasteSquare σ τ) εZ εW cW = projection σ εZ εX cX ▷ G := by
  unfold Compat at h
  have hl : leftAct (pasteSquare σ τ) εZ = (α_ F G tW).hom ≫ F ◁ τ.hom ≫ (α_ F tX G).inv ≫
      leftAct σ εZ ▷ G := by
    simp [leftAct, pasteSquare]
  unfold projection
  rw [hl]
  generalize leftAct σ εZ = y
  calc _ = 𝟙 _ ⊗≫ F ◁ G ◁ cW ⊗≫ F ◁ τ.hom ▷ tW ⊗≫ y ▷ G ▷ tW ⊗≫
        F ◁ (G ◁ εW ≫ (ρ_ G).hom) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ F ◁ G ◁ cW ⊗≫ F ◁ τ.hom ▷ tW ⊗≫ (y ▷ (G ≫ tW) ≫ F ◁ τ.hom) ⊗≫
        F ◁ εX ▷ G ⊗≫ 𝟙 _ := by rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ F ◁ G ◁ cW ⊗≫ F ◁ τ.hom ▷ tW ⊗≫ (F ≫ tX) ◁ τ.hom ⊗≫ y ▷ (tX ≫ G) ⊗≫
        F ◁ εX ▷ G ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ F ◁ ((ρ_ G).inv ≫ G ◁ cW ≫ (α_ G tW tW).inv ≫ τ.hom ▷ tW ≫
          (α_ tX G tW).hom ≫ tX ◁ τ.hom ≫ (α_ tX tX G).inv) ⊗≫ y ▷ (tX ≫ G) ⊗≫
        F ◁ εX ▷ G ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [hc]; bicategory

/-- A compatible 1-morphism is fixed by the projection. -/
theorem projection_eq_id {G : Z ⟶ W} {σ : G ≫ tW ≅ tZ ≫ G} (h : Compat εZ εW σ)
    {μW : tW ≫ tW ⟶ tW} {ηW : 𝟙 W ⟶ tW} {c : 𝟙 W ⟶ tW ≫ tW} (hW : IsAlgebra μW ηW εW)
    (hc : IsCasimir μW ηW c) : projection σ εZ εW c = 𝟙 G := by
  unfold Compat at h
  unfold projection leftAct
  rw [← h]
  calc _ = 𝟙 _ ⊗≫ G ◁ c ⊗≫ G ◁ (εW ▷ tW ≫ 𝟙 W ◁ εW) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ G ◁ c ⊗≫ G ◁ (tW ◁ εW ≫ (ρ_ tW).hom ≫ εW) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ G ◁ ((c ≫ μW) ≫ εW) ⊗≫ 𝟙 _ := by
        rw [Category.assoc, hW.mul]; bicategory
    _ = _ := by rw [hc.mul, hW.one]; bicategory

/-- Squares moved along isomorphisms carry the moved elements. -/
theorem Carries.conj {tX' : X ⟶ X} {tY' : Y ⟶ Y} {G : X ⟶ Y} {τ : G ≫ tY ≅ tX ≫ G}
    {cX : 𝟙 X ⟶ tX ≫ tX} {cY : 𝟙 Y ⟶ tY ≫ tY} (h : Carries τ cX cY) (φX : tX ≅ tX')
    (φY : tY ≅ tY') :
    Carries (conjSquare φX φY τ) (cX ≫ φX.hom ▷ tX ≫ tX' ◁ φX.hom)
      (cY ≫ φY.hom ▷ tY ≫ tY' ◁ φY.hom) := by
  unfold Carries at h ⊢
  simp only [conjSquare, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ G ◁ cY ⊗≫ G ◁ φY.hom ▷ tY ⊗≫ G ◁ tY' ◁ φY.hom ⊗≫ G ◁ φY.inv ▷ tY' ⊗≫
        τ.hom ▷ tY' ⊗≫ φX.hom ▷ G ▷ tY' ⊗≫ tX' ◁ G ◁ φY.inv ⊗≫ tX' ◁ τ.hom ⊗≫
        tX' ◁ φX.hom ▷ G ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ G ◁ cY ⊗≫ G ◁ φY.hom ▷ tY ⊗≫
        G ◁ (tY' ◁ φY.hom ≫ φY.inv ▷ tY') ⊗≫
        τ.hom ▷ tY' ⊗≫ (φX.hom ▷ (G ≫ tY') ≫ tX' ◁ (G ◁ φY.inv)) ⊗≫ tX' ◁ τ.hom ⊗≫
        tX' ◁ φX.hom ▷ G ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ G ◁ cY ⊗≫ G ◁ (φY.hom ≫ φY.inv) ▷ tY ⊗≫
        ((G ≫ tY) ◁ φY.hom ≫ τ.hom ▷ tY') ⊗≫
        tX ◁ G ◁ φY.inv ⊗≫ φX.hom ▷ (G ≫ tY) ⊗≫ tX' ◁ τ.hom ⊗≫
        tX' ◁ φX.hom ▷ G ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (η := φY.inv), ← whisker_exchange (η := φX.hom)]; bicategory
    _ = 𝟙 _ ⊗≫ G ◁ cY ⊗≫ G ◁ (φY.hom ≫ φY.inv) ▷ tY ⊗≫ τ.hom ▷ tY ⊗≫
        tX ◁ G ◁ (φY.hom ≫ φY.inv) ⊗≫
        (φX.hom ▷ (G ≫ tY) ≫ tX' ◁ τ.hom) ⊗≫ tX' ◁ φX.hom ▷ G ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (η := τ.hom)]; bicategory
    _ = 𝟙 _ ⊗≫ ((ρ_ G).inv ≫ G ◁ cY ≫ (α_ G tY tY).inv ≫ τ.hom ▷ tY ≫ (α_ tX G tY).hom ≫
          tX ◁ τ.hom ≫ (α_ tX tX G).inv) ⊗≫ φX.hom ▷ tX ▷ G ⊗≫
        tX' ◁ φX.hom ▷ G ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, ← whisker_exchange (η := φX.hom)]; bicategory
    _ = _ := by rw [h]; bicategory

section Map

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] (P : B ⥤ᵖ D)

/-- The image of a square carries the image elements. -/
theorem Carries.map {X Y : B} {tX : X ⟶ X} {tY : Y ⟶ Y} {G : X ⟶ Y} {τ : G ≫ tY ≅ tX ≫ G}
    {cX : 𝟙 X ⟶ tX ≫ tX} {cY : 𝟙 Y ⟶ tY ≫ tY} (h : Carries τ cX cY) :
    Carries (mapSquare P τ) ((P.mapId X).inv ≫ P.map₂ cX ≫ (P.mapComp tX tX).hom)
      ((P.mapId Y).inv ≫ P.map₂ cY ≫ (P.mapComp tY tY).hom) := by
  unfold Carries at h ⊢
  have e := congrArg P.map₂ h
  simp [P.map₂_associator, P.map₂_whisker_left, P.map₂_whisker_right, P.map₂_left_unitor,
    P.map₂_right_unitor, P.map₂_iso_inv] at e
  rw [← cancel_mono ((P.mapComp tX tX).inv ▷ P.map G),
    ← cancel_mono (P.mapComp (tX ≫ tX) G).inv]
  simpa [mapSquare_hom] using e

/-- The projection of an image is the image of the projection. -/
theorem projection_mapSquare {Z W : B} {tZ : Z ⟶ Z} {tW : W ⟶ W} (εZ : tZ ⟶ 𝟙 Z)
    (εW : tW ⟶ 𝟙 W) {G : Z ⟶ W} (σ : G ≫ tW ≅ tZ ≫ G) (c : 𝟙 W ⟶ tW ≫ tW) :
    projection (mapSquare P σ) (P.map₂ εZ ≫ (P.mapId Z).hom) (P.map₂ εW ≫ (P.mapId W).hom)
        ((P.mapId W).inv ≫ P.map₂ c ≫ (P.mapComp tW tW).hom) =
      P.map₂ (projection σ εZ εW c) := by
  have hl : leftAct (mapSquare P σ) (P.map₂ εZ ≫ (P.mapId Z).hom) =
      (P.mapComp G tW).inv ≫ P.map₂ (leftAct σ εZ) := by
    simp [leftAct, mapSquare_hom, P.map₂_whisker_right, P.map₂_left_unitor]
  unfold projection
  rw [hl]
  generalize leftAct σ εZ = y
  simp [P.map₂_associator, P.map₂_whisker_left, P.map₂_whisker_right, P.map₂_left_unitor,
    P.map₂_right_unitor, P.map₂_iso_inv]

variable {F G : B ⥤ᵖ D} (θ : Pseudofunctor.StrongTrans F G)

/-- Naturality squares carry images of elements. -/
theorem carries_naturality {X : B} {b : X ⟶ X} (c : 𝟙 X ⟶ b ≫ b) :
    Carries (transSquare θ b) ((F.mapId X).inv ≫ F.map₂ c ≫ (F.mapComp b b).hom)
      ((G.mapId X).inv ≫ G.map₂ c ≫ (G.mapComp b b).hom) := by
  unfold Carries transSquare
  have e₁ := θ.naturality_naturality c
  have e₂ := θ.naturality_comp b b
  have e₃ := θ.naturality_id X
  simp only [Iso.symm_hom, Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  have k₂ : θ.app X ◁ (G.mapComp b b).hom ≫ (α_ _ _ _).inv ≫ (θ.naturality b).inv ▷ G.map b ≫
      (α_ _ _ _).hom ≫ F.map b ◁ (θ.naturality b).inv ≫ (α_ _ _ _).inv =
      (θ.naturality (b ≫ b)).inv ≫ (F.mapComp b b).hom ▷ θ.app X := by
    rw [← cancel_epi (θ.naturality (b ≫ b)).hom, Iso.hom_inv_id_assoc, reassoc_of% e₂]
    simp
  rw [k₂]
  have k₁ : θ.app X ◁ G.map₂ c ≫ (θ.naturality (b ≫ b)).inv =
      (θ.naturality (𝟙 X)).inv ≫ F.map₂ c ▷ θ.app X := by
    rw [Iso.eq_inv_comp, ← reassoc_of% e₁]
    simp
  rw [reassoc_of% k₁]
  have k₀ : (ρ_ (θ.app X)).inv ≫ θ.app X ◁ (G.mapId X).inv ≫ (θ.naturality (𝟙 X)).inv =
      (λ_ (θ.app X)).inv ≫ (F.mapId X).inv ▷ θ.app X := by
    rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc,
      ← cancel_mono (θ.app X ◁ (G.mapId X).hom)]
    simp only [Category.assoc]
    rw [e₃]
    simp
  rw [reassoc_of% k₀]

end Map

end HigherFusion.Reduction
