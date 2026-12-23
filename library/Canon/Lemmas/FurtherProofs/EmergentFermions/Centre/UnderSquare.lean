/-
Squares between images and composites under a homomorphism of bicategories.
-/
import Canon.Lemmas.Bicategory.OverCell
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.BraidingMonoidalCore

/-!
# Squares under a homomorphism

A square `G u ≫ h' ≅ h ≫ u'` compares the image of a 1-morphism `u` with a 1-morphism `u'`. Such
squares compose, and a comparison of `h` with `h₀` is such a square over identities. A composite of
five squares, three of them comparisons, reduces to the other two.

* `FurtherProofs.EmergentFermions.underComp`, `FurtherProofs.EmergentFermions.underUnit`: the
  composites and the comparisons.
* `FurtherProofs.EmergentFermions.underComp_legsComm`: 2-morphisms between the legs.
* `FurtherProofs.EmergentFermions.underComp_five`: the composite of five squares.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {P : Type u₁} [Bicategory.{w₁, v₁} P] {D : Type u₂} [Bicategory.{w₂, v₂} D] (G : P ⥤ᵖ D)
  {X Y Z : P} {x y z : D} {h h₀ : G.obj X ⟶ x} {h' h₀' : G.obj Y ⟶ y} {h'' : G.obj Z ⟶ z}

/-- The composite of two squares under a homomorphism. -/
def underComp {u : X ⟶ Y} {v : Y ⟶ Z} {u' : x ⟶ y} {v' : y ⟶ z} (N : G.map u ≫ h' ≅ h ≫ u')
    (M : G.map v ≫ h'' ≅ h' ≫ v') : G.map (u ≫ v) ≫ h'' ≅ h ≫ u' ≫ v' :=
  whiskerRightIso (G.mapComp u v) h'' ≪≫ sqVPaste N M

/-- A comparison as a square over identities. -/
def underUnit {h h₀ : G.obj X ⟶ x} (r : h ≅ h₀) : G.map (𝟙 X) ≫ h ≅ h₀ ≫ 𝟙 x :=
  whiskerRightIso (G.mapId X) h ≪≫ λ_ h ≪≫ r ≪≫ (ρ_ h₀).symm

variable {G}

/-- 2-morphisms between the legs of two pairs of squares. -/
theorem underComp_legsComm {u u₀ : X ⟶ Y} {v v₀ : Y ⟶ Z} {u' u₀' : x ⟶ y} {v' v₀' : y ⟶ z}
    {N : G.map u ≫ h' ≅ h ≫ u'} {M : G.map v ≫ h'' ≅ h' ≫ v'} {N₀ : G.map u₀ ≫ h' ≅ h ≫ u₀'}
    {M₀ : G.map v₀ ≫ h'' ≅ h' ≫ v₀'} {t : u ⟶ u₀} {t' : u' ⟶ u₀'} {s : v ⟶ v₀} {s' : v' ⟶ v₀'}
    (hN : LegsComm N N₀ (G.map₂ t) t') (hM : LegsComm M M₀ (G.map₂ s) s') :
    LegsComm (underComp G N M) (underComp G N₀ M₀) (G.map₂ (t ▷ v ≫ u₀ ◁ s))
      (t' ▷ v' ≫ u₀' ◁ s') := by
  have h := hN.sqVPaste hM
  unfold LegsComm at h ⊢
  simp only [underComp, Iso.trans_hom, whiskerRightIso_hom, Category.assoc, ← h]
  simp only [← comp_whiskerRight_assoc, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_whisker_right, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- A comparison before a square. -/
theorem underComp_underUnit_left {u : X ⟶ Y} {u' : x ⟶ y} (r : h ≅ h₀)
    (N : G.map u ≫ h' ≅ h ≫ u') :
    LegsComm (underComp G (underUnit G r) N) (Bicategory.conjSquare N r (Iso.refl _))
      (G.map₂ (λ_ u).hom) (λ_ u').hom := by
  simp only [LegsComm, underComp, underUnit, Bicategory.conjSquare, Bicategory.sqVPaste,
    Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_inv,
    Pseudofunctor.map₂_left_unitor]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (G.mapComp (𝟙 X) u).hom ▷ h' ⊗≫
          (G.map (𝟙 X) ◁ N.hom ≫ (G.mapId X).hom ▷ (h ≫ u')) ⊗≫ r.hom ▷ u' ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- A comparison after a square. -/
theorem underComp_underUnit_right {u : X ⟶ Y} {u' : x ⟶ y} (N : G.map u ≫ h' ≅ h ≫ u')
    (r : h₀' ≅ h') :
    LegsComm (underComp G N (underUnit G r)) (Bicategory.conjSquare N (Iso.refl _) r.symm)
      (G.map₂ (ρ_ u).hom) (ρ_ u').hom := by
  simp only [LegsComm, underComp, underUnit, Bicategory.conjSquare, Bicategory.sqVPaste,
    Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.refl_hom, Pseudofunctor.map₂_right_unitor]
  bicategory

/-- The inverse of a square that is inverse to a comparison. -/
theorem legsComm_underUnit_symm {h₁ h₂ : G.obj X ⟶ x} {r : h₂ ≅ h₁} {f : X ⟶ X} {f' : x ⟶ x}
    {N : G.map f ≫ h₁ ≅ h₂ ≫ f'} {u : 𝟙 X ≅ 𝟙 X ≫ f} {u' : 𝟙 x ≅ 𝟙 x ≫ f'} {i : 𝟙 X ≅ 𝟙 X}
    {i' : 𝟙 x ≅ 𝟙 x} (hi : i = Iso.refl _) (hi' : i' = Iso.refl _)
    (H : LegsComm (underUnit G (Iso.refl h₁)) (underComp G (underUnit G r) N) (G.map₂ u.hom)
      u'.hom) :
    LegsComm N (underUnit G r.symm)
      (G.map₂ ((λ_ f).symm ≪≫ whiskerRightIso i.symm f ≪≫ u.symm).hom)
      ((λ_ f').symm ≪≫ whiskerRightIso i'.symm f' ≪≫ u'.symm).hom := by
  subst hi hi'
  have h₀ := LegsComm.inv (G.map₂Iso (u ≪≫ λ_ f)) (u' ≪≫ λ_ f')
    ((H.comp (underComp_underUnit_left r N)).of_eq (G.map₂_comp _ _).symm rfl)
  have hE : G.map₂ ((λ_ f).symm ≪≫ whiskerRightIso (Iso.refl _).symm f ≪≫ u.symm).hom =
      (G.map₂Iso (u ≪≫ λ_ f)).inv := congrArg G.map₂ (by simp)
  have hE' : ((λ_ f').symm ≪≫ whiskerRightIso (Iso.refl _).symm f' ≪≫ u'.symm).hom =
      (u' ≪≫ λ_ f').inv := by simp
  have hr : (underUnit G r.symm).hom = (underUnit G (Iso.refl h₁)).hom ≫ r.inv ▷ 𝟙 x := by
    simp [underUnit]
  have hN : (Bicategory.conjSquare N r (Iso.refl _)).hom = N.hom ≫ r.hom ▷ f' := by
    simp [Bicategory.conjSquare]
  unfold LegsComm at h₀ ⊢
  rw [hE, hE', hr, reassoc_of% h₀, hN, Category.assoc, whisker_exchange,
    hom_inv_whiskerRight_assoc]

/-- **Five squares**, three of which are comparisons. -/
theorem underComp_five {H₁ H₂ : G.obj X ⟶ x} {H₃ H₄ : G.obj Y ⟶ y} {H₅ H₆ : G.obj Z ⟶ z}
    {f₁ : X ⟶ X} {f₂ p : X ⟶ Y} {f₃ : Y ⟶ Y} {f₄ q : Y ⟶ Z} {f₅ : Z ⟶ Z} {f₁' : x ⟶ x}
    {f₂' p' : x ⟶ y} {f₃' : y ⟶ y} {f₄' q' : y ⟶ z} {f₅' : z ⟶ z} {n₁ : G.map f₁ ≫ H₂ ≅ H₁ ≫ f₁'}
    {n₂ : G.map f₂ ≫ H₃ ≅ H₂ ≫ f₂'} {n₃ : G.map f₃ ≫ H₄ ≅ H₃ ≫ f₃'}
    {n₄ : G.map f₄ ≫ H₅ ≅ H₄ ≫ f₄'} {n₅ : G.map f₅ ≫ H₆ ≅ H₅ ≫ f₅'}
    {L : G.map p ≫ H₃ ≅ H₂ ≫ p'} {R : G.map q ≫ H₅ ≅ H₄ ≫ q'} {r₁ : H₂ ≅ H₁} {r₂ : H₄ ≅ H₃}
    {r₃ : H₆ ≅ H₅} {e₁ : f₁ ≅ 𝟙 X} {e₂ : f₂ ≅ p} {e₃ : f₃ ≅ 𝟙 Y} {e₄ : f₄ ≅ q} {e₅ : f₅ ≅ 𝟙 Z}
    {e₁' : f₁' ≅ 𝟙 x} {e₂' : f₂' ≅ p'} {e₃' : f₃' ≅ 𝟙 y} {e₄' : f₄' ≅ q'} {e₅' : f₅' ≅ 𝟙 z}
    (h₁ : LegsComm n₁ (underUnit G r₁) (G.map₂ e₁.hom) e₁'.hom)
    (h₂ : LegsComm n₂ L (G.map₂ e₂.hom) e₂'.hom)
    (h₃ : LegsComm n₃ (underUnit G r₂) (G.map₂ e₃.hom) e₃'.hom)
    (h₄ : LegsComm n₄ R (G.map₂ e₄.hom) e₄'.hom)
    (h₅ : LegsComm n₅ (underUnit G r₃) (G.map₂ e₅.hom) e₅'.hom) :
    LegsComm (underComp G n₁ (underComp G n₂ (underComp G n₃ (underComp G n₄ n₅))))
      (Bicategory.conjSquare (underComp G L (Bicategory.conjSquare R r₂ r₃.symm)) r₁ (Iso.refl _))
      (G.map₂ (readComp e₁ (readComp e₂ (readComp e₃ (readComp e₄ e₅))) ≪≫ λ_ _ ≪≫
        whiskerLeftIso _ (λ_ _ ≪≫ ρ_ _)).hom)
      (readComp e₁' (readComp e₂' (readComp e₃' (readComp e₄' e₅'))) ≪≫ λ_ _ ≪≫
        whiskerLeftIso _ (λ_ _ ≪≫ ρ_ _)).hom := by
  have k₁ := (underComp_legsComm h₄ h₅).comp (underComp_underUnit_right R r₃)
  have k₂ := (underComp_legsComm h₃ (k₁.of_eq (G.map₂_comp _ _).symm rfl)).comp
    (underComp_underUnit_left r₂ _)
  have k₃ := underComp_legsComm h₂ (k₂.of_eq (G.map₂_comp _ _).symm rfl)
  have k₄ := (underComp_legsComm h₁ k₃).comp (underComp_underUnit_left r₁ _)
  have hc : Bicategory.conjSquare (Bicategory.conjSquare R (Iso.refl _) r₃.symm) r₂ (Iso.refl _) =
      Bicategory.conjSquare R r₂ r₃.symm := by
    ext
    simp [Bicategory.conjSquare]
  rw [hc] at k₄
  refine (k₄.of_eq (G.map₂_comp _ _).symm rfl).of_eq (congrArg G.map₂ ?_) ?_
  · simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
    bicategory
  · simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
    bicategory

end FurtherProofs.EmergentFermions
