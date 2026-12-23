/-
Natural families of squares between functors of hom categories.
-/
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.NatIso

/-!
# Intertwining composition functors

Functors `P`, `Q` from a category into categories of 1-morphisms of a bicategory are intertwined
by 1-morphisms `X`, `Y` when `X ≫ P -` and `Q - ≫ Y` are naturally isomorphic.

* `CategoryTheory.Bicategory.intertwineComp`: intertwinings compose.
* `CategoryTheory.Bicategory.intertwineInv`: they invert along inverses of `X` and `Y`.
* `CategoryTheory.Bicategory.retractIncl`, `CategoryTheory.Bicategory.retractProj`: an
  intertwining with the identity makes it a natural retract.
-/

universe w v u v₁ u₁

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {A : Type u₁} [Category.{v₁} A]
  {p p' q q' o r a b : B} {P : A ⥤ (p' ⟶ q)} {Q : A ⥤ (p ⟶ q')} {R : A ⥤ (o ⟶ r)}

/-- Intertwinings compose. -/
def intertwineComp {X : p ⟶ p'} {Y : q' ⟶ q} {X' : o ⟶ p} {Y' : r ⟶ q'}
    (σ : P ⋙ precomp q X ≅ Q ⋙ postcomp p Y) (τ : Q ⋙ precomp q' X' ≅ R ⋙ postcomp o Y') :
    P ⋙ precomp q (X' ≫ X) ≅ R ⋙ postcomp o (Y' ≫ Y) :=
  NatIso.ofComponents (fun θ => α_ X' X (P.obj θ) ≪≫ whiskerLeftIso X' (σ.app θ) ≪≫
      (α_ X' (Q.obj θ) Y).symm ≪≫ whiskerRightIso (τ.app θ) Y ≪≫ α_ (R.obj θ) Y' Y)
    fun {θ φ} f => by
      let sθ : X ≫ P.obj θ ⟶ Q.obj θ ≫ Y := σ.hom.app θ
      let sφ : X ≫ P.obj φ ⟶ Q.obj φ ≫ Y := σ.hom.app φ
      let tθ : X' ≫ Q.obj θ ⟶ R.obj θ ≫ Y' := τ.hom.app θ
      let tφ : X' ≫ Q.obj φ ⟶ R.obj φ ≫ Y' := τ.hom.app φ
      have hσ : X ◁ P.map f ≫ sφ = sθ ≫ Q.map f ▷ Y := σ.hom.naturality f
      have hτ : X' ◁ Q.map f ≫ tφ = tθ ≫ R.map f ▷ Y' := τ.hom.naturality f
      change (X' ≫ X) ◁ P.map f ≫ (α_ X' X (P.obj φ)).hom ≫ X' ◁ sφ ≫
          (α_ X' (Q.obj φ) Y).inv ≫ tφ ▷ Y ≫ (α_ (R.obj φ) Y' Y).hom =
        ((α_ X' X (P.obj θ)).hom ≫ X' ◁ sθ ≫ (α_ X' (Q.obj θ) Y).inv ≫ tθ ▷ Y ≫
          (α_ (R.obj θ) Y' Y).hom) ≫ R.map f ▷ (Y' ≫ Y)
      calc
        _ = 𝟙 _ ⊗≫ X' ◁ (X ◁ P.map f ≫ sφ) ⊗≫ tφ ▷ Y ⊗≫ 𝟙 _ := by
          bicategory
        _ = 𝟙 _ ⊗≫ X' ◁ sθ ⊗≫ (X' ◁ Q.map f ≫ tφ) ▷ Y ⊗≫ 𝟙 _ := by
          rw [hσ]; bicategory
        _ = _ := by rw [hτ]; bicategory

/-- Intertwinings invert along inverses of the two 1-morphisms. -/
def intertwineInv {X : p ⟶ p'} {Y : q' ⟶ q} {X' : p' ⟶ p} {Y' : q ⟶ q'}
    (σ : Q ⋙ postcomp p Y ≅ P ⋙ precomp q X) (u : 𝟙 p' ≅ X' ≫ X) (v : 𝟙 q' ≅ Y ≫ Y') :
    Q ⋙ precomp q' X' ≅ P ⋙ postcomp p' Y' :=
  NatIso.ofComponents (fun θ => whiskerLeftIso X' ((ρ_ (Q.obj θ)).symm ≪≫
      whiskerLeftIso (Q.obj θ) v ≪≫ (α_ _ Y Y').symm ≪≫ whiskerRightIso (σ.app θ) Y' ≪≫
      α_ X (P.obj θ) Y') ≪≫ (α_ X' X _).symm ≪≫ whiskerRightIso u.symm _ ≪≫ λ_ _)
    fun {θ φ} f => by
      let sθ : Q.obj θ ≫ Y ⟶ X ≫ P.obj θ := σ.hom.app θ
      let sφ : Q.obj φ ≫ Y ⟶ X ≫ P.obj φ := σ.hom.app φ
      have hσ : Q.map f ▷ Y ≫ sφ = sθ ≫ X ◁ P.map f := σ.hom.naturality f
      change X' ◁ Q.map f ≫ X' ◁ ((ρ_ _).inv ≫ Q.obj φ ◁ v.hom ≫ (α_ _ Y Y').inv ≫ sφ ▷ Y' ≫
          (α_ X (P.obj φ) Y').hom) ≫ (α_ X' X _).inv ≫ u.inv ▷ _ ≫ (λ_ (P.obj φ ≫ Y')).hom =
        (X' ◁ ((ρ_ _).inv ≫ Q.obj θ ◁ v.hom ≫ (α_ _ Y Y').inv ≫ sθ ▷ Y' ≫
          (α_ X (P.obj θ) Y').hom) ≫ (α_ X' X _).inv ≫ u.inv ▷ _ ≫ (λ_ (P.obj θ ≫ Y')).hom) ≫
          P.map f ▷ Y'
      calc
        _ = 𝟙 _ ⊗≫ X' ◁ (Q.map f ▷ 𝟙 q' ≫ Q.obj φ ◁ v.hom) ⊗≫ X' ◁ sφ ▷ Y' ⊗≫
              u.inv ▷ (P.obj φ ≫ Y') ⊗≫ 𝟙 _ := by bicategory
        _ = 𝟙 _ ⊗≫ X' ◁ Q.obj θ ◁ v.hom ⊗≫ X' ◁ (Q.map f ▷ Y ≫ sφ) ▷ Y' ⊗≫
              u.inv ▷ (P.obj φ ≫ Y') ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
        _ = 𝟙 _ ⊗≫ X' ◁ Q.obj θ ◁ v.hom ⊗≫ X' ◁ sθ ▷ Y' ⊗≫
              ((X' ≫ X) ◁ P.map f ▷ Y' ≫ u.inv ▷ (P.obj φ ≫ Y')) ⊗≫ 𝟙 _ := by
          rw [hσ]; bicategory
        _ = _ := by rw [whisker_exchange]; bicategory

variable {P : (a ⟶ b) ⥤ (p' ⟶ q)} {X : a ⟶ p'} {Y : b ⟶ q} {Y' : q ⟶ b}

/-- The identity into the composite of an intertwining. -/
def retractIncl (σ : P ⋙ precomp q X ≅ 𝟭 _ ⋙ postcomp a Y) (i : 𝟙 b ⟶ Y ≫ Y') :
    𝟭 (a ⟶ b) ⟶ (P ⋙ precomp q X) ⋙ postcomp a Y' where
  app θ := (ρ_ θ).inv ≫ θ ◁ i ≫ (α_ θ Y Y').inv ≫ σ.inv.app θ ▷ Y'
  naturality θ φ f := by
    let sθ : θ ≫ Y ⟶ X ≫ P.obj θ := σ.inv.app θ
    let sφ : φ ≫ Y ⟶ X ≫ P.obj φ := σ.inv.app φ
    have hσ : f ▷ Y ≫ sφ = sθ ≫ X ◁ P.map f := σ.inv.naturality f
    change f ≫ (ρ_ φ).inv ≫ φ ◁ i ≫ (α_ φ Y Y').inv ≫ sφ ▷ Y' =
      ((ρ_ θ).inv ≫ θ ◁ i ≫ (α_ θ Y Y').inv ≫ sθ ▷ Y') ≫ (X ◁ P.map f) ▷ Y'
    simp only [Category.assoc]
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight, hσ, comp_whiskerRight]

/-- The composite of an intertwining onto the identity. -/
def retractProj (σ : P ⋙ precomp q X ≅ 𝟭 _ ⋙ postcomp a Y) (π : Y ≫ Y' ⟶ 𝟙 b) :
    (P ⋙ precomp q X) ⋙ postcomp a Y' ⟶ 𝟭 (a ⟶ b) where
  app θ := σ.hom.app θ ▷ Y' ≫ (α_ θ Y Y').hom ≫ θ ◁ π ≫ (ρ_ θ).hom
  naturality θ φ f := by
    let sθ : X ≫ P.obj θ ⟶ θ ≫ Y := σ.hom.app θ
    let sφ : X ≫ P.obj φ ⟶ φ ≫ Y := σ.hom.app φ
    have hσ : X ◁ P.map f ≫ sφ = sθ ≫ f ▷ Y := σ.hom.naturality f
    change (X ◁ P.map f) ▷ Y' ≫ sφ ▷ Y' ≫ (α_ φ Y Y').hom ≫ φ ◁ π ≫ (ρ_ φ).hom =
      (sθ ▷ Y' ≫ (α_ θ Y Y').hom ≫ θ ◁ π ≫ (ρ_ θ).hom) ≫ f
    simp only [Category.assoc]
    rw [← comp_whiskerRight_assoc, hσ, comp_whiskerRight, Category.assoc,
      associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]

/-- The two form a natural retraction. -/
theorem retractIncl_retractProj (σ : P ⋙ precomp q X ≅ 𝟭 _ ⋙ postcomp a Y)
    (i : 𝟙 b ⟶ Y ≫ Y') (π : Y ≫ Y' ⟶ 𝟙 b) (h : i ≫ π = 𝟙 _) :
    retractIncl σ i ≫ retractProj σ π = 𝟙 _ := by
  refine NatTrans.ext (funext fun θ => ?_)
  let s : θ ≫ Y ⟶ X ≫ P.obj θ := σ.inv.app θ
  let t : X ≫ P.obj θ ⟶ θ ≫ Y := σ.hom.app θ
  have hst : s ≫ t = 𝟙 (θ ≫ Y) := σ.inv_hom_id_app θ
  change ((ρ_ θ).inv ≫ θ ◁ i ≫ (α_ θ Y Y').inv ≫ s ▷ Y') ≫
    t ▷ Y' ≫ (α_ θ Y Y').hom ≫ θ ◁ π ≫ (ρ_ θ).hom = 𝟙 _
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, hst]
  simp [← Bicategory.whiskerLeft_comp_assoc, h]

end CategoryTheory.Bicategory
