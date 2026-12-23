/-
The cell of an inverse associator in the Drinfeld centre.
-/
import Canon.Lemmas.Bicategory.InverseMate
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairCells
import Canon.Lemmas.TopologicalTheories.Fusion.CentreCellClosure
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.EndSquares

/-!
# Cells over an inverse 1-morphism

The cells over an inverse of a 1-morphism of the Drinfeld centre are the mates of the cells over
the 1-morphism. For the associator these are pasted from the mates of its seven cells.

## Main results

* `FurtherProofs.EmergentFermions.ThreeOne.cell_eq_mateSquare`: cells over an inverse are mates.
* `FurtherProofs.EmergentFermions.ThreeOne.core_cellMate`: the mate of a pasting of seven cells.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion

noncomputable section

namespace FurtherProofs.EmergentFermions.ThreeOne

section Plain

variable {Q : Type u} [Bicategory.{w, v} Q]

section

variable {a a' b b' : Q} {l₁ : a ⟶ a'} {r₁ : a' ⟶ a} {l₂ : b ⟶ b'} {r₂ : b' ⟶ b}

/-- The mate of a square changed along its lower side. -/
theorem mateSquare_whiskerLeft {X : a ⟶ b} {X' X'' : a' ⟶ b'} (η : 𝟙 b ≅ l₂ ≫ r₂)
    (ε : r₁ ≫ l₁ ≅ 𝟙 a') (e : X'' ≅ X') (n : l₁ ≫ X' ≅ X ≫ l₂) :
    mateSquare η ε (whiskerLeftIso l₁ e ≪≫ n) =
      mateSquare η ε n ≪≫ (whiskerRightIso e r₂).symm := by
  have h : SquareComm n (whiskerLeftIso l₁ e ≪≫ n) (Iso.refl X).hom e.symm.hom := by
    simp [SquareComm]
  refine (eq_conjSquare_of_squareComm (SquareComm.mateSquare η ε h)).trans (Iso.ext ?_)
  simp [conjSquare]

/-- The mate of a square changed along its upper side. -/
theorem mateSquare_whiskerRight {X Y : a ⟶ b} {X' : a' ⟶ b'} (η : 𝟙 b ≅ l₂ ≫ r₂)
    (ε : r₁ ≫ l₁ ≅ 𝟙 a') (e : X ≅ Y) (n : l₁ ≫ X' ≅ X ≫ l₂) :
    mateSquare η ε (n ≪≫ whiskerRightIso e l₂) =
      (whiskerLeftIso r₁ e).symm ≪≫ mateSquare η ε n := by
  have h : SquareComm n (n ≪≫ whiskerRightIso e l₂) e.hom (Iso.refl X').hom := by
    simp [SquareComm]
  refine (eq_conjSquare_of_squareComm (SquareComm.mateSquare η ε h)).trans (Iso.ext ?_)
  simp [conjSquare]

end

/-- The mate of a pasting of seven cells is the pasting of their mates. -/
theorem core_cellMate {x₁ x₂ x₃ x₄ x₅ y₁ y₂ y₃ y₄ y₅ z₁ z₂ z₃ z₄ z₅ w₁ w₂ w₃ w₄ w₅ : Q}
    {e₁ : x₁ ⟶ x₂} {e₁' : x₂ ⟶ x₁} {e₂ : x₂ ⟶ x₃} {e₃ : x₃ ⟶ x₄} {e₄ : x₁ ⟶ x₅} {e₅ : x₅ ⟶ x₄}
    {e₅' : x₄ ⟶ x₅} {R : x₄ ⟶ y₄} {R' : x₅ ⟶ y₅} {f₁ : y₁ ⟶ y₂} {f₂ : y₂ ⟶ y₃}
    {f₂' : y₃ ⟶ y₂} {f₃' : y₄ ⟶ y₃} {f₄' : y₅ ⟶ y₁} {f₅ : y₅ ⟶ y₄} {f₅' : y₄ ⟶ y₅}
    {G : y₃ ⟶ z₃} {G' : y₂ ⟶ z₂} {g₁' : z₂ ⟶ z₁} {g₂ : z₂ ⟶ z₃} {g₂' : z₃ ⟶ z₂}
    {g₃ : z₃ ⟶ z₄} {g₄ : z₁ ⟶ z₅} {g₄' : z₅ ⟶ z₁} {g₅' : z₄ ⟶ z₅} {H : z₅ ⟶ w₅}
    {H' : z₁ ⟶ w₁} {h₁ : w₁ ⟶ w₂} {h₂ : w₂ ⟶ w₃} {h₃ : w₃ ⟶ w₄} {h₃' : w₄ ⟶ w₃}
    {h₄ : w₁ ⟶ w₅} {h₄' : w₅ ⟶ w₁} {h₅ : w₅ ⟶ w₄} {T : x₃ ⟶ z₄} {F : y₁ ⟶ w₂}
    (s₁ : e₁ ≫ e₂ ≫ e₃ ≅ e₄ ≫ e₅) (s₂ : e₅ ≫ R ≅ R' ≫ f₅) (s₃ : f₅ ≫ f₃' ≅ f₄' ≫ f₁ ≫ f₂)
    (s₄ : f₂ ≫ G ≅ G' ≫ g₂) (s₅ : g₂ ≫ g₃ ≫ g₅' ≅ g₁' ≫ g₄) (s₆ : g₄ ≫ H ≅ H' ≫ h₄)
    (s₇ : h₄ ≫ h₅ ≅ h₁ ≫ h₂ ≫ h₃) (ε₁ : e₁' ≫ e₁ ≅ 𝟙 x₂) (η₂ : 𝟙 x₅ ≅ e₅ ≫ e₅')
    (ε₂ : e₅' ≫ e₅ ≅ 𝟙 x₄) (t₂ : leftZigzag η₂.hom ε₂.hom = (λ_ _).hom ≫ (ρ_ _).inv)
    (η₃ : 𝟙 y₅ ≅ f₅ ≫ f₅') (ε₃ : f₅' ≫ f₅ ≅ 𝟙 y₄)
    (t₃ : leftZigzag η₃.hom ε₃.hom = (λ_ _).hom ≫ (ρ_ _).inv) (η₄ : 𝟙 y₂ ≅ f₂ ≫ f₂')
    (ε₄ : f₂' ≫ f₂ ≅ 𝟙 y₃) (t₄ : leftZigzag η₄.hom ε₄.hom = (λ_ _).hom ≫ (ρ_ _).inv)
    (η₅ : 𝟙 z₂ ≅ g₂ ≫ g₂') (ε₅ : g₂' ≫ g₂ ≅ 𝟙 z₃)
    (t₅ : leftZigzag η₅.hom ε₅.hom = (λ_ _).hom ≫ (ρ_ _).inv) (η₆ : 𝟙 z₁ ≅ g₄ ≫ g₄')
    (ε₆ : g₄' ≫ g₄ ≅ 𝟙 z₅) (t₆ : leftZigzag η₆.hom ε₆.hom = (λ_ _).hom ≫ (ρ_ _).inv)
    (η₇ : 𝟙 w₁ ≅ h₄ ≫ h₄') (ε₇ : h₄' ≫ h₄ ≅ 𝟙 w₅)
    (t₇ : leftZigzag η₇.hom ε₇.hom = (λ_ _).hom ≫ (ρ_ _).inv) (η₈ : 𝟙 w₃ ≅ h₃ ≫ h₃')
    (t : T ≅ e₃ ≫ R ≫ f₃' ≫ G ≫ g₃) (φ : F ≅ f₁ ≫ G' ≫ g₁' ≫ H' ≫ h₁)
    {n : e₁ ≫ e₂ ≫ T ≫ g₅' ≫ H ≫ h₅ ≅ (e₄ ≫ R' ≫ f₄' ≫ F ≫ h₂) ≫ h₃}
    (hn : n = whiskerLeftIso _ (whiskerLeftIso e₂ (whiskerRightIso t _)) ≪⊗≫
      whiskerRightIso s₁ (R ≫ f₃' ≫ G ≫ g₃ ≫ g₅' ≫ H ≫ h₅) ≪⊗≫
      whiskerLeftIso e₄ (whiskerRightIso s₂ (f₃' ≫ G ≫ g₃ ≫ g₅' ≫ H ≫ h₅)) ≪⊗≫
      whiskerLeftIso (e₄ ≫ R') (whiskerRightIso s₃ (G ≫ g₃ ≫ g₅' ≫ H ≫ h₅)) ≪⊗≫
      whiskerLeftIso (e₄ ≫ R' ≫ f₄' ≫ f₁) (whiskerRightIso s₄ (g₃ ≫ g₅' ≫ H ≫ h₅)) ≪⊗≫
      whiskerLeftIso (e₄ ≫ R' ≫ f₄' ≫ f₁ ≫ G') (whiskerRightIso s₅ (H ≫ h₅)) ≪⊗≫
      whiskerLeftIso (e₄ ≫ R' ≫ f₄' ≫ f₁ ≫ G' ≫ g₁') (whiskerRightIso s₆ h₅) ≪⊗≫
      whiskerLeftIso (e₄ ≫ R' ≫ f₄' ≫ f₁ ≫ G' ≫ g₁' ≫ H') s₇ ≪⊗≫
      whiskerLeftIso (e₄ ≫ R' ≫ f₄') (whiskerRightIso φ.symm (h₂ ≫ h₃)) ≪⊗≫ Iso.refl _) :
    (mateSquare η₈ ε₁ n).inv = (Iso.refl (e₂ ≫ T ≫ g₅' ≫ H ≫ h₅)).hom ▷ h₃' ⊗≫
      (e₂ ◁ t.hom) ▷ (g₅' ≫ H ≫ h₅ ≫ h₃') ⊗≫
      (e₂ ≫ e₃ ≫ R ≫ f₃' ≫ G ≫ g₃ ≫ g₅' ≫ H) ◁
        (mateSquare η₈ ε₇ (s₇ ≪≫ (α_ _ _ _).symm)).inv ⊗≫
      (e₂ ≫ e₃ ≫ R ≫ f₃' ≫ G ≫ g₃ ≫ g₅') ◁ (mateSquare η₇ ε₆ s₆).inv ▷ (h₁ ≫ h₂) ⊗≫
      (e₂ ≫ e₃ ≫ R ≫ f₃' ≫ G) ◁ (mateSquare η₆ ε₅ s₅).inv ▷ (H' ≫ h₁ ≫ h₂) ⊗≫
      (e₂ ≫ e₃ ≫ R ≫ f₃') ◁ (mateSquare η₅ ε₄ s₄).inv ▷ (g₁' ≫ H' ≫ h₁ ≫ h₂) ⊗≫
      (e₂ ≫ e₃ ≫ R) ◁ (mateSquare η₄ ε₃ (s₃ ≪≫ (α_ _ _ _).symm)).inv ▷
        (G' ≫ g₁' ≫ H' ≫ h₁ ≫ h₂) ⊗≫
      (e₂ ≫ e₃) ◁ (mateSquare η₃ ε₂ s₂).inv ▷ (f₄' ≫ f₁ ≫ G' ≫ g₁' ≫ H' ≫ h₁ ≫ h₂) ⊗≫
      (mateSquare η₂ ε₁ s₁).inv ▷ (R' ≫ f₄' ≫ f₁ ≫ G' ≫ g₁' ≫ H' ≫ h₁ ≫ h₂) ⊗≫
      (e₁' ≫ e₄ ≫ R' ≫ f₄') ◁ φ.inv ▷ h₂ ⊗≫
      e₁' ◁ (Iso.refl (e₄ ≫ R' ≫ f₄' ≫ F ≫ h₂)).inv := by
  let e : e₄ ≫ R' ≫ (f₄' ≫ f₁) ≫ G' ≫ g₁' ≫ H' ≫ h₁ ≫ h₂ ≅ e₄ ≫ R' ≫ f₄' ≫ F ≫ h₂ :=
    Iso.refl _ ≪⊗≫ whiskerLeftIso (e₄ ≫ R' ≫ f₄') (whiskerRightIso φ.symm h₂) ≪⊗≫ Iso.refl _
  let e' : (e₂ ≫ e₃) ≫ R ≫ f₃' ≫ G ≫ (g₃ ≫ g₅') ≫ H ≫ h₅ ≅ e₂ ≫ T ≫ g₅' ≫ H ≫ h₅ :=
    Iso.refl _ ≪⊗≫ whiskerLeftIso e₂ (whiskerRightIso t.symm (g₅' ≫ H ≫ h₅)) ≪⊗≫ Iso.refl _
  have hN : SquareComm (pasteNat s₁ (pasteNat s₂ (pasteNat (s₃ ≪≫ (α_ _ _ _).symm)
      (pasteNat s₄ (pasteNat s₅ (pasteNat s₆ (s₇ ≪≫ (α_ _ _ _).symm))))))) n e.hom e'.hom := by
    unfold SquareComm
    rw [hn]
    simp only [pasteNat, e, e', bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom]
    calc
      _ = 𝟙 _ ⊗≫ (e₁ ≫ e₂) ◁ (t.inv ≫ t.hom) ▷ (g₅' ≫ H ≫ h₅) ⊗≫
        s₁.hom ▷ (R ≫ f₃' ≫ G ≫ g₃ ≫ g₅' ≫ H ≫ h₅) ⊗≫
      e₄ ◁ s₂.hom ▷ (f₃' ≫ G ≫ g₃ ≫ g₅' ≫ H ≫ h₅) ⊗≫
      (e₄ ≫ R') ◁ s₃.hom ▷ (G ≫ g₃ ≫ g₅' ≫ H ≫ h₅) ⊗≫
      (e₄ ≫ R' ≫ f₄' ≫ f₁) ◁ s₄.hom ▷ (g₃ ≫ g₅' ≫ H ≫ h₅) ⊗≫
      (e₄ ≫ R' ≫ f₄' ≫ f₁ ≫ G') ◁ s₅.hom ▷ (H ≫ h₅) ⊗≫
      (e₄ ≫ R' ≫ f₄' ≫ f₁ ≫ G' ≫ g₁') ◁ s₆.hom ▷ h₅ ⊗≫
      (e₄ ≫ R' ≫ f₄' ≫ f₁ ≫ G' ≫ g₁' ≫ H') ◁ s₇.hom ⊗≫
      (e₄ ≫ R' ≫ f₄') ◁ φ.inv ▷ (h₂ ≫ h₃) ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  have hM := eq_conjSquare_of_squareComm (SquareComm.mateSquare η₈ ε₁ hN)
  rw [← pasteNat_mateSquare η₂ ε₂ t₂, ← pasteNat_mateSquare η₃ ε₃ t₃,
    ← pasteNat_mateSquare η₄ ε₄ t₄, ← pasteNat_mateSquare η₅ ε₅ t₅,
    ← pasteNat_mateSquare η₆ ε₆ t₆, ← pasteNat_mateSquare η₇ ε₇ t₇] at hM
  rw [hM]
  generalize mateSquare η₂ ε₁ s₁ = m₁
  generalize mateSquare η₃ ε₂ s₂ = m₂
  generalize mateSquare η₄ ε₃ (s₃ ≪≫ (α_ _ _ _).symm) = m₃
  generalize mateSquare η₅ ε₄ s₄ = m₄
  generalize mateSquare η₆ ε₅ s₅ = m₅
  generalize mateSquare η₇ ε₆ s₆ = m₆
  generalize mateSquare η₈ ε₇ (s₇ ≪≫ (α_ _ _ _).symm) = m₇
  simp only [conjSquare, pasteNat, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv, e, e', bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, Iso.refl_inv]
  bicategory

end Plain

variable {C : Type u} [Bicategory.{w, v} C] {MC : MonoidalBicategory C}

/-- Cells over an inverse of a 1-morphism of the centre are mates of the cells over it. -/
theorem cell_eq_mateSquare {a a' : C} {h : BraidFamily MC.toTensorAssociator a}
    {h' : BraidFamily MC.toTensorAssociator a'} {f : a ⟶ a'} {g : a' ⟶ a} (adj : f ⊣ g)
    (η : 𝟙 a ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 a') (hη : adj.unit = η.hom) (hε : adj.counit = ε.hom)
    {γ : CellOver MC.toTensorAssociator h h' f} {γ' : CellOver MC.toTensorAssociator h' h g}
    (hc : CellCompatible (idCell h) (HigherFusion.compCell γ γ') η.hom) (x : C) :
    γ' x = mateSquare (MC.whiskerTensorLeft x η) (MC.whiskerTensorRight ε.symm x).symm (γ x) := by
  have tri := (MC.tensorAdjunction adj (Adjunction.id x)).right_triangle
  rw [tensorAdjunction_id_right_unit x adj η hη,
    tensorAdjunction_id_right_counit x adj ε.symm hε] at tri
  refine IsInverseSquare.symm_eq_mateSquare (η := MC.whiskerTensorRight η x)
    (n := (γ x).symm) (Z := (γ' x).symm) ?_ _ tri
  have h₀ := LegsComm.inv _ _ (legsComm_idCell h x)
  rw [← Iso.ext (tensorRightBy_mapId x a), ← Iso.ext (tensorLeftBy_mapId x a)] at h₀
  have h₁ := SquareComm.of_legsComm (h₀.comp (LegsComm.comp (hc x)
    ((legsComm_sqVPaste_compCell γ γ' x).inv (rightComp f g x).symm (leftComp x f g).symm)))
  rw [sqVPaste_symm] at h₁
  rw [whiskerTensorRight_eq, whiskerTensorLeft_eq]
  exact h₁

end FurtherProofs.EmergentFermions.ThreeOne

end
