/-
Identities beside the cells of a cocycle law.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.TriplePasting

/-!
# The cocycle law with identities beside it

The associativity axiom of a monoidal homomorphism has associators beside its cells. Where these are
identities, the axiom follows from the cocycle law for the cells alone.

* `FurtherProofs.EmergentFermions.core_tripleFrames`.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {P : Type u₁} [Bicategory.{w₁, v₁} P] {Q : Type u₂} [Bicategory.{w₂, v₂} Q]
  {G : P ⥤ᵖ Q} {s₀ s₁ s₂ s₃ : P} {o₁ o₂ o₃ o₄ : Q} {x₁ : s₀ ⟶ s₁} {x₂ : s₁ ⟶ s₂} {x₃ : s₂ ⟶ s₂}
  {y₁ : s₀ ⟶ s₃} {y₂ : s₃ ⟶ s₂} {p₁ : G.obj s₀ ⟶ o₁} {p₂ : o₁ ⟶ o₂} {R R' : o₂ ⟶ o₃}
  {u : G.obj s₁ ⟶ o₂} {c c' : G.obj s₂ ⟶ o₃} {k : o₁ ⟶ o₄} {a₁ : o₄ ⟶ o₃} {w : G.obj s₃ ⟶ o₄}
  {J : o₂ ⟶ o₂} {F₀ F₁ F₂ F₃ F₄ : o₃ ⟶ o₃}

/-- The image of a composite whose last factor is an identity. -/
theorem core_imageTriv (χ : x₃ ≅ 𝟙 s₂) :
    (G.map x₁ ≫ G.map x₂) ◁ (G.map₂Iso χ ≪≫ G.mapId s₂).inv ⊗≫ (G.mapComp₃ x₁ x₂ x₃).inv ≫
        G.map₂ (x₁ ◁ (x₂ ◁ χ.hom ≫ (ρ_ x₂).hom)) =
      𝟙 ((G.map x₁ ≫ G.map x₂) ≫ 𝟙 _) ⊗≫ (G.mapComp x₁ x₂).inv := by
  have h' := core_mapRhoBeside G x₁ x₂
  have h₀ : G.map₂ χ.inv ≫ G.map₂ χ.hom = 𝟙 _ := by rw [← G.map₂_comp, Iso.inv_hom_id, G.map₂_id]
  have h₂ : (G.mapComp x₂ x₃).inv ≫ G.map₂ (x₂ ◁ χ.hom) =
      G.map x₂ ◁ G.map₂ χ.hom ≫ (G.mapComp x₂ (𝟙 s₂)).inv := by
    simp [Pseudofunctor.map₂_whisker_left]
  have h₁ : (G.mapComp x₁ (x₂ ≫ x₃)).inv ≫ G.map₂ (x₁ ◁ (x₂ ◁ χ.hom ≫ (ρ_ x₂).hom)) =
      G.map x₁ ◁ G.map₂ (x₂ ◁ χ.hom) ≫ (G.mapComp x₁ (x₂ ≫ 𝟙 s₂)).inv ≫
        G.map₂ (x₁ ◁ (ρ_ x₂).hom) := by
    simp [Pseudofunctor.map₂_whisker_left]
  simp only [Pseudofunctor.mapComp₃, Iso.trans_inv, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_inv,
    Category.assoc]
  rw [h₁]
  calc
    _ = 𝟙 ((G.map x₁ ≫ G.map x₂) ≫ 𝟙 _) ⊗≫ (G.map x₁ ≫ G.map x₂) ◁ (G.mapId s₂).inv ⊗≫
          G.map x₁ ◁ G.map x₂ ◁ G.map₂ χ.inv ⊗≫
          G.map x₁ ◁ ((G.mapComp x₂ x₃).inv ≫ G.map₂ (x₂ ◁ χ.hom)) ⊗≫
          (G.mapComp x₁ (x₂ ≫ 𝟙 s₂)).inv ⊗≫ G.map₂ (x₁ ◁ (ρ_ x₂).hom) := by bicategory
    _ = 𝟙 ((G.map x₁ ≫ G.map x₂) ≫ 𝟙 _) ⊗≫ (G.map x₁ ≫ G.map x₂) ◁ (G.mapId s₂).inv ⊗≫
          G.map x₁ ◁ G.map x₂ ◁ (G.map₂ χ.inv ≫ G.map₂ χ.hom) ⊗≫
          G.map x₁ ◁ (G.mapComp x₂ (𝟙 s₂)).inv ⊗≫
          (G.mapComp x₁ (x₂ ≫ 𝟙 s₂)).inv ⊗≫ G.map₂ (x₁ ◁ (ρ_ x₂).hom) := by
      rw [h₂]; bicategory
    _ = 𝟙 ((G.map x₁ ≫ G.map x₂) ≫ 𝟙 _) ⊗≫
          (G.map x₁ ◁ (G.map x₂ ◁ (G.mapId s₂).inv ≫ (G.mapComp x₂ (𝟙 s₂)).inv) ≫
            (G.mapComp x₁ (x₂ ≫ 𝟙 s₂)).inv ≫ G.map₂ (x₁ ◁ (ρ_ x₂).hom)) := by
      rw [h₀]; bicategory
    _ = _ := by rw [h']; bicategory

/-- **The cocycle law with identities beside its cells.** -/
theorem core_tripleFrames (n₁ : R ≅ R') (Ω : p₁ ≫ p₂ ≅ G.map x₁ ≫ u) (Ω₂ : u ≫ R' ≅ G.map x₂ ≫ c)
    (n₂ : c ≅ c') (Ω₃ : x₁ ≫ x₂ ≅ y₁ ≫ y₂) (Ω₄ : p₂ ≫ R ≅ k ≫ a₁) (nI : p₁ ≫ k ≅ G.map y₁ ≫ w)
    (Ω₅ : w ≫ a₁ ≅ G.map y₂ ≫ c') (ψ : J ≅ 𝟙 o₂) (χ : x₃ ≅ 𝟙 s₂) (φ₀ : F₀ ≅ 𝟙 o₃) (φ₁ : F₁ ≅ 𝟙 o₃)
    (φ₂ : F₂ ≅ 𝟙 o₃) (φ₃ : F₃ ≅ 𝟙 o₃) (φ₄ : F₄ ≅ 𝟙 o₃) {P' : F₀ ≫ F₁ ≫ F₂ ⟶ F₃ ≫ F₄}
    (hP : Reads P' (readComp φ₀ (readComp φ₁ (φ₂ ≪≫ Iso.refl (𝟙 o₃)))) (readComp φ₃ φ₄)
      (OppEnd.cohThreeTwo o₃))
    (h : TripleCocycle n₁ Ω Ω₂ n₂ Ω₃ Ω₄ nI Ω₅) :
    𝟙 (p₁ ≫ p₂ ≫ R ≫ F₀ ≫ F₁ ≫ F₂) ⊗≫
        (p₁ ≫ p₂) ◁ (R ◁ φ₀.hom ≫ (ρ_ R).hom ≫ n₁.hom ≫ (λ_ R').inv ≫ ψ.inv ▷ R') ▷ (F₁ ≫ F₂) ⊗≫
        (whiskerLeftIso p₁ (whiskerLeftIso p₂ ψ ≪≫ ρ_ p₂) ≪≫ Ω).hom ▷ (R' ≫ F₁ ≫ F₂) ⊗≫
        G.map x₁ ◁ (whiskerLeftIso u (whiskerLeftIso R' φ₁ ≪≫ ρ_ R') ≪≫ Ω₂).hom ▷ F₂ ⊗≫
        (G.map x₁ ≫ G.map x₂) ◁ (c ◁ φ₂.hom ≫ (ρ_ c).hom ≫ n₂.hom ≫ (λ_ c').inv ≫
          (G.map₂Iso χ ≪≫ G.mapId s₂).inv ▷ c') ⊗≫
        ((G.mapComp₃ x₁ x₂ x₃).inv ≫
          G.map₂ (whiskerLeftIso x₁ (whiskerLeftIso x₂ χ ≪≫ ρ_ x₂) ≪≫ Ω₃).hom ≫
          (G.mapComp y₁ y₂).hom) ▷ c' ⊗≫ 𝟙 (G.map y₁ ≫ G.map y₂ ≫ c') =
      𝟙 (p₁ ≫ p₂ ≫ R ≫ F₀ ≫ F₁ ≫ F₂) ⊗≫ (p₁ ≫ p₂ ≫ R) ◁ P' ⊗≫
        p₁ ◁ (whiskerLeftIso p₂ (whiskerLeftIso R φ₃ ≪≫ ρ_ R) ≪≫ Ω₄).hom ▷ F₄ ⊗≫
        nI.hom ▷ (a₁ ≫ F₄) ⊗≫
        G.map y₁ ◁ (whiskerLeftIso w (whiskerLeftIso a₁ φ₄ ≪≫ ρ_ a₁) ≪≫ Ω₅).hom ⊗≫
        𝟙 (G.map y₁ ≫ G.map y₂ ≫ c') := by
  have hP' : P' = 𝟙 (F₀ ≫ F₁ ≫ F₂) ⊗≫ φ₀.hom ▷ (F₁ ≫ F₂) ⊗≫ φ₁.hom ▷ F₂ ⊗≫ φ₂.hom ⊗≫ φ₄.inv ⊗≫
      φ₃.inv ▷ F₄ ⊗≫ 𝟙 (F₃ ≫ F₄) := by
    rw [Iso.trans_refl] at hP
    unfold Reads at hP
    rw [← cancel_mono (readComp φ₃ φ₄).hom, hP]
    simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
    calc
      _ = 𝟙 (F₀ ≫ F₁ ≫ F₂) ⊗≫ φ₀.hom ▷ (F₁ ≫ F₂) ⊗≫ φ₁.hom ▷ F₂ ⊗≫ φ₂.hom ⊗≫
            𝟙 (𝟙 o₃ ≫ 𝟙 o₃) := by
        rw [OppEnd.cohThreeTwo]; bicategory
      _ = 𝟙 (F₀ ≫ F₁ ≫ F₂) ⊗≫ φ₀.hom ▷ (F₁ ≫ F₂) ⊗≫ φ₁.hom ▷ F₂ ⊗≫ φ₂.hom ⊗≫
            (φ₄.inv ≫ φ₄.hom) ⊗≫ 𝟙 (𝟙 o₃ ≫ 𝟙 o₃) := by
        rw [Iso.inv_hom_id]; bicategory
      _ = 𝟙 (F₀ ≫ F₁ ≫ F₂) ⊗≫ φ₀.hom ▷ (F₁ ≫ F₂) ⊗≫ φ₁.hom ▷ F₂ ⊗≫ φ₂.hom ⊗≫
            φ₄.inv ⊗≫ (φ₃.inv ≫ φ₃.hom) ▷ F₄ ⊗≫ 𝟙 o₃ ◁ φ₄.hom ⊗≫ 𝟙 (𝟙 o₃ ≫ 𝟙 o₃) := by
        rw [Iso.inv_hom_id φ₃]; bicategory
      _ = _ := by bicategory
  have hG := core_imageTriv (G := G) (x₁ := x₁) (x₂ := x₂) χ
  rw [hP']
  simp only [TripleCocycle, Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom] at h
  simp only [Iso.trans_hom, whiskerLeftIso_hom,
    G.map₂_comp (x₁ ◁ (x₂ ◁ χ.hom ≫ (ρ_ x₂).hom)) Ω₃.hom]
  generalize (G.map₂Iso χ ≪≫ G.mapId s₂).inv = μ at *
  let A := 𝟙 (p₁ ≫ p₂ ≫ R) ⊗≫ (p₁ ≫ p₂) ◁ n₁.hom ⊗≫ Ω.hom ▷ R' ⊗≫ 𝟙 (G.map x₁ ≫ u ≫ R')
  let A' := A ⊗≫ G.map x₁ ◁ Ω₂.hom ⊗≫ 𝟙 (G.map x₁ ≫ G.map x₂ ≫ c)
  let B := 𝟙 (p₁ ≫ p₂ ≫ R) ⊗≫ p₁ ◁ Ω₄.hom ⊗≫ nI.hom ▷ a₁ ⊗≫ 𝟙 (G.map y₁ ≫ w ≫ a₁)
  calc
    _ = 𝟙 (p₁ ≫ p₂ ≫ R ≫ F₀ ≫ F₁ ≫ F₂) ⊗≫ (p₁ ≫ p₂ ≫ R) ◁ φ₀.hom ▷ (F₁ ≫ F₂) ⊗≫
          (p₁ ≫ p₂) ◁ n₁.hom ▷ (F₁ ≫ F₂) ⊗≫ (p₁ ≫ p₂) ◁ (ψ.inv ≫ ψ.hom) ▷ (R' ≫ F₁ ≫ F₂) ⊗≫
          Ω.hom ▷ (R' ≫ F₁ ≫ F₂) ⊗≫ (G.map x₁ ≫ u ≫ R') ◁ φ₁.hom ▷ F₂ ⊗≫
          G.map x₁ ◁ Ω₂.hom ▷ F₂ ⊗≫ (G.map x₁ ≫ G.map x₂ ≫ c) ◁ φ₂.hom ⊗≫
          (G.map x₁ ≫ G.map x₂) ◁ n₂.hom ⊗≫
          ((G.map x₁ ≫ G.map x₂) ◁ μ ⊗≫
            (G.mapComp₃ x₁ x₂ x₃).inv ≫ G.map₂ (x₁ ◁ (x₂ ◁ χ.hom ≫ (ρ_ x₂).hom))) ▷ c' ⊗≫
          (G.map₂ Ω₃.hom ≫ (G.mapComp y₁ y₂).hom) ▷ c' ⊗≫ 𝟙 (G.map y₁ ≫ G.map y₂ ≫ c') := by
      bicategory
    _ = 𝟙 (p₁ ≫ p₂ ≫ R ≫ F₀ ≫ F₁ ≫ F₂) ⊗≫ (p₁ ≫ p₂ ≫ R) ◁ φ₀.hom ▷ (F₁ ≫ F₂) ⊗≫
          (A ▷ F₁ ≫ (G.map x₁ ≫ u ≫ R') ◁ φ₁.hom) ▷ F₂ ⊗≫
          G.map x₁ ◁ Ω₂.hom ▷ F₂ ⊗≫ (G.map x₁ ≫ G.map x₂ ≫ c) ◁ φ₂.hom ⊗≫
          (G.map x₁ ≫ G.map x₂) ◁ n₂.hom ⊗≫
          ((G.mapComp x₁ x₂).inv ≫ G.map₂ Ω₃.hom ≫ (G.mapComp y₁ y₂).hom) ▷ c' ⊗≫
          𝟙 (G.map y₁ ≫ G.map y₂ ≫ c') := by
      rw [hG, Iso.inv_hom_id]; simp only [A]; bicategory
    _ = 𝟙 (p₁ ≫ p₂ ≫ R ≫ F₀ ≫ F₁ ≫ F₂) ⊗≫ (p₁ ≫ p₂ ≫ R) ◁ φ₀.hom ▷ (F₁ ≫ F₂) ⊗≫
          (p₁ ≫ p₂ ≫ R) ◁ φ₁.hom ▷ F₂ ⊗≫
          (A' ▷ F₂ ≫ (G.map x₁ ≫ G.map x₂ ≫ c) ◁ φ₂.hom) ⊗≫
          (G.map x₁ ≫ G.map x₂) ◁ n₂.hom ⊗≫
          ((G.mapComp x₁ x₂).inv ≫ G.map₂ Ω₃.hom ≫ (G.mapComp y₁ y₂).hom) ▷ c' ⊗≫
          𝟙 (G.map y₁ ≫ G.map y₂ ≫ c') := by
      rw [← whisker_exchange]; simp only [A']; bicategory
    _ = 𝟙 (p₁ ≫ p₂ ≫ R ≫ F₀ ≫ F₁ ≫ F₂) ⊗≫ (p₁ ≫ p₂ ≫ R) ◁ φ₀.hom ▷ (F₁ ≫ F₂) ⊗≫
          (p₁ ≫ p₂ ≫ R) ◁ φ₁.hom ▷ F₂ ⊗≫ (p₁ ≫ p₂ ≫ R) ◁ φ₂.hom ⊗≫
          (𝟙 (p₁ ≫ p₂ ≫ R) ⊗≫ (p₁ ≫ p₂) ◁ n₁.hom ⊗≫ Ω.hom ▷ R' ⊗≫ G.map x₁ ◁ Ω₂.hom ⊗≫
            (G.map x₁ ≫ G.map x₂) ◁ n₂.hom ⊗≫
            ((G.mapComp x₁ x₂).inv ≫ G.map₂ Ω₃.hom ≫ (G.mapComp y₁ y₂).hom) ▷ c' ⊗≫
            𝟙 (G.map y₁ ≫ G.map y₂ ≫ c')) := by
      rw [← whisker_exchange]; simp only [A', A]; bicategory
    _ = 𝟙 (p₁ ≫ p₂ ≫ R ≫ F₀ ≫ F₁ ≫ F₂) ⊗≫ (p₁ ≫ p₂ ≫ R) ◁ φ₀.hom ▷ (F₁ ≫ F₂) ⊗≫
          (p₁ ≫ p₂ ≫ R) ◁ φ₁.hom ▷ F₂ ⊗≫ (p₁ ≫ p₂ ≫ R) ◁ φ₂.hom ⊗≫ B ⊗≫
          (G.map y₁ ≫ w ≫ a₁) ◁ (φ₄.inv ≫ φ₄.hom) ⊗≫ G.map y₁ ◁ Ω₅.hom ⊗≫
          𝟙 (G.map y₁ ≫ G.map y₂ ≫ c') := by
      rw [h, Iso.inv_hom_id]; simp only [B]; bicategory
    _ = 𝟙 (p₁ ≫ p₂ ≫ R ≫ F₀ ≫ F₁ ≫ F₂) ⊗≫ (p₁ ≫ p₂ ≫ R) ◁ φ₀.hom ▷ (F₁ ≫ F₂) ⊗≫
          (p₁ ≫ p₂ ≫ R) ◁ φ₁.hom ▷ F₂ ⊗≫ (p₁ ≫ p₂ ≫ R) ◁ φ₂.hom ⊗≫
          (B ▷ 𝟙 o₃ ≫ (G.map y₁ ≫ w ≫ a₁) ◁ φ₄.inv) ⊗≫ (G.map y₁ ≫ w ≫ a₁) ◁ φ₄.hom ⊗≫
          G.map y₁ ◁ Ω₅.hom ⊗≫ 𝟙 (G.map y₁ ≫ G.map y₂ ≫ c') := by
      bicategory
    _ = 𝟙 (p₁ ≫ p₂ ≫ R ≫ F₀ ≫ F₁ ≫ F₂) ⊗≫ (p₁ ≫ p₂ ≫ R) ◁ φ₀.hom ▷ (F₁ ≫ F₂) ⊗≫
          (p₁ ≫ p₂ ≫ R) ◁ φ₁.hom ▷ F₂ ⊗≫ (p₁ ≫ p₂ ≫ R) ◁ φ₂.hom ⊗≫
          (p₁ ≫ p₂ ≫ R) ◁ φ₄.inv ⊗≫ (p₁ ≫ p₂ ≫ R) ◁ (φ₃.inv ≫ φ₃.hom) ▷ F₄ ⊗≫ B ▷ F₄ ⊗≫
          (G.map y₁ ≫ w ≫ a₁) ◁ φ₄.hom ⊗≫ G.map y₁ ◁ Ω₅.hom ⊗≫
          𝟙 (G.map y₁ ≫ G.map y₂ ≫ c') := by
      rw [← whisker_exchange, Iso.inv_hom_id φ₃]; bicategory
    _ = _ := by
      simp only [B]; bicategory

end FurtherProofs.EmergentFermions

end
