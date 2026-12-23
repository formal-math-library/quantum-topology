/-
Pastings of cells for three 1-morphisms that pass each other.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ExchangeCocycle
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ExchangeComposite

/-!
# Pasting cells for three passages

Pasting lemmas for three 1-morphisms that pass each other while a fourth one moves them: a cell that
compares the two orders of three passages lies over its image; a composite of two transformations
passes the others one after the other; and both facts together compare four passages.

* `FurtherProofs.EmergentFermions.core_tripleMoved`: three passages moved by a fourth.
* `FurtherProofs.EmergentFermions.core_tripleTensor`: passing a composite.
* `FurtherProofs.EmergentFermions.TripleCocycle`: the comparison of four passages.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion

noncomputable section

namespace FurtherProofs.EmergentFermions

section Moved

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]
  {o₀ o₁ o₂ o₃ o₇ o₈ o₉ o₁₀ e₁ e₂ e₃ e₄ : Q}
  {p₁ : o₀ ⟶ o₁} {p₂ : o₁ ⟶ o₂} {R R' : o₂ ⟶ o₃} {v : o₀ ⟶ o₇} {u : o₇ ⟶ o₂} {g₇ : o₇ ⟶ e₃}
  {U : e₃ ⟶ o₃} {g₀ g₀' : o₀ ⟶ e₁} {V : e₁ ⟶ e₃} {P₁ : e₁ ⟶ e₂} {P₂ : e₂ ⟶ o₃} {g₁ : o₁ ⟶ e₂}
  {q : o₇ ⟶ o₈} {r₁ : o₈ ⟶ e₃} {s : o₀ ⟶ o₁₀} {h : o₁₀ ⟶ e₄} {y : e₄ ⟶ o₈} {z : e₄ ⟶ e₁}
  {k : o₁ ⟶ o₉} {w : o₁₀ ⟶ o₉} {l₁ : o₉ ⟶ e₂} {d : o₀ ⟶ e₄} {j : o₁₀ ⟶ e₁}

/-- Three transformations passed by a fourth in two orders. -/
theorem core_tripleMoved (n₁ : R ≅ R') (Ω : p₁ ≫ p₂ ≅ v ≫ u) (B₂ : u ≫ R' ≅ g₇ ≫ U)
    (B₁ : v ≫ g₇ ≅ g₀' ≫ V) (n₀ : g₀ ≅ g₀') (A₂ : p₂ ≫ R ≅ g₁ ≫ P₂) (A₁ : p₁ ≫ g₁ ≅ g₀ ≫ P₁)
    (Ω' : P₁ ≫ P₂ ≅ V ≫ U) (σ₇ : g₇ ≅ q ≫ r₁) (σ₁ : g₁ ≅ k ≫ l₁) (σ₀ : g₀ ≅ s ≫ j)
    (σ₀' : g₀' ≅ d ≫ z) (τ : d ≅ s ≫ h) (κ : j ≅ h ≫ z) (nI : p₁ ≫ k ≅ s ≫ w)
    (S₁ : w ≫ l₁ ≅ j ≫ P₁) (S₂ : v ≫ q ≅ d ≫ y) (ν : y ≫ r₁ ≅ z ≫ V)
    (hA : 𝟙 (p₁ ≫ p₂ ≫ R) ⊗≫ (p₁ ≫ p₂) ◁ n₁.hom ⊗≫ Ω.hom ▷ R' ⊗≫ v ◁ B₂.hom ⊗≫ B₁.hom ▷ U ⊗≫
        𝟙 (g₀' ≫ V ≫ U) =
      𝟙 (p₁ ≫ p₂ ≫ R) ⊗≫ p₁ ◁ A₂.hom ⊗≫ A₁.hom ▷ P₂ ⊗≫ g₀ ◁ Ω'.hom ⊗≫ n₀.hom ▷ (V ≫ U) ⊗≫
        𝟙 (g₀' ≫ V ≫ U))
    (hA₁ : p₁ ◁ σ₁.hom ⊗≫ nI.hom ▷ l₁ ⊗≫ s ◁ S₁.hom ⊗≫ 𝟙 (s ≫ j ≫ P₁) =
      A₁.hom ⊗≫ σ₀.hom ▷ P₁ ⊗≫ 𝟙 (s ≫ j ≫ P₁))
    (hB₁ : v ◁ σ₇.hom ⊗≫ S₂.hom ▷ r₁ ⊗≫ d ◁ ν.hom ⊗≫ 𝟙 (d ≫ z ≫ V) =
      B₁.hom ⊗≫ σ₀'.hom ▷ V ⊗≫ 𝟙 (d ≫ z ≫ V))
    (hB : n₀.hom ≫ σ₀'.hom ≫ τ.hom ▷ z ≫ (α_ _ _ _).hom = σ₀.hom ≫ s ◁ κ.hom) :
    𝟙 (p₁ ≫ p₂ ≫ R) ⊗≫ (p₁ ≫ p₂) ◁ n₁.hom ⊗≫ Ω.hom ▷ R' ⊗≫ v ◁ B₂.hom ⊗≫ v ◁ σ₇.hom ▷ U ⊗≫
        S₂.hom ▷ (r₁ ≫ U) ⊗≫ τ.hom ▷ (y ≫ r₁ ≫ U) ⊗≫ 𝟙 (s ≫ h ≫ y ≫ r₁ ≫ U) =
      𝟙 (p₁ ≫ p₂ ≫ R) ⊗≫ p₁ ◁ A₂.hom ⊗≫ p₁ ◁ σ₁.hom ▷ P₂ ⊗≫ nI.hom ▷ (l₁ ≫ P₂) ⊗≫
        s ◁ (𝟙 (w ≫ l₁ ≫ P₂) ⊗≫ S₁.hom ▷ P₂ ⊗≫ j ◁ Ω'.hom ⊗≫ κ.hom ▷ (V ≫ U) ⊗≫
          h ◁ ν.inv ▷ U ⊗≫ 𝟙 (h ≫ y ≫ r₁ ≫ U)) ⊗≫ 𝟙 (s ≫ h ≫ y ≫ r₁ ≫ U) := by
  calc
    _ = 𝟙 (p₁ ≫ p₂ ≫ R) ⊗≫ (p₁ ≫ p₂) ◁ n₁.hom ⊗≫ Ω.hom ▷ R' ⊗≫ v ◁ B₂.hom ⊗≫
          v ◁ σ₇.hom ▷ U ⊗≫ S₂.hom ▷ (r₁ ≫ U) ⊗≫ τ.hom ▷ (y ≫ r₁ ≫ U) ⊗≫
          (s ≫ h) ◁ (ν.hom ≫ ν.inv) ▷ U ⊗≫ 𝟙 (s ≫ h ≫ y ≫ r₁ ≫ U) := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 (p₁ ≫ p₂ ≫ R) ⊗≫ (p₁ ≫ p₂) ◁ n₁.hom ⊗≫ Ω.hom ▷ R' ⊗≫ v ◁ B₂.hom ⊗≫
          v ◁ σ₇.hom ▷ U ⊗≫ S₂.hom ▷ (r₁ ≫ U) ⊗≫ (τ.hom ▷ (y ≫ r₁) ≫ (s ≫ h) ◁ ν.hom) ▷ U ⊗≫
          (s ≫ h) ◁ ν.inv ▷ U ⊗≫ 𝟙 (s ≫ h ≫ y ≫ r₁ ≫ U) := by
      bicategory
    _ = 𝟙 (p₁ ≫ p₂ ≫ R) ⊗≫ (p₁ ≫ p₂) ◁ n₁.hom ⊗≫ Ω.hom ▷ R' ⊗≫ v ◁ B₂.hom ⊗≫
          (v ◁ σ₇.hom ⊗≫ S₂.hom ▷ r₁ ⊗≫ d ◁ ν.hom ⊗≫ 𝟙 (d ≫ z ≫ V)) ▷ U ⊗≫ τ.hom ▷ (z ≫ V ≫ U) ⊗≫
          (s ≫ h) ◁ ν.inv ▷ U ⊗≫ 𝟙 (s ≫ h ≫ y ≫ r₁ ≫ U) := by
      rw [← whisker_exchange]; bicategory
    _ = (𝟙 (p₁ ≫ p₂ ≫ R) ⊗≫ (p₁ ≫ p₂) ◁ n₁.hom ⊗≫ Ω.hom ▷ R' ⊗≫ v ◁ B₂.hom ⊗≫ B₁.hom ▷ U ⊗≫
          𝟙 (g₀' ≫ V ≫ U)) ⊗≫ σ₀'.hom ▷ (V ≫ U) ⊗≫ τ.hom ▷ (z ≫ V ≫ U) ⊗≫
          (s ≫ h) ◁ ν.inv ▷ U ⊗≫ 𝟙 (s ≫ h ≫ y ≫ r₁ ≫ U) := by
      rw [hB₁]; bicategory
    _ = 𝟙 (p₁ ≫ p₂ ≫ R) ⊗≫ p₁ ◁ A₂.hom ⊗≫ A₁.hom ▷ P₂ ⊗≫ g₀ ◁ Ω'.hom ⊗≫
          (n₀.hom ≫ σ₀'.hom ≫ τ.hom ▷ z ≫ (α_ _ _ _).hom) ▷ (V ≫ U) ⊗≫
          (s ≫ h) ◁ ν.inv ▷ U ⊗≫ 𝟙 (s ≫ h ≫ y ≫ r₁ ≫ U) := by
      rw [hA]; bicategory
    _ = 𝟙 (p₁ ≫ p₂ ≫ R) ⊗≫ p₁ ◁ A₂.hom ⊗≫ A₁.hom ▷ P₂ ⊗≫
          (g₀ ◁ Ω'.hom ≫ σ₀.hom ▷ (V ≫ U)) ⊗≫ s ◁ κ.hom ▷ (V ≫ U) ⊗≫
          (s ≫ h) ◁ ν.inv ▷ U ⊗≫ 𝟙 (s ≫ h ≫ y ≫ r₁ ≫ U) := by
      rw [hB]; bicategory
    _ = 𝟙 (p₁ ≫ p₂ ≫ R) ⊗≫ p₁ ◁ A₂.hom ⊗≫ (A₁.hom ⊗≫ σ₀.hom ▷ P₁ ⊗≫ 𝟙 (s ≫ j ≫ P₁)) ▷ P₂ ⊗≫
          (s ≫ j) ◁ Ω'.hom ⊗≫ s ◁ κ.hom ▷ (V ≫ U) ⊗≫
          (s ≫ h) ◁ ν.inv ▷ U ⊗≫ 𝟙 (s ≫ h ≫ y ≫ r₁ ≫ U) := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [← hA₁]; bicategory

end Moved

section Over

variable {P : Type u₁} [Bicategory.{w₁, v₁} P] {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- The image of an inverse unitor. -/
theorem core_mapLambda (F : P ⥤ᵖ Q) {a b : P} (f : a ⟶ b) :
    (F.mapId a).inv ▷ F.map f ≫ (F.mapComp (𝟙 a) f).inv = (λ_ _).hom ≫ F.map₂ (λ_ f).inv := by
  rw [← cancel_mono (F.map₂ (λ_ f).hom), Category.assoc, Category.assoc, ← F.map₂_comp,
    Iso.inv_hom_id, F.map₂_id, Category.comp_id, Pseudofunctor.map₂_left_unitor]
  simp

/-- The image of an inverse unitor. -/
theorem core_mapRho (F : P ⥤ᵖ Q) {a b : P} (f : a ⟶ b) :
    F.map f ◁ (F.mapId b).inv ≫ (F.mapComp f (𝟙 b)).inv = (ρ_ _).hom ≫ F.map₂ (ρ_ f).inv := by
  rw [← cancel_mono (F.map₂ (ρ_ f).hom), Category.assoc, Category.assoc, ← F.map₂_comp,
    Iso.inv_hom_id, F.map₂_id, Category.comp_id, Pseudofunctor.map₂_right_unitor]
  simp

/-- The image of a right unitor beside a 1-morphism. -/
theorem core_mapRhoBeside (F : P ⥤ᵖ Q) {a b c : P} (f : a ⟶ b) (g : b ⟶ c) :
    F.map f ◁ (F.map g ◁ (F.mapId c).inv ≫ (F.mapComp g (𝟙 c)).inv) ≫
        (F.mapComp f (g ≫ 𝟙 c)).inv ≫ F.map₂ (f ◁ (ρ_ g).hom) =
      F.map f ◁ (ρ_ _).hom ≫ (F.mapComp f g).inv := by
  rw [core_mapRho, Pseudofunctor.map₂_whisker_left, Iso.inv_hom_id_assoc,
    Bicategory.whiskerLeft_comp, Category.assoc,
    ← Bicategory.whiskerLeft_comp_assoc (F.map f) (F.map₂ _), ← F.map₂_comp, Iso.inv_hom_id,
    F.map₂_id, Bicategory.whiskerLeft_id, Category.id_comp]

variable {F : P ⥤ᵖ Q} {o₀ o₁ o₂ o₇ : Q} {x₀ x₁ x₂ x₇ : P} {p₁ : o₀ ⟶ o₁} {p₂ : o₁ ⟶ o₂}
  {v : o₀ ⟶ o₇} {u : o₇ ⟶ o₂} {p₁' : x₀ ⟶ x₁} {p₂' : x₁ ⟶ x₂} {v' : x₀ ⟶ x₇} {u' : x₇ ⟶ x₂}
  {g₀ g₀' : o₀ ⟶ F.obj x₀} {g₁ : o₁ ⟶ F.obj x₁} {R R' : o₂ ⟶ F.obj x₂} {g₇ : o₇ ⟶ F.obj x₇}

/-- Squares over a cell with units, written out. -/
theorem core_tripleOver (K₁ : p₁ ≫ g₁ ≅ g₀ ≫ F.map p₁') (K₂ : p₂ ≫ R ≅ g₁ ≫ F.map p₂')
    (K₃ : 𝟙 o₂ ≫ R' ≅ R ≫ F.map (𝟙 x₂)) (L₀ : 𝟙 o₀ ≫ g₀' ≅ g₀ ≫ F.map (𝟙 x₀))
    (L₁ : v ≫ g₇ ≅ g₀' ≫ F.map v') (L₂ : u ≫ R' ≅ g₇ ≫ F.map u') (Ω : p₁ ≫ p₂ ≅ v ≫ u)
    (Ω' : p₁' ≫ p₂' ≅ v' ≫ u')
    (h : F.OverCell (F.compOver K₁ (F.compOver K₂ K₃)) (F.compOver L₀ (F.compOver L₁ L₂))
      (p₁ ◁ (ρ_ p₂).hom ≫ Ω.hom ≫ (λ_ _).inv) (p₁' ◁ (ρ_ p₂').hom ≫ Ω'.hom ≫ (λ_ _).inv)) :
    𝟙 (p₁ ≫ p₂ ≫ R) ⊗≫ (p₁ ≫ p₂) ◁ (overId F K₃).symm.hom ⊗≫ Ω.hom ▷ R' ⊗≫ v ◁ L₂.hom ⊗≫
        L₁.hom ▷ F.map u' ⊗≫ 𝟙 (g₀' ≫ F.map v' ≫ F.map u') =
      𝟙 (p₁ ≫ p₂ ≫ R) ⊗≫ p₁ ◁ K₂.hom ⊗≫ K₁.hom ▷ F.map p₂' ⊗≫
        g₀ ◁ (F.mapSquare Ω').hom ⊗≫
        (overId F L₀).symm.hom ▷ (F.map v' ≫ F.map u') ⊗≫ 𝟙 (g₀' ≫ F.map v' ≫ F.map u') := by
  generalize hk : overId F K₃ = k₃
  generalize hl : overId F L₀ = l₀
  have hK₃ : K₃.hom = (λ_ R').hom ≫ k₃.hom ≫ (ρ_ R).inv ≫ R ◁ (F.mapId x₂).inv := by
    subst hk; simp [overId]
  have hL₀ : L₀.hom = (λ_ g₀').hom ≫ l₀.hom ≫ (ρ_ g₀).inv ≫ g₀ ◁ (F.mapId x₀).inv := by
    subst hl; simp [overId]
  unfold Pseudofunctor.OverCell LegsComm at h
  simp only [Pseudofunctor.compOver, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, hK₃, hL₀, F.map₂_comp] at h
  have e₁ : 𝟙 ((p₁ ≫ p₂) ≫ R') ⊗≫ Ω.hom ▷ R' ⊗≫ v ◁ L₂.hom ⊗≫ L₁.hom ▷ F.map u' ⊗≫
        g₀' ◁ (F.mapComp v' u').inv ⊗≫ l₀.hom ▷ F.map (v' ≫ u') ⊗≫
        g₀ ◁ ((F.mapId x₀).inv ▷ F.map (v' ≫ u') ≫ (F.mapComp (𝟙 x₀) (v' ≫ u')).inv) =
      𝟙 ((p₁ ≫ p₂) ≫ R') ⊗≫ (p₁ ≫ p₂) ◁ k₃.hom ⊗≫ p₁ ◁ K₂.hom ⊗≫ K₁.hom ▷ F.map p₂' ⊗≫
        g₀ ◁ (F.map p₁' ◁ (F.map p₂' ◁ (F.mapId x₂).inv ≫ (F.mapComp p₂' (𝟙 x₂)).inv) ≫
          (F.mapComp p₁' (p₂' ≫ 𝟙 x₂)).inv ≫ F.map₂ (p₁' ◁ (ρ_ p₂').hom)) ⊗≫
        g₀ ◁ F.map₂ Ω'.hom ⊗≫ g₀ ◁ F.map₂ (λ_ (v' ≫ u')).inv := by
    calc
      _ = 𝟙 ((p₁ ≫ p₂) ≫ R') ⊗≫ ((p₁ ◁ (ρ_ p₂).hom ≫ Ω.hom ≫ (λ_ (v ≫ u)).inv) ▷ R' ≫
            ((α_ (𝟙 o₀) (v ≫ u) R').hom ≫ 𝟙 o₀ ◁ (((α_ v u R').hom ≫ v ◁ L₂.hom ≫
              (α_ v g₇ (F.map u')).inv ≫ L₁.hom ▷ F.map u' ≫ (α_ g₀' (F.map v') (F.map u')).hom) ≫
                g₀' ◁ (F.mapComp v' u').inv) ≫ (α_ (𝟙 o₀) g₀' (F.map (v' ≫ u'))).inv ≫
              ((λ_ g₀').hom ≫ l₀.hom ≫ (ρ_ g₀).inv ≫ g₀ ◁ (F.mapId x₀).inv) ▷ F.map (v' ≫ u') ≫
                (α_ g₀ (F.map (𝟙 x₀)) (F.map (v' ≫ u'))).hom) ≫
          g₀ ◁ (F.mapComp (𝟙 x₀) (v' ≫ u')).inv) := by bicategory
      _ = 𝟙 ((p₁ ≫ p₂) ≫ R') ⊗≫ (p₁ ≫ p₂) ◁ k₃.hom ⊗≫
            p₁ ◁ ((p₂ ≫ R) ◁ (F.mapId x₂).inv ≫ K₂.hom ▷ F.map (𝟙 x₂)) ⊗≫
            p₁ ◁ g₁ ◁ (F.mapComp p₂' (𝟙 x₂)).inv ⊗≫ K₁.hom ▷ F.map (p₂' ≫ 𝟙 x₂) ⊗≫
            g₀ ◁ (F.mapComp p₁' (p₂' ≫ 𝟙 x₂)).inv ⊗≫ g₀ ◁ F.map₂ (p₁' ◁ (ρ_ p₂').hom) ⊗≫
            g₀ ◁ F.map₂ Ω'.hom ⊗≫ g₀ ◁ F.map₂ (λ_ (v' ≫ u')).inv := by
        rw [h]; bicategory
      _ = 𝟙 ((p₁ ≫ p₂) ≫ R') ⊗≫ (p₁ ≫ p₂) ◁ k₃.hom ⊗≫ p₁ ◁ K₂.hom ⊗≫
            ((p₁ ≫ g₁) ◁ (F.map p₂' ◁ (F.mapId x₂).inv ≫ (F.mapComp p₂' (𝟙 x₂)).inv) ≫
              K₁.hom ▷ F.map (p₂' ≫ 𝟙 x₂)) ⊗≫
            g₀ ◁ (F.mapComp p₁' (p₂' ≫ 𝟙 x₂)).inv ⊗≫ g₀ ◁ F.map₂ (p₁' ◁ (ρ_ p₂').hom) ⊗≫
            g₀ ◁ F.map₂ Ω'.hom ⊗≫ g₀ ◁ F.map₂ (λ_ (v' ≫ u')).inv := by
        rw [whisker_exchange]; bicategory
      _ = _ := by
        rw [whisker_exchange]; bicategory
  rw [core_mapLambda, core_mapRhoBeside] at e₁
  have e₂ : 𝟙 ((p₁ ≫ p₂) ≫ R') ⊗≫ Ω.hom ▷ R' ⊗≫ v ◁ L₂.hom ⊗≫ L₁.hom ▷ F.map u' ⊗≫
        l₀.hom ▷ (F.map v' ≫ F.map u') ⊗≫ 𝟙 (g₀ ≫ F.map v' ≫ F.map u') =
      𝟙 ((p₁ ≫ p₂) ≫ R') ⊗≫ (p₁ ≫ p₂) ◁ k₃.hom ⊗≫ p₁ ◁ K₂.hom ⊗≫ K₁.hom ▷ F.map p₂' ⊗≫
        g₀ ◁ ((F.mapComp p₁' p₂').inv ≫ F.map₂ Ω'.hom ≫ (F.mapComp v' u').hom) ⊗≫
        𝟙 (g₀ ≫ F.map v' ≫ F.map u') := by
    have hl : F.map₂ (λ_ (v' ≫ u')).inv ≫ F.map₂ (λ_ (v' ≫ u')).hom = 𝟙 _ := by
      rw [← F.map₂_comp, Iso.inv_hom_id, F.map₂_id]
    calc
      _ = 𝟙 ((p₁ ≫ p₂) ≫ R') ⊗≫ Ω.hom ▷ R' ⊗≫ v ◁ L₂.hom ⊗≫ L₁.hom ▷ F.map u' ⊗≫
            g₀' ◁ ((F.mapComp v' u').inv ≫ (F.mapComp v' u').hom) ⊗≫
            l₀.hom ▷ (F.map v' ≫ F.map u') ⊗≫ 𝟙 (g₀ ≫ F.map v' ≫ F.map u') := by
        rw [Iso.inv_hom_id]; bicategory
      _ = 𝟙 ((p₁ ≫ p₂) ≫ R') ⊗≫ Ω.hom ▷ R' ⊗≫ v ◁ L₂.hom ⊗≫ L₁.hom ▷ F.map u' ⊗≫
            g₀' ◁ (F.mapComp v' u').inv ⊗≫
            (g₀' ◁ (F.mapComp v' u').hom ≫ l₀.hom ▷ (F.map v' ≫ F.map u')) ⊗≫
            𝟙 (g₀ ≫ F.map v' ≫ F.map u') := by
        bicategory
      _ = 𝟙 ((p₁ ≫ p₂) ≫ R') ⊗≫ Ω.hom ▷ R' ⊗≫ v ◁ L₂.hom ⊗≫ L₁.hom ▷ F.map u' ⊗≫
            g₀' ◁ (F.mapComp v' u').inv ⊗≫ l₀.hom ▷ F.map (v' ≫ u') ⊗≫
            g₀ ◁ (F.map₂ (λ_ (v' ≫ u')).inv ≫ F.map₂ (λ_ (v' ≫ u')).hom) ⊗≫
            g₀ ◁ (F.mapComp v' u').hom := by
        rw [whisker_exchange, hl]; bicategory
      _ = (𝟙 ((p₁ ≫ p₂) ≫ R') ⊗≫ Ω.hom ▷ R' ⊗≫ v ◁ L₂.hom ⊗≫ L₁.hom ▷ F.map u' ⊗≫
            g₀' ◁ (F.mapComp v' u').inv ⊗≫ l₀.hom ▷ F.map (v' ≫ u') ⊗≫
            g₀ ◁ ((λ_ (F.map (v' ≫ u'))).hom ≫ F.map₂ (λ_ (v' ≫ u')).inv)) ⊗≫
            g₀ ◁ F.map₂ (λ_ (v' ≫ u')).hom ⊗≫ g₀ ◁ (F.mapComp v' u').hom := by
        bicategory
      _ = 𝟙 ((p₁ ≫ p₂) ≫ R') ⊗≫ (p₁ ≫ p₂) ◁ k₃.hom ⊗≫ p₁ ◁ K₂.hom ⊗≫ K₁.hom ▷ F.map p₂' ⊗≫
            g₀ ◁ ((F.mapComp p₁' p₂').inv ≫ F.map₂ Ω'.hom ≫
              (F.map₂ (λ_ (v' ≫ u')).inv ≫ F.map₂ (λ_ (v' ≫ u')).hom) ≫
              (F.mapComp v' u').hom) := by
        rw [e₁]; bicategory
      _ = _ := by
        rw [hl]; bicategory
  simp only [Pseudofunctor.mapSquare, Iso.symm_hom, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom]
  calc
    _ = 𝟙 (p₁ ≫ p₂ ≫ R) ⊗≫ (p₁ ≫ p₂) ◁ k₃.inv ⊗≫ Ω.hom ▷ R' ⊗≫ v ◁ L₂.hom ⊗≫
          L₁.hom ▷ F.map u' ⊗≫ (l₀.hom ≫ l₀.inv) ▷ (F.map v' ≫ F.map u') ⊗≫
          𝟙 (g₀' ≫ F.map v' ≫ F.map u') := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 (p₁ ≫ p₂ ≫ R) ⊗≫ (p₁ ≫ p₂) ◁ k₃.inv ⊗≫ (𝟙 ((p₁ ≫ p₂) ≫ R') ⊗≫ Ω.hom ▷ R' ⊗≫
          v ◁ L₂.hom ⊗≫ L₁.hom ▷ F.map u' ⊗≫ l₀.hom ▷ (F.map v' ≫ F.map u') ⊗≫
          𝟙 (g₀ ≫ F.map v' ≫ F.map u')) ⊗≫ l₀.inv ▷ (F.map v' ≫ F.map u') ⊗≫
          𝟙 (g₀' ≫ F.map v' ≫ F.map u') := by
      bicategory
    _ = 𝟙 (p₁ ≫ p₂ ≫ R) ⊗≫ (p₁ ≫ p₂) ◁ (k₃.inv ≫ k₃.hom) ⊗≫ p₁ ◁ K₂.hom ⊗≫
          K₁.hom ▷ F.map p₂' ⊗≫
          g₀ ◁ ((F.mapComp p₁' p₂').inv ≫ F.map₂ Ω'.hom ≫ (F.mapComp v' u').hom) ⊗≫
          l₀.inv ▷ (F.map v' ≫ F.map u') ⊗≫ 𝟙 (g₀' ≫ F.map v' ≫ F.map u') := by
      rw [e₂]; bicategory
    _ = _ := by
      rw [Iso.inv_hom_id]; bicategory

end Over

section Tensor

variable {P : Type u₁} [Bicategory.{w₁, v₁} P] {Q : Type u₂} [Bicategory.{w₂, v₂} Q]
  {F : P ⥤ᵖ Q} {q₀ q₁ q₂ q₃ : Q} {n₀ n₁ n₂ n₃ n₄ : P} {w : q₀ ⟶ q₁} {a₁ : q₁ ⟶ F.obj n₂}
  {l₁ : q₁ ⟶ F.obj n₁} {w' : n₀ ⟶ n₁} {t₁ : n₁ ⟶ n₂} {j : q₀ ⟶ F.obj n₀} {a₂ : q₀ ⟶ F.obj n₃}
  {t₂ : n₀ ⟶ n₃} {z' : n₃ ⟶ n₂} {h' : n₀ ⟶ n₄} {g' : n₄ ⟶ n₃} {h : q₀ ⟶ q₂} {z : q₂ ⟶ F.obj n₀}
  {k₁ : q₂ ⟶ q₃} {r₁ : q₃ ⟶ F.obj n₄} {u' : n₄ ⟶ n₂} {b l : q₀ ⟶ q₃} {e : q₃ ⟶ F.obj n₃}
  {c' : q₃ ⟶ F.obj n₂}

/-- The image of a cell whose first factor is split and whose last factors are merged. -/
theorem core_mapSquareSplit (S' : w' ≫ t₁ ≅ t₂ ≫ z') (y : t₂ ≅ h' ≫ g') (ρ : u' ≅ g' ≫ z') :
    (F.mapSquare (S' ≪≫ whiskerRightIso y _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso h' ρ.symm)).hom =
      (F.mapSquare S').hom ≫ (F.map₂ y.hom ≫ (F.mapComp h' g').hom) ▷ F.map z' ≫ (α_ _ _ _).hom ≫
        F.map h' ◁ ((F.mapComp g' z').inv ≫ F.map₂ ρ.inv) := by
  simp only [Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, F.map₂_comp, whiskerRightIso_hom, whiskerLeftIso_hom]
  rw [Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_associator]
  simp

/-- Passing a composite of two transformations. -/
theorem core_tripleTensor (S₁ : w ≫ l₁ ≅ j ≫ F.map w') (S' : w' ≫ t₁ ≅ t₂ ≫ z')
    (y : t₂ ≅ h' ≫ g') (κ : j ≅ h ≫ z) (ν : k₁ ≫ r₁ ≅ z ≫ F.map h') (ρ : u' ≅ g' ≫ z')
    (Sq : w ≫ a₁ ≅ a₂ ≫ F.map z') (Sp : a₂ ≅ b ≫ e) (ρ₁ : b ≅ l) (κ' : h ≫ k₁ ≅ l)
    (ρ₃ : e ≅ r₁ ≫ F.map g') (ρ₂ : c' ≅ e ≫ F.map z') (ρ₆ : a₁ ≅ l₁ ≫ F.map t₁)
    (ρ₇ : a₂ ≅ j ≫ F.map t₂)
    (hT : SquareComm Sq (CategoryTheory.Bicategory.pasteNat S₁ (F.mapSquare S')) ρ₇.hom ρ₆.hom)
    (hS : Sp ≪≫ readComp ρ₁ ρ₃ = ρ₇ ≪≫ splitComposite y κ ν κ') :
    𝟙 (w ≫ l₁ ≫ F.map t₁) ⊗≫ w ◁ ρ₆.inv ⊗≫
        (Sq ≪≫ whiskerRightIso Sp _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso b ρ₂.symm).hom ⊗≫
        (ρ₁ ≪≫ κ'.symm).hom ▷ c' ⊗≫ (h ≫ k₁) ◁ (ρ₂ ≪≫ whiskerRightIso ρ₃ _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso r₁ ((F.mapComp g' z').symm ≪≫ F.map₂Iso ρ.symm)).hom ⊗≫
        𝟙 (h ≫ k₁ ≫ r₁ ≫ F.map u') =
      𝟙 (w ≫ l₁ ≫ F.map t₁) ⊗≫ S₁.hom ▷ F.map t₁ ⊗≫
        j ◁ (F.mapSquare (S' ≪≫ whiskerRightIso y _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso h' ρ.symm)).hom ⊗≫ κ.hom ▷ (F.map h' ≫ F.map u') ⊗≫
        h ◁ ν.inv ▷ F.map u' ⊗≫ 𝟙 (h ≫ k₁ ≫ r₁ ≫ F.map u') := by
  have hS' := congrArg Iso.hom hS
  unfold SquareComm at hT
  simp only [readComp, splitComposite, CategoryTheory.Bicategory.pasteNat, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom] at hS' hT
  rw [core_mapSquareSplit]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom]
  generalize (F.mapSquare S').hom = σ at *
  calc
    _ = 𝟙 (w ≫ l₁ ≫ F.map t₁) ⊗≫ w ◁ ρ₆.inv ⊗≫ Sq.hom ⊗≫ Sp.hom ▷ F.map z' ⊗≫
          ρ₁.hom ▷ (e ≫ F.map z') ⊗≫ l ◁ ρ₃.hom ▷ F.map z' ⊗≫
          κ'.inv ▷ (r₁ ≫ F.map g' ≫ F.map z') ⊗≫
          (h ≫ k₁ ≫ r₁) ◁ ((F.mapComp g' z').inv ≫ F.map₂ ρ.inv) ⊗≫
          𝟙 (h ≫ k₁ ≫ r₁ ≫ F.map u') := by
      calc
        _ = 𝟙 (w ≫ l₁ ≫ F.map t₁) ⊗≫ w ◁ ρ₆.inv ⊗≫ Sq.hom ⊗≫ Sp.hom ▷ F.map z' ⊗≫
              (b ◁ ρ₂.inv ≫ (ρ₁.hom ≫ κ'.inv) ▷ c') ⊗≫ (h ≫ k₁) ◁ ρ₂.hom ⊗≫
              (h ≫ k₁) ◁ ρ₃.hom ▷ F.map z' ⊗≫
              (h ≫ k₁ ≫ r₁) ◁ ((F.mapComp g' z').inv ≫ F.map₂ ρ.inv) ⊗≫
              𝟙 (h ≫ k₁ ≫ r₁ ≫ F.map u') := by bicategory
        _ = 𝟙 (w ≫ l₁ ≫ F.map t₁) ⊗≫ w ◁ ρ₆.inv ⊗≫ Sq.hom ⊗≫ Sp.hom ▷ F.map z' ⊗≫
              ρ₁.hom ▷ (e ≫ F.map z') ⊗≫ κ'.inv ▷ (e ≫ F.map z') ⊗≫
              (h ≫ k₁) ◁ (ρ₂.inv ≫ ρ₂.hom) ⊗≫ (h ≫ k₁) ◁ ρ₃.hom ▷ F.map z' ⊗≫
              (h ≫ k₁ ≫ r₁) ◁ ((F.mapComp g' z').inv ≫ F.map₂ ρ.inv) ⊗≫
              𝟙 (h ≫ k₁ ≫ r₁ ≫ F.map u') := by rw [whisker_exchange]; bicategory
        _ = 𝟙 (w ≫ l₁ ≫ F.map t₁) ⊗≫ w ◁ ρ₆.inv ⊗≫ Sq.hom ⊗≫ Sp.hom ▷ F.map z' ⊗≫
              ρ₁.hom ▷ (e ≫ F.map z') ⊗≫ (κ'.inv ▷ e ≫ (h ≫ k₁) ◁ ρ₃.hom) ▷ F.map z' ⊗≫
              (h ≫ k₁ ≫ r₁) ◁ ((F.mapComp g' z').inv ≫ F.map₂ ρ.inv) ⊗≫
              𝟙 (h ≫ k₁ ≫ r₁ ≫ F.map u') := by rw [Iso.inv_hom_id]; bicategory
        _ = _ := by rw [← whisker_exchange]; bicategory
    _ = 𝟙 (w ≫ l₁ ≫ F.map t₁) ⊗≫ w ◁ ρ₆.inv ⊗≫ Sq.hom ⊗≫
          (Sp.hom ≫ ρ₁.hom ▷ e ≫ l ◁ ρ₃.hom) ▷ F.map z' ⊗≫
          κ'.inv ▷ (r₁ ≫ F.map g' ≫ F.map z') ⊗≫
          (h ≫ k₁ ≫ r₁) ◁ ((F.mapComp g' z').inv ≫ F.map₂ ρ.inv) ⊗≫
          𝟙 (h ≫ k₁ ≫ r₁ ≫ F.map u') := by
      bicategory
    _ = 𝟙 (w ≫ l₁ ≫ F.map t₁) ⊗≫ w ◁ ρ₆.inv ⊗≫ (Sq.hom ≫ ρ₇.hom ▷ F.map z') ⊗≫
          κ.hom ▷ (F.map t₂ ≫ F.map z') ⊗≫
          (h ≫ z) ◁ (F.map₂ y.hom ≫ (F.mapComp h' g').hom) ▷ F.map z' ⊗≫
          h ◁ ν.inv ▷ (F.map g' ≫ F.map z') ⊗≫
          (κ'.hom ≫ κ'.inv) ▷ (r₁ ≫ F.map g' ≫ F.map z') ⊗≫
          (h ≫ k₁ ≫ r₁) ◁ ((F.mapComp g' z').inv ≫ F.map₂ ρ.inv) ⊗≫
          𝟙 (h ≫ k₁ ≫ r₁ ≫ F.map u') := by
      rw [hS']; bicategory
    _ = 𝟙 (w ≫ l₁ ≫ F.map t₁) ⊗≫ w ◁ (ρ₆.inv ≫ ρ₆.hom) ⊗≫ S₁.hom ▷ F.map t₁ ⊗≫ j ◁ σ ⊗≫
          κ.hom ▷ (F.map t₂ ≫ F.map z') ⊗≫
          (h ≫ z) ◁ (F.map₂ y.hom ≫ (F.mapComp h' g').hom) ▷ F.map z' ⊗≫
          h ◁ ν.inv ▷ (F.map g' ≫ F.map z') ⊗≫
          (h ≫ k₁ ≫ r₁) ◁ ((F.mapComp g' z').inv ≫ F.map₂ ρ.inv) ⊗≫
          𝟙 (h ≫ k₁ ≫ r₁ ≫ F.map u') := by
      rw [← hT, Iso.hom_inv_id]; bicategory
    _ = 𝟙 (w ≫ l₁ ≫ F.map t₁) ⊗≫ S₁.hom ▷ F.map t₁ ⊗≫ j ◁ σ ⊗≫
          κ.hom ▷ (F.map t₂ ≫ F.map z') ⊗≫
          (h ≫ z) ◁ (F.map₂ y.hom ≫ (F.mapComp h' g').hom) ▷ F.map z' ⊗≫
          h ◁ (ν.inv ▷ (F.map g' ≫ F.map z') ≫
            (k₁ ≫ r₁) ◁ ((F.mapComp g' z').inv ≫ F.map₂ ρ.inv)) ⊗≫
          𝟙 (h ≫ k₁ ≫ r₁ ≫ F.map u') := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 (w ≫ l₁ ≫ F.map t₁) ⊗≫ S₁.hom ▷ F.map t₁ ⊗≫ j ◁ σ ⊗≫
          (κ.hom ▷ (F.map t₂ ≫ F.map z') ≫ (h ≫ z) ◁ ((F.map₂ y.hom ≫ (F.mapComp h' g').hom) ▷
            F.map z' ≫ (α_ _ _ _).hom ≫ F.map h' ◁ ((F.mapComp g' z').inv ≫ F.map₂ ρ.inv))) ⊗≫
          h ◁ ν.inv ▷ F.map u' ⊗≫ 𝟙 (h ≫ k₁ ≫ r₁ ≫ F.map u') := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by
      rw [← whisker_exchange]; bicategory

end Tensor

section Total

variable {P : Type u₁} [Bicategory.{w₁, v₁} P] {Q : Type u₂} [Bicategory.{w₂, v₂} Q]
  {G : P ⥤ᵖ Q} {n₀ n₁ n₂ n₃ n₄ : P} {o₁ o₂ o₃ o₄ e₂ e₃ : Q} {x₁ : n₀ ⟶ n₁} {x₂ : n₁ ⟶ n₂}
  {y₁ : n₀ ⟶ n₃} {y₂ : n₃ ⟶ n₂} {d' : n₀ ⟶ n₄} {y' : n₄ ⟶ n₂} {h' : n₃ ⟶ n₄}
  {p₁ : G.obj n₀ ⟶ o₁} {p₂ : o₁ ⟶ o₂} {R R' : o₂ ⟶ o₃} {u : G.obj n₁ ⟶ o₂}
  {g₇ : G.obj n₁ ⟶ e₃} {U : e₃ ⟶ o₃} {r₁ : G.obj n₂ ⟶ e₃} {c c' : G.obj n₂ ⟶ o₃}
  {g₁ : o₁ ⟶ e₂} {P₂ : e₂ ⟶ o₃} {k : o₁ ⟶ o₄} {l₁ : o₄ ⟶ e₂} {a₁ : o₄ ⟶ o₃}
  {w : G.obj n₃ ⟶ o₄}

/-- **The cocycle law for comparisons of two orders of three passages.** Each of the cells `Ω` to
`Ω₅` is such a comparison; `n₁`, `n₂` and `nI` are natural. -/
def TripleCocycle (n₁ : R ≅ R') (Ω : p₁ ≫ p₂ ≅ G.map x₁ ≫ u) (Ω₂ : u ≫ R' ≅ G.map x₂ ≫ c)
    (n₂ : c ≅ c') (Ω₃ : x₁ ≫ x₂ ≅ y₁ ≫ y₂) (Ω₄ : p₂ ≫ R ≅ k ≫ a₁) (nI : p₁ ≫ k ≅ G.map y₁ ≫ w)
    (Ω₅ : w ≫ a₁ ≅ G.map y₂ ≫ c') : Prop :=
  𝟙 (p₁ ≫ p₂ ≫ R) ⊗≫ (p₁ ≫ p₂) ◁ n₁.hom ⊗≫ Ω.hom ▷ R' ⊗≫ G.map x₁ ◁ Ω₂.hom ⊗≫
      (G.map x₁ ≫ G.map x₂) ◁ n₂.hom ⊗≫ (G.mapSquare Ω₃).hom ▷ c' ⊗≫
      𝟙 (G.map y₁ ≫ G.map y₂ ≫ c') =
    𝟙 (p₁ ≫ p₂ ≫ R) ⊗≫ p₁ ◁ Ω₄.hom ⊗≫ nI.hom ▷ a₁ ⊗≫ G.map y₁ ◁ Ω₅.hom ⊗≫
      𝟙 (G.map y₁ ≫ G.map y₂ ≫ c')

/-- The cocycle law holds if it does after splitting the last sides. -/
theorem tripleCocycle_of_split (n₁ : R ≅ R') (Ω : p₁ ≫ p₂ ≅ G.map x₁ ≫ u) (B₂ : u ≫ R' ≅ g₇ ≫ U)
    (σ₇ : g₇ ≅ G.map x₂ ≫ r₁) (ρ₄ : c ≅ r₁ ≫ U) (ρc : c' ≅ r₁ ≫ U) (S₂ : x₁ ≫ x₂ ≅ d' ≫ y')
    (τ' : d' ≅ y₁ ≫ h') (ρ₁ : y₂ ≅ h' ≫ y') (A₂ : p₂ ≫ R ≅ g₁ ≫ P₂) (σ₁ : g₁ ≅ k ≫ l₁)
    (ρ₆ : a₁ ≅ l₁ ≫ P₂) (nI : p₁ ≫ k ≅ G.map y₁ ≫ w) (Ω₅ : w ≫ a₁ ≅ G.map y₂ ≫ c')
    (T : w ≫ l₁ ≫ P₂ ⟶ G.map h' ≫ G.map y' ≫ r₁ ≫ U)
    (hE : 𝟙 (p₁ ≫ p₂ ≫ R) ⊗≫ (p₁ ≫ p₂) ◁ n₁.hom ⊗≫ Ω.hom ▷ R' ⊗≫ G.map x₁ ◁ B₂.hom ⊗≫
        G.map x₁ ◁ σ₇.hom ▷ U ⊗≫ (G.mapSquare S₂).hom ▷ (r₁ ≫ U) ⊗≫
        (G.map₂Iso τ' ≪≫ G.mapComp y₁ h').hom ▷ (G.map y' ≫ r₁ ≫ U) ⊗≫
        𝟙 (G.map y₁ ≫ G.map h' ≫ G.map y' ≫ r₁ ≫ U) =
      𝟙 (p₁ ≫ p₂ ≫ R) ⊗≫ p₁ ◁ A₂.hom ⊗≫ p₁ ◁ σ₁.hom ▷ P₂ ⊗≫ nI.hom ▷ (l₁ ≫ P₂) ⊗≫
        G.map y₁ ◁ T ⊗≫ 𝟙 (G.map y₁ ≫ G.map h' ≫ G.map y' ≫ r₁ ≫ U))
    (hC : 𝟙 (w ≫ l₁ ≫ P₂) ⊗≫ w ◁ ρ₆.inv ⊗≫ Ω₅.hom ⊗≫
        (G.map₂Iso ρ₁ ≪≫ (G.mapComp h' y').symm.symm).hom ▷ c' ⊗≫
        (G.map h' ≫ G.map y') ◁ ρc.hom ⊗≫ 𝟙 (G.map h' ≫ G.map y' ≫ r₁ ≫ U) = T) :
    TripleCocycle n₁ Ω (B₂ ≪≫ whiskerRightIso σ₇ U ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ ρ₄.symm)
      (ρ₄ ≪≫ ρc.symm) (S₂ ≪≫ whiskerRightIso τ' _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso y₁ ρ₁.symm)
      (A₂ ≪≫ whiskerRightIso σ₁ P₂ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso k ρ₆.symm) nI Ω₅ := by
  have hr : (G.map₂ ρ₁.hom ≫ (G.mapComp h' y').hom) ≫ (G.mapComp h' y').inv ≫ G.map₂ ρ₁.inv =
      𝟙 _ := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← G.map₂_comp, Iso.hom_inv_id, G.map₂_id]
  unfold TripleCocycle
  rw [core_mapSquareSplit]
  subst hC
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.symm_symm_eq] at hE ⊢
  generalize (G.mapSquare S₂).hom = S at *
  generalize G.map₂ τ'.hom ≫ (G.mapComp y₁ h').hom = t at *
  generalize G.map₂ ρ₁.hom ≫ (G.mapComp h' y').hom = r' at *
  generalize (G.mapComp h' y').inv ≫ G.map₂ ρ₁.inv = r at *
  calc
    _ = 𝟙 (p₁ ≫ p₂ ≫ R) ⊗≫ (p₁ ≫ p₂) ◁ n₁.hom ⊗≫ Ω.hom ▷ R' ⊗≫ G.map x₁ ◁ B₂.hom ⊗≫
          G.map x₁ ◁ σ₇.hom ▷ U ⊗≫ (G.map x₁ ≫ G.map x₂) ◁ (ρ₄.inv ≫ ρ₄.hom) ⊗≫
          ((G.map x₁ ≫ G.map x₂) ◁ ρc.inv ≫ (S ≫ t ▷ G.map y' ≫ (α_ _ _ _).hom ≫
            G.map y₁ ◁ r) ▷ c') ⊗≫ 𝟙 (G.map y₁ ≫ G.map y₂ ≫ c') := by bicategory
    _ = (𝟙 (p₁ ≫ p₂ ≫ R) ⊗≫ (p₁ ≫ p₂) ◁ n₁.hom ⊗≫ Ω.hom ▷ R' ⊗≫ G.map x₁ ◁ B₂.hom ⊗≫
          G.map x₁ ◁ σ₇.hom ▷ U ⊗≫ S ▷ (r₁ ≫ U) ⊗≫ t ▷ (G.map y' ≫ r₁ ≫ U) ⊗≫
          𝟙 (G.map y₁ ≫ G.map h' ≫ G.map y' ≫ r₁ ≫ U)) ⊗≫ G.map y₁ ◁ r ▷ (r₁ ≫ U) ⊗≫
          (G.map y₁ ≫ G.map y₂) ◁ ρc.inv ⊗≫ 𝟙 (G.map y₁ ≫ G.map y₂ ≫ c') := by
      rw [Iso.inv_hom_id, whisker_exchange]; bicategory
    _ = 𝟙 (p₁ ≫ p₂ ≫ R) ⊗≫ p₁ ◁ A₂.hom ⊗≫ p₁ ◁ σ₁.hom ▷ P₂ ⊗≫
          (nI.hom ▷ (l₁ ≫ P₂) ≫ (G.map y₁ ≫ w) ◁ ρ₆.inv) ⊗≫ G.map y₁ ◁ Ω₅.hom ⊗≫
          G.map y₁ ◁ (r' ▷ c' ≫ (G.map h' ≫ G.map y') ◁ ρc.hom) ⊗≫ G.map y₁ ◁ r ▷ (r₁ ≫ U) ⊗≫
          (G.map y₁ ≫ G.map y₂) ◁ ρc.inv ⊗≫ 𝟙 (G.map y₁ ≫ G.map y₂ ≫ c') := by
      rw [hE]; bicategory
    _ = 𝟙 (p₁ ≫ p₂ ≫ R) ⊗≫ p₁ ◁ A₂.hom ⊗≫ p₁ ◁ σ₁.hom ▷ P₂ ⊗≫ (p₁ ≫ k) ◁ ρ₆.inv ⊗≫
          nI.hom ▷ a₁ ⊗≫ G.map y₁ ◁ Ω₅.hom ⊗≫ (G.map y₁ ≫ G.map y₂) ◁ ρc.hom ⊗≫
          G.map y₁ ◁ (r' ≫ r) ▷ (r₁ ≫ U) ⊗≫
          (G.map y₁ ≫ G.map y₂) ◁ ρc.inv ⊗≫ 𝟙 (G.map y₁ ≫ G.map y₂ ≫ c') := by
      rw [← whisker_exchange, ← whisker_exchange]; bicategory
    _ = 𝟙 (p₁ ≫ p₂ ≫ R) ⊗≫ p₁ ◁ A₂.hom ⊗≫ p₁ ◁ σ₁.hom ▷ P₂ ⊗≫ (p₁ ≫ k) ◁ ρ₆.inv ⊗≫
          nI.hom ▷ a₁ ⊗≫ G.map y₁ ◁ Ω₅.hom ⊗≫ (G.map y₁ ≫ G.map y₂) ◁ (ρc.hom ≫ ρc.inv) ⊗≫
          𝟙 (G.map y₁ ≫ G.map y₂ ≫ c') := by
      rw [hr]; bicategory
    _ = _ := by
      rw [Iso.hom_inv_id]; bicategory

end Total

end FurtherProofs.EmergentFermions

end
