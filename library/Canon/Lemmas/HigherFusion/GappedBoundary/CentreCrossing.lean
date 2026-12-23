/-
The half-braidings of an action, computed through a monoidal functor into pairs.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.CentreFromAction

/-!
# Half-braidings of actions as images of crossings

Let `N : Φ × B ⥤ Φ` be an action and `(Q₁, Q₂) : M ⥤ Φ × B` a monoidal functor whose composite
with `N` is, monoidally, `S`.  If a commutation of `l` and `h` in `M` is trivial in each of the two
factors, as those of `(𝟙, z)` and `(φ, 𝟙)` are, then its image under `S` is the half-braiding of
the action at `z`, conjugated by the comparison of `S l` with `N (𝟙, z)`.

* `HigherFusion.crossComparison`: the comparison.
* `HigherFusion.crossComparison_actionBraiding`: the half-braiding.
-/

noncomputable section

namespace HigherFusion

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {Φ : Type u₁} [Category.{v₁} Φ] [MonoidalCategory Φ] {B : Type u₂} [Category.{v₂} B]
  [MonoidalCategory B] {M : Type u₃} [Category.{v₃} M] [MonoidalCategory M]
  {N : Φ × B ⥤ Φ} [N.Monoidal] {Q₁ : M ⥤ Φ} [Q₁.Monoidal] {Q₂ : M ⥤ B} [Q₂.Monoidal]
  {S : M ⥤ Φ} [S.Monoidal] (θ : Q₁.prod' Q₂ ⋙ N ≅ S) [NatTrans.IsMonoidal θ.hom]
  {z : B} {l h : M}

/-- The comparison of the image of `l` with the image of `(𝟙, z)`. -/
def crossComparison (u₁ : Q₁.obj l ≅ 𝟙_ Φ) (u₂ : Q₂.obj l ≅ z) : S.obj l ≅ actionObj N z :=
  (θ.app l).symm ≪≫ N.mapIso (Iso.prod u₁ u₂)

/-- **The image of a crossing is the half-braiding of the action.** -/
theorem crossComparison_actionBraiding {i : ∀ φ : Φ, N.obj (φ, 𝟙_ B) ≅ φ}
    (hi : ∀ {φ ψ : Φ} (f : φ ⟶ ψ), actionMapLeft N f ≫ (i ψ).hom = (i φ).hom ≫ f)
    (u₁ : Q₁.obj l ≅ 𝟙_ Φ) (u₂ : Q₂.obj l ≅ z) (v : Q₂.obj h ≅ 𝟙_ B) (c : l ⊗ h ≅ h ⊗ l)
    (h₁ : (imageCross Q₁ c).hom =
      u₁.hom ▷ Q₁.obj h ≫ (λ_ _).hom ≫ (ρ_ _).inv ≫ Q₁.obj h ◁ u₁.inv)
    (h₂ : (imageCross Q₂ c).hom =
      Q₂.obj l ◁ v.hom ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫ v.inv ▷ Q₂.obj l) :
    (crossComparison θ u₁ u₂).hom ▷ S.obj h ≫ (actionBraiding N i z (S.obj h)).hom =
      (imageCross S c).hom ≫ S.obj h ◁ (crossComparison θ u₁ u₂).hom := by
  let a := actionObj N z
  let Q := Q₁.prod' Q₂
  let pl : Q.obj l ⟶ (𝟙_ Φ, z) := Prod.mkHom u₁.hom u₂.hom
  let ph : Q.obj h ≅ (Q₁.obj h, 𝟙_ B) := Iso.prod (Iso.refl _) v
  let w : S.obj h ≅ N.obj (Q₁.obj h, 𝟙_ B) := (θ.app h).symm ≪≫ N.mapIso ph
  -- the crossing, read in pairs
  have hQ : μ Q l h ≫ Q.map c.hom ≫ Functor.OplaxMonoidal.δ Q h l ≫ (ph.hom ⊗ₘ pl) =
      (pl ⊗ₘ ph.hom) ≫ (prodCross z (Q₁.obj h)).hom := by
    refine Prod.ext ?_ ?_
    · have e : μ Q₁ l h ≫ Q₁.map c.hom ≫ Functor.OplaxMonoidal.δ Q₁ h l =
          (imageCross Q₁ c).hom := rfl
      simp [Q, pl, ph, prodCross, Prod.mkHom, reassoc_of% e, h₁, tensorHom_def]
    · have e : μ Q₂ l h ≫ Q₂.map c.hom ≫ Functor.OplaxMonoidal.δ Q₂ h l =
          (imageCross Q₂ c).hom := rfl
      simp [Q, pl, ph, prodCross, Prod.mkHom, reassoc_of% e, h₂, tensorHom_def,
        ← whisker_exchange_assoc]
  -- the same upstairs
  have hN : ((crossComparison θ u₁ u₂).hom ⊗ₘ w.hom) ≫
      (imageCross N (prodCross z (Q₁.obj h))).hom =
        (imageCross S c).hom ≫ (w.hom ⊗ₘ (crossComparison θ u₁ u₂).hom) := by
    have hθ : ∀ p q : M, (θ.inv.app p ⊗ₘ θ.inv.app q) ≫ μ N (Q.obj p) (Q.obj q) =
        μ S p q ≫ θ.inv.app (p ⊗ q) ≫ N.map (Functor.OplaxMonoidal.δ Q p q) := fun p q => by
      rw [← cancel_epi (θ.hom.app p ⊗ₘ θ.hom.app q), tensorHom_comp_tensorHom_assoc,
        ← reassoc_of% (NatTrans.IsMonoidal.tensor (τ := θ.hom) p q)]
      simp [Q]
    rw [← cancel_mono (μ N (Q₁.obj h, 𝟙_ B) (𝟙_ Φ, z)), Category.assoc, imageCross_μ,
      Category.assoc]
    simp only [crossComparison, w, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
      ← tensorHom_comp_tensorHom, Category.assoc, μ_natural, μ_natural_assoc]
    change (θ.inv.app l ⊗ₘ θ.inv.app h) ≫ μ N (Q.obj l) (Q.obj h) ≫ _ =
      _ ≫ (θ.inv.app h ⊗ₘ θ.inv.app l) ≫ μ N (Q.obj h) (Q.obj l) ≫ _
    rw [reassoc_of% (hθ l h), reassoc_of% (hθ h l), reassoc_of% imageCross_μ]
    refine congrArg (μ S l h ≫ ·) ?_
    rw [θ.inv.naturality_assoc]
    refine congrArg (θ.inv.app (l ⊗ h) ≫ ·) ?_
    change N.map _ ≫ N.map _ ≫ N.map _ = N.map (Q.map c.hom) ≫ N.map _ ≫ N.map _
    simp only [← N.map_comp]
    refine congrArg N.map ?_
    rw [← cancel_epi (μ Q l h), Functor.Monoidal.μ_δ_assoc]
    exact hQ.symm
  -- naturality in the object
  let w' : S.obj h ≅ Q₁.obj h := w ≪≫ i _
  have hn := actionBraiding_natural hi z w'.hom
  rw [← cancel_mono (w'.hom ▷ a), Category.assoc, Category.assoc, ← hn]
  simp only [actionBraiding, w', Iso.trans_hom, MonoidalCategory.whiskerLeftIso_hom,
    MonoidalCategory.whiskerRightIso_hom, Iso.symm_hom, whiskerLeft_comp, Category.assoc,
    whiskerLeft_hom_inv_assoc, comp_whiskerRight, a]
  rw [← tensorHom_def_assoc, reassoc_of% hN, tensorHom_def', Category.assoc]

section Composite

variable {D : Type*} [Category* D] [MonoidalCategory D] {E : Type*} [Category* E]
  [MonoidalCategory E] (P : M ⥤ D) [P.Monoidal] (K : D ⥤ E) [K.Monoidal] {c : l ⊗ h ≅ h ⊗ l}

/-- A commutation trivial in the first factor stays so under monoidal functors. -/
theorem imageCross_comp_first (u : P.obj l ≅ 𝟙_ D)
    (hu : (imageCross P c).hom = u.hom ▷ P.obj h ≫ (λ_ _).hom ≫ (ρ_ _).inv ≫ P.obj h ◁ u.inv) :
    (imageCross (P ⋙ K) c).hom =
      (K.mapIso u ≪≫ (Functor.Monoidal.εIso K).symm).hom ▷ (P ⋙ K).obj h ≫ (λ_ _).hom ≫
        (ρ_ _).inv ≫ (P ⋙ K).obj h ◁ (K.mapIso u ≪≫ (Functor.Monoidal.εIso K).symm).inv := by
  rw [← cancel_mono (μ (P ⋙ K) h l), imageCross_μ, comp_μ, comp_μ, Functor.comp_map,
    Category.assoc, ← K.map_comp, ← imageCross_μ, K.map_comp, hu]
  simp only [← Category.assoc]
  refine congrArg (· ≫ _) ?_
  simp only [Category.assoc, K.map_comp, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom,
    Functor.mapIso_inv, Iso.symm_hom, Iso.symm_inv, comp_whiskerRight, whiskerLeft_comp,
    Functor.comp_obj]
  simp only [Functor.Monoidal.map_leftUnitor, Functor.Monoidal.map_rightUnitor_inv, Category.assoc]
  rw [← μ_natural_left_assoc, Functor.Monoidal.μ_δ_assoc, ← μ_natural_right]
  rfl

/-- A commutation trivial in the second factor stays so under monoidal functors. -/
theorem imageCross_comp_second (v : P.obj h ≅ 𝟙_ D)
    (hv : (imageCross P c).hom = P.obj l ◁ v.hom ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫ v.inv ▷ P.obj l) :
    (imageCross (P ⋙ K) c).hom =
      (P ⋙ K).obj l ◁ (K.mapIso v ≪≫ (Functor.Monoidal.εIso K).symm).hom ≫ (ρ_ _).hom ≫
        (λ_ _).inv ≫ (K.mapIso v ≪≫ (Functor.Monoidal.εIso K).symm).inv ▷ (P ⋙ K).obj l := by
  rw [← cancel_mono (μ (P ⋙ K) h l), imageCross_μ, comp_μ, comp_μ, Functor.comp_map,
    Category.assoc, ← K.map_comp, ← imageCross_μ, K.map_comp, hv]
  simp only [← Category.assoc]
  refine congrArg (· ≫ _) ?_
  simp only [Category.assoc, K.map_comp, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom,
    Functor.mapIso_inv, Iso.symm_hom, Iso.symm_inv, comp_whiskerRight, whiskerLeft_comp,
    Functor.comp_obj]
  simp only [Functor.Monoidal.map_rightUnitor, Functor.Monoidal.map_leftUnitor_inv, Category.assoc]
  rw [← μ_natural_right_assoc, Functor.Monoidal.μ_δ_assoc, ← μ_natural_left]
  rfl

end Composite

end HigherFusion
