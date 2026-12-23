import Canon.Lemmas.LatticeConjectures.Modular.Shuffle
import Canon.Lemmas.LatticeConjectures.Modular.OpenCompose
import Mathlib.CategoryTheory.Products.Basic

/-!
# Stacking two nested words of six sides

The cups of a matched word of six sides, grouped by the sides, are the cups of two of its parts
grouped by the sides, followed by the crossings that merge the sides and the interleaving on each
side; in a sheeted word this holds in both sheets, with the reversed braiding in the bottom one.

## Main results

* `LatticeConjectures.Modular.IsCups.sixShuffle_eq`
* `LatticeConjectures.Modular.vertexShuffle_fst`, `LatticeConjectures.Modular.vertexShuffle_snd`
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace LatticeConjectures.Modular

variable {α : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The word of six sides is the nested product of their words. -/
def sixIso (obj : α → C) (w₀ w₁ w₂ w₃ w₄ w₅ : List α) :
    wordObj obj (w₀ ++ (w₁ ++ (w₂ ++ (w₃ ++ (w₄ ++ w₅))))) ≅
      wordObj obj w₀ ⊗ (wordObj obj w₁ ⊗ (wordObj obj w₂ ⊗ (wordObj obj w₃ ⊗
        (wordObj obj w₄ ⊗ wordObj obj w₅)))) :=
  appendIso obj w₀ _ ≪≫ whiskerLeftIso _ (appendIso obj w₁ _ ≪≫ whiskerLeftIso _
    (appendIso obj w₂ _ ≪≫ whiskerLeftIso _ (appendIso obj w₃ _ ≪≫ whiskerLeftIso _
      (appendIso obj w₄ w₅))))

variable [BraidedCategory C]

/-- The crossings that merge two nested products of five, the left one passing over. -/
def fiveShuffle (L₁ L₂ L₃ L₄ L₅ R₁ R₂ R₃ R₄ R₅ : C) :
    (L₁ ⊗ (L₂ ⊗ (L₃ ⊗ (L₄ ⊗ L₅)))) ⊗ (R₁ ⊗ (R₂ ⊗ (R₃ ⊗ (R₄ ⊗ R₅)))) ⟶
      (L₁ ⊗ R₁) ⊗ ((L₂ ⊗ R₂) ⊗ ((L₃ ⊗ R₃) ⊗ ((L₄ ⊗ R₄) ⊗ (L₅ ⊗ R₅)))) :=
  tensorμ L₁ _ R₁ _ ≫ _ ◁ (tensorμ L₂ _ R₂ _ ≫ _ ◁ (tensorμ L₃ _ R₃ _ ≫
    _ ◁ tensorμ L₄ L₅ R₄ R₅))

/-- The crossings that merge two nested products of six, the left one passing over; the first
factor of the right one comes first. -/
def sixShuffle (L₀ L₁ L₂ L₃ L₄ L₅ R₀ R₁ R₂ R₃ R₄ R₅ : C) :
    (L₀ ⊗ (L₁ ⊗ (L₂ ⊗ (L₃ ⊗ (L₄ ⊗ L₅))))) ⊗ (R₀ ⊗ (R₁ ⊗ (R₂ ⊗ (R₃ ⊗ (R₄ ⊗ R₅))))) ⟶
      (R₀ ⊗ L₀) ⊗ ((L₁ ⊗ R₁) ⊗ ((L₂ ⊗ R₂) ⊗ ((L₃ ⊗ R₃) ⊗ ((L₄ ⊗ R₄) ⊗ (L₅ ⊗ R₅))))) :=
  ((α_ _ R₀ _).inv ≫ (β_ (L₀ ⊗ _) R₀).hom ▷ _ ≫ (α_ R₀ _ _).hom) ≫
    R₀ ◁ ((α_ L₀ _ _).hom ≫ L₀ ◁ fiveShuffle L₁ L₂ L₃ L₄ L₅ R₁ R₂ R₃ R₄ R₅) ≫
      (α_ R₀ L₀ _).inv

variable {obj : α → C}

/-- Interleavings side by side, read in two blocks. -/
theorem shuffleJoin_comp {l₁ l₂ r₁ r₂ w₁ w₂ : List α} {L R W : C}
    (h₁ : wordObj obj l₁ ⊗ wordObj obj r₁ ⟶ wordObj obj w₁)
    {h₂ : wordObj obj l₂ ⊗ wordObj obj r₂ ⟶ wordObj obj w₂} {i : wordObj obj l₂ ⟶ L}
    {j : wordObj obj r₂ ⟶ R} {k : wordObj obj w₂ ⟶ W} {m : L ⊗ R ⟶ W}
    (hm : h₂ ≫ k = (i ⊗ₘ j) ≫ m) :
    shuffleJoin h₁ h₂ ≫ (appendIso obj w₁ w₂).hom ≫ wordObj obj w₁ ◁ k =
      (((appendIso obj l₁ l₂).hom ≫ wordObj obj l₁ ◁ i) ⊗ₘ
          ((appendIso obj r₁ r₂).hom ≫ wordObj obj r₁ ◁ j)) ≫
        tensorμ (wordObj obj l₁) L (wordObj obj r₁) R ≫ (h₁ ⊗ₘ m) := by
  rw [← tensorHom_comp_tensorHom_assoc, ← id_tensorHom, ← id_tensorHom, ← id_tensorHom,
    tensorμ_natural_assoc, shuffleJoin]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom, id_tensorHom_id,
    Category.id_comp, Category.comp_id, hm]

/-- The crossing of the first factors, then undone. -/
theorem rootShuffle_comp {L₀ R₀ W₀ L R Q W : C} (F : L ⊗ R ⟶ Q) (h₀ : L₀ ⊗ R₀ ⟶ W₀) (H : Q ⟶ W) :
    (((α_ (L₀ ⊗ L) R₀ R).inv ≫ (β_ (L₀ ⊗ L) R₀).hom ▷ R ≫ (α_ R₀ (L₀ ⊗ L) R).hom) ≫
      R₀ ◁ ((α_ L₀ L R).hom ≫ L₀ ◁ F) ≫ (α_ R₀ L₀ Q).inv) ≫
        (((β_ L₀ R₀).inv ≫ h₀) ⊗ₘ H) =
      tensorμ L₀ L R₀ R ≫ (h₀ ⊗ₘ (F ≫ H)) := by
  simp only [tensorμ, BraidedCategory.braiding_tensor_left_hom, tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ L₀ ◁ (β_ L R₀).hom ▷ R ⊗≫
        ((β_ L₀ R₀).hom ▷ (L ⊗ R) ≫ (R₀ ⊗ L₀) ◁ F) ⊗≫ (β_ L₀ R₀).inv ▷ Q ⊗≫
          h₀ ▷ Q ⊗≫ W₀ ◁ H := by monoidal
    _ = 𝟙 _ ⊗≫ L₀ ◁ (β_ L R₀).hom ▷ R ⊗≫
        (L₀ ⊗ R₀) ◁ F ⊗≫ ((β_ L₀ R₀).hom ≫ (β_ L₀ R₀).inv) ▷ Q ⊗≫ h₀ ▷ Q ⊗≫ W₀ ◁ H := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ L₀ ◁ (β_ L R₀).hom ▷ R ⊗≫ ((L₀ ⊗ R₀) ◁ F ≫ h₀ ▷ Q) ⊗≫ W₀ ◁ H := by
      rw [Iso.hom_inv_id]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- The crossings of six sides with the interleavings on the sides. -/
theorem sixShuffle_comp {L₀ L₁ L₂ L₃ L₄ L₅ R₀ R₁ R₂ R₃ R₄ R₅ W₀ W₁ W₂ W₃ W₄ W₅ : C}
    (h₀ : L₀ ⊗ R₀ ⟶ W₀) (h₁ : L₁ ⊗ R₁ ⟶ W₁) (h₂ : L₂ ⊗ R₂ ⟶ W₂) (h₃ : L₃ ⊗ R₃ ⟶ W₃)
    (h₄ : L₄ ⊗ R₄ ⟶ W₄) (h₅ : L₅ ⊗ R₅ ⟶ W₅) :
    sixShuffle L₀ L₁ L₂ L₃ L₄ L₅ R₀ R₁ R₂ R₃ R₄ R₅ ≫
        (((β_ L₀ R₀).inv ≫ h₀) ⊗ₘ (h₁ ⊗ₘ (h₂ ⊗ₘ (h₃ ⊗ₘ (h₄ ⊗ₘ h₅))))) =
      tensorμ L₀ _ R₀ _ ≫ (h₀ ⊗ₘ (tensorμ L₁ _ R₁ _ ≫ (h₁ ⊗ₘ (tensorμ L₂ _ R₂ _ ≫
        (h₂ ⊗ₘ (tensorμ L₃ _ R₃ _ ≫ (h₃ ⊗ₘ (tensorμ L₄ L₅ R₄ R₅ ≫ (h₄ ⊗ₘ h₅))))))))) := by
  have hfive : fiveShuffle L₁ L₂ L₃ L₄ L₅ R₁ R₂ R₃ R₄ R₅ ≫
      (h₁ ⊗ₘ (h₂ ⊗ₘ (h₃ ⊗ₘ (h₄ ⊗ₘ h₅)))) =
      tensorμ L₁ _ R₁ _ ≫ (h₁ ⊗ₘ (tensorμ L₂ _ R₂ _ ≫
        (h₂ ⊗ₘ (tensorμ L₃ _ R₃ _ ≫ (h₃ ⊗ₘ (tensorμ L₄ L₅ R₄ R₅ ≫ (h₄ ⊗ₘ h₅))))))) := by
    simp only [fiveShuffle, ← id_tensorHom, Category.assoc, tensorHom_comp_tensorHom,
      Category.id_comp]
  rw [← hfive]
  exact rootShuffle_comp _ h₀ _

variable {σ : α → α} {cup : ∀ a, 𝟙_ C ⟶ obj a ⊗ obj (σ a)}

/-- **Stack and shuffle on six sides.** -/
theorem IsCups.sixShuffle_eq (hσ : Function.Involutive σ)
    {l₀ l₁ l₂ l₃ l₄ l₅ r₀ r₁ r₂ r₃ r₄ r₅ w₀ w₁ w₂ w₃ w₄ w₅ : List α}
    {f : 𝟙_ C ⟶ wordObj obj (l₀ ++ (l₁ ++ (l₂ ++ (l₃ ++ (l₄ ++ l₅)))))}
    {g : 𝟙_ C ⟶ wordObj obj (r₀ ++ (r₁ ++ (r₂ ++ (r₃ ++ (r₄ ++ r₅)))))}
    {k : 𝟙_ C ⟶ wordObj obj (w₀ ++ (w₁ ++ (w₂ ++ (w₃ ++ (w₄ ++ w₅)))))}
    {h₀ h₁ h₂ h₃ h₄ h₅} (hl : (l₀ ++ (l₁ ++ (l₂ ++ (l₃ ++ (l₄ ++ l₅))))).Nodup)
    (hr : (r₀ ++ (r₁ ++ (r₂ ++ (r₃ ++ (r₄ ++ r₅))))).Nodup)
    (hw : (w₀ ++ (w₁ ++ (w₂ ++ (w₃ ++ (w₄ ++ w₅))))).Nodup)
    (hf : IsCups σ cup _ f) (hg : IsCups σ cup _ g) (hk : IsCups σ cup _ k)
    (s₀ : IsShuffle obj l₀ r₀ w₀ h₀) (s₁ : IsShuffle obj l₁ r₁ w₁ h₁)
    (s₂ : IsShuffle obj l₂ r₂ w₂ h₂) (s₃ : IsShuffle obj l₃ r₃ w₃ h₃)
    (s₄ : IsShuffle obj l₄ r₄ w₄ h₄) (s₅ : IsShuffle obj l₅ r₅ w₅ h₅) :
    (λ_ (𝟙_ C)).inv ≫ ((f ≫ (sixIso obj l₀ l₁ l₂ l₃ l₄ l₅).hom) ⊗ₘ
        (g ≫ (sixIso obj r₀ r₁ r₂ r₃ r₄ r₅).hom)) ≫
      sixShuffle (wordObj obj l₀) (wordObj obj l₁) (wordObj obj l₂) (wordObj obj l₃)
          (wordObj obj l₄) (wordObj obj l₅) (wordObj obj r₀) (wordObj obj r₁) (wordObj obj r₂)
          (wordObj obj r₃) (wordObj obj r₄) (wordObj obj r₅) ≫
        (((β_ (wordObj obj l₀) (wordObj obj r₀)).inv ≫ h₀) ⊗ₘ
          (h₁ ⊗ₘ (h₂ ⊗ₘ (h₃ ⊗ₘ (h₄ ⊗ₘ h₅))))) =
      k ≫ (sixIso obj w₀ w₁ w₂ w₃ w₄ w₅).hom := by
  rw [← IsCups.stack_comp_shuffle hσ hl hr hw hf hg hk
    (s₀.append (s₁.append (s₂.append (s₃.append (s₄.append s₅))))), sixShuffle_comp]
  have e₄ : shuffleJoin h₄ h₅ ≫ (appendIso obj w₄ w₅).hom =
      ((appendIso obj l₄ l₅).hom ⊗ₘ (appendIso obj r₄ r₅).hom) ≫
        tensorμ _ _ _ _ ≫ (h₄ ⊗ₘ h₅) := by simp [shuffleJoin]
  have e₀ := shuffleJoin_comp h₀ (shuffleJoin_comp h₁ (shuffleJoin_comp h₂
    (shuffleJoin_comp h₃ e₄)))
  simp only [sixIso, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
  rw [e₀, ← tensorHom_comp_tensorHom_assoc]

/-- The bottom sheet of a crossing of the middle two of four words. -/
theorem interchange_fst (p q r s : C × C) :
    (interchange p q r s).1 = @tensorμ C _ _ (reverseBraiding C) p.1 q.1 r.1 s.1 := by
  change (α_ p.1 q.1 _).hom ≫ p.1 ◁ ((α_ q.1 r.1 s.1).inv ≫ (β_ r.1 q.1).inv ▷ s.1 ≫
    (α_ r.1 q.1 s.1).hom) ≫ (α_ p.1 r.1 _).inv = _
  simp [tensorμ]
  rfl

/-- The top sheet of a crossing of the middle two of four words. -/
theorem interchange_snd (p q r s : C × C) :
    (interchange p q r s).2 = tensorμ p.2 q.2 r.2 s.2 := by
  change (α_ p.2 q.2 _).hom ≫ p.2 ◁ ((α_ q.2 r.2 s.2).inv ≫ (β_ q.2 r.2).hom ▷ s.2 ≫
    (α_ r.2 q.2 s.2).hom) ≫ (α_ p.2 r.2 _).inv = _
  simp [tensorμ]

/-- The bottom sheet of the crossings of two words of six sides. -/
theorem vertexShuffle_fst (R' K₀' A' K₁' B' K₂' R K₀ A K₁ B K₂ : C × C) :
    (vertexShuffle R' K₀' A' K₁' B' K₂' R K₀ A K₁ B K₂).1 =
      @sixShuffle C _ _ (reverseBraiding C) R'.1 K₀'.1 A'.1 K₁'.1 B'.1 K₂'.1
        R.1 K₀.1 A.1 K₁.1 B.1 K₂.1 := by
  change (shift (R' ⊗ (K₀' ⊗ (A' ⊗ (K₁' ⊗ (B' ⊗ K₂'))))) R
      (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂))))).hom.1 ≫
    R.1 ◁ ((α_ _ _ _).hom ≫ R'.1 ◁
      ((interchange K₀' (A' ⊗ (K₁' ⊗ (B' ⊗ K₂'))) K₀ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))).1 ≫
        _ ◁ ((interchange A' (K₁' ⊗ (B' ⊗ K₂')) A (K₁ ⊗ (B ⊗ K₂))).1 ≫
          _ ◁ ((interchange K₁' (B' ⊗ K₂') K₁ (B ⊗ K₂)).1 ≫
            _ ◁ (interchange B' K₂' B K₂).1)))) ≫ (α_ _ _ _).inv = _
  rw [interchange_fst, interchange_fst, interchange_fst, interchange_fst]
  rfl

/-- The top sheet of the crossings of two words of six sides. -/
theorem vertexShuffle_snd (R' K₀' A' K₁' B' K₂' R K₀ A K₁ B K₂ : C × C) :
    (vertexShuffle R' K₀' A' K₁' B' K₂' R K₀ A K₁ B K₂).2 =
      sixShuffle R'.2 K₀'.2 A'.2 K₁'.2 B'.2 K₂'.2
        R.2 K₀.2 A.2 K₁.2 B.2 K₂.2 := by
  change (shift (R' ⊗ (K₀' ⊗ (A' ⊗ (K₁' ⊗ (B' ⊗ K₂'))))) R
      (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂))))).hom.2 ≫
    R.2 ◁ ((α_ _ _ _).hom ≫ R'.2 ◁
      ((interchange K₀' (A' ⊗ (K₁' ⊗ (B' ⊗ K₂'))) K₀ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))).2 ≫
        _ ◁ ((interchange A' (K₁' ⊗ (B' ⊗ K₂')) A (K₁ ⊗ (B ⊗ K₂))).2 ≫
          _ ◁ ((interchange K₁' (B' ⊗ K₂') K₁ (B ⊗ K₂)).2 ≫
            _ ◁ (interchange B' K₂' B K₂).2)))) ≫ (α_ _ _ _).inv = _
  rw [interchange_snd, interchange_snd, interchange_snd, interchange_snd]
  rfl

end LatticeConjectures.Modular
