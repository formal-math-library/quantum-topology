import Canon.Lemmas.LatticeConjectures.Modular.Matching
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Changing the strands of a noncrossing matching

Morphisms between the objects of the points carry cups to cups, and to zero when they send one
pair to zero.

## Main results

* `LatticeConjectures.Modular.IsCups.map`, `LatticeConjectures.Modular.IsCups.map_eq_zero`
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace LatticeConjectures.Modular

variable {α : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {obj obj' : α → C} {σ : α → α}
  {cup : ∀ a, 𝟙_ C ⟶ obj a ⊗ obj (σ a)} {cup' : ∀ a, 𝟙_ C ⟶ obj' a ⊗ obj' (σ a)}

/-- A family of morphisms between the objects of the points, at every point of a word. -/
def mapWord (g : ∀ a, obj a ⟶ obj' a) : ∀ l : List α, wordObj obj l ⟶ wordObj obj' l
  | [] => 𝟙 _
  | a :: l => g a ⊗ₘ mapWord g l

/-- Morphisms of the points carry an inserted pair to an inserted pair. -/
theorem Insertion.exists_map {g : ∀ a, obj a ⟶ obj' a} {a : α}
    (hg : cup a ≫ (g a ⊗ₘ g (σ a)) = cup' a) {l l' : List α}
    {h : wordObj obj l ⟶ wordObj obj l'} (hi : Insertion σ cup a l l' h) :
    ∃ h', Insertion σ cup' a l l' h' ∧ h ≫ mapWord g l' = mapWord g l ≫ h' := by
  induction hi with
  | here l =>
    refine ⟨_, .here l, ?_⟩
    change ((λ_ (wordObj obj l)).inv ≫ cup a ▷ wordObj obj l ≫ (α_ _ _ _).hom) ≫
        (g a ⊗ₘ g (σ a) ⊗ₘ mapWord g l) =
      mapWord g l ≫ (λ_ (wordObj obj' l)).inv ≫ cup' a ▷ wordObj obj' l ≫ (α_ _ _ _).hom
    rw [Category.assoc, Category.assoc, ← associator_naturality,
      tensorHom_def (g a ⊗ₘ g (σ a)), Category.assoc, ← comp_whiskerRight_assoc, hg,
      ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
  | cons x _ ih =>
    obtain ⟨h', hi', heq⟩ := ih
    refine ⟨_, hi'.cons x, ?_⟩
    change obj x ◁ _ ≫ (g x ⊗ₘ mapWord g _) = (g x ⊗ₘ mapWord g _) ≫ obj' x ◁ _
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, heq,
      Category.id_comp, Category.comp_id]

/-- Morphisms that carry each cup to a cup carry cups to cups. -/
theorem IsCups.map (g : ∀ a, obj a ⟶ obj' a) (hg : ∀ a, cup a ≫ (g a ⊗ₘ g (σ a)) = cup' a)
    {l : List α} {f : 𝟙_ C ⟶ wordObj obj l} (hf : IsCups σ cup l f) :
    IsCups σ cup' l (f ≫ mapWord g l) := by
  refine IsCups.induction_insertion (P := fun l f => IsCups σ cup' l (f ≫ mapWord g l))
    ?_ (fun {a _ _ f _} _ hi ih => ?_) hf
  · change IsCups σ cup' [] (𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C))
    rw [Category.comp_id]
    exact .nil
  · obtain ⟨h', hi', heq⟩ := hi.exists_map (hg a)
    rw [Category.assoc, heq, ← Category.assoc]
    exact ih.insert hi'

/-- An arch whose parts are each followed by a morphism. -/
theorem arch_map {B B' U U' V V' W : C} (gb : B ⟶ B') (f₂ : 𝟙_ C ⟶ V) (gv : V ⟶ V')
    (f₁ : 𝟙_ C ⟶ U) (gu : U ⟶ U') (c : U' ⊗ B' ⊗ V' ⟶ W) :
    (ρ_ B).inv ≫ B ◁ f₂ ≫ (λ_ (B ⊗ V)).inv ≫ f₁ ▷ (B ⊗ V) ≫ (gu ⊗ₘ gb ⊗ₘ gv) ≫ c =
      gb ≫ (ρ_ B').inv ≫ B' ◁ (f₂ ≫ gv) ≫ (λ_ _).inv ≫ (f₁ ≫ gu) ▷ (B' ⊗ V') ≫ c := by
  rw [tensorHom_def gu, Category.assoc, ← comp_whiskerRight_assoc, ← whisker_exchange_assoc,
    ← leftUnitor_inv_naturality_assoc, tensorHom_def gb, Category.assoc, whisker_exchange_assoc,
    whiskerLeft_comp_assoc, rightUnitor_inv_naturality_assoc]

/-- When one pair of the matching is sent to zero, the whole morphism of cups is. -/
theorem IsCups.map_eq_zero [Preadditive C] [MonoidalPreadditive C] (g : ∀ a, obj a ⟶ obj' a)
    (hσ : Function.Involutive σ) {l : List α} {f : 𝟙_ C ⟶ wordObj obj l}
    (hf : IsCups σ cup l f) :
    ∀ {x : α}, x ∈ l → cup x ≫ (g x ⊗ₘ g (σ x)) = 0 →
      cup (σ x) ≫ (g (σ x) ⊗ₘ g (σ (σ x))) = 0 → f ≫ mapWord g l = 0 := by
  induction hf with
  | nil => simp
  | @arch a u v f₁ f₂ hf₁ hf₂ ih₁ ih₂ =>
    intro x hx hx₁ hx₂
    have key : archHom σ cup a f₁ f₂ ≫ mapWord g (a :: (u ++ σ a :: v)) =
        cup a ≫ (g a ⊗ₘ g (σ a)) ≫ obj' a ◁ ((ρ_ (obj' (σ a))).inv ≫
          obj' (σ a) ◁ (f₂ ≫ mapWord g v) ≫
            (λ_ _).inv ≫ (f₁ ≫ mapWord g u) ▷ (obj' (σ a) ⊗ wordObj obj' v) ≫
              (appendIso obj' u (σ a :: v)).inv) := by
      have happ : ∀ u' v', (appendIso obj u' v').inv ≫ mapWord g (u' ++ v') =
          (mapWord g u' ⊗ₘ mapWord g v') ≫ (appendIso obj' u' v').inv := by
        intro u' v'
        induction u' with
        | nil =>
          change (λ_ (wordObj obj v')).hom ≫ mapWord g v' =
            (𝟙 (𝟙_ C) ⊗ₘ mapWord g v') ≫ (λ_ (wordObj obj' v')).hom
          simp
        | cons y u' ih =>
          change ((α_ _ _ _).hom ≫ obj y ◁ (appendIso obj u' v').inv) ≫
              (g y ⊗ₘ mapWord g (u' ++ v')) =
            ((g y ⊗ₘ mapWord g u') ⊗ₘ mapWord g v') ≫
              (α_ _ _ _).hom ≫ obj' y ◁ (appendIso obj' u' v').inv
          rw [Category.assoc, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom,
            Category.id_comp, ih, associator_naturality_assoc, tensorHom_comp_tensorHom,
            Category.comp_id]
      change (cup a ≫ obj a ◁ ((ρ_ (obj (σ a))).inv ≫ obj (σ a) ◁ f₂ ≫
          (λ_ (obj (σ a) ⊗ wordObj obj v)).inv ≫ f₁ ▷ (obj (σ a) ⊗ wordObj obj v) ≫
            (appendIso obj u (σ a :: v)).inv)) ≫ (g a ⊗ₘ mapWord g (u ++ σ a :: v)) = _
      simp only [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
        Category.comp_id]
      refine congrArg (fun k => cup a ≫ (g a ⊗ₘ k)) ?_
      rw [happ]
      simp only [id_tensorHom]
      exact arch_map (g (σ a)) f₂ (mapWord g v) f₁ (mapWord g u) _
    rw [key]
    simp only [List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | rfl | hx
    · rw [reassoc_of% hx₁, Limits.zero_comp]
    · simp [ih₁ hx hx₁ hx₂]
    · rw [hσ a] at hx₂
      rw [reassoc_of% hx₂, Limits.zero_comp]
    · simp [ih₂ hx hx₁ hx₂]

end LatticeConjectures.Modular
