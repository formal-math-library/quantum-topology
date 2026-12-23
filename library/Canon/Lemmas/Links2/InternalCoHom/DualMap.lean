/-
Functoriality of the internal co-Homs that are given by duals.
-/
import Canon.Lemmas.Links2.ModuleCategory.Expansion
import Canon.Lemmas.Links2.ModuleCategory.MiddleAssociator
import Canon.Published2.ModuleCategory.InternalCoHom.Dual

/-!
# Functoriality of internal co-Homs and duals

Let `b'` be a left dual of an object `b` of `B`, and `a'` one of an object `a` of `A`. The
isomorphisms `⟨X ⊙ᵣ b', Y⟩ ≅ b ⊗ ⟨X, Y⟩` and `⟨a' ⊙ₗ X, Y⟩ ≅ ⟨X, a ⊙ₗ Y⟩` of internal co-Homs are
natural in all variables and compatible with tensor products and unit objects.

* `Published2.InternalCoHom.map_comp_tensorLeftIso_hom`, `map_comp_actLeftIso_hom`: naturality.
* `Published2.InternalCoHom.tensorLeftIso_associator`, `actLeftIso_associator`: tensor products.
* `Published2.InternalCoHom.tensorLeftIso_unitor`, `actLeftIso_unitor`: unit objects.
-/

namespace Published2.InternalCoHom

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction
open TensorCat.BimoduleCategory

section Right

universe v₁ u₁ v₂ u₂

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] {M : Type u₂} [Category.{v₂} M]
  [MonoidalRightAction B M]

/-- The coevaluation of `b ⊗ ⟨X, Y⟩` as an internal co-Hom `⟨X ⊙ᵣ b', Y⟩`. -/
theorem coev_tensorLeft {X Y : M} (h : InternalCoHom B X Y) (b b' : B) [ExactPairing b' b] :
    (h.tensorLeft b b').coev =
      h.coev ≫ X ⊴ᵣ Expansion.left (η_ b' b) h.obj ≫ (αᵣ X b' (b ⊗ h.obj)).hom := by
  change h.homEquiv _ ((λ_ h.obj).inv ≫ η_ b' b ▷ h.obj ≫ (α_ b' b h.obj).hom ≫ b' ◁ 𝟙 _) ≫
    (αᵣ X b' (b ⊗ h.obj)).hom = _
  rw [h.homEquiv_eq, MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.assoc]
  rfl

/-- The tensor product of a morphism `g` of `B` and an induced morphism of internal co-Homs is
induced by the mate of `g`. -/
theorem tensorHom_map {X₁ X₂ Y₁ Y₂ : M} {b₁ b₂ b₁' b₂' : B} [ExactPairing b₁' b₁]
    [ExactPairing b₂' b₂] (h₁ : InternalCoHom B X₂ Y₁) (h₂ : InternalCoHom B X₁ Y₂) (f : X₁ ⟶ X₂)
    (k : Y₁ ⟶ Y₂) (g : b₁ ⟶ b₂) (g' : b₂' ⟶ b₁')
    (hg : η_ b₂' b₂ ≫ g' ▷ b₂ = η_ b₁' b₁ ≫ b₁' ◁ g) :
    g ⊗ₘ map h₁ h₂ f k = map (h₁.tensorLeft b₁ b₁') (h₂.tensorLeft b₂ b₂') (f ⊙ᵣₘ g') k := by
  refine (h₁.tensorLeft b₁ b₁').hom_ext (Eq.trans ?_ (coev_map (h₁.tensorLeft b₁ b₁')
    (h₂.tensorLeft b₂ b₂') (f ⊙ᵣₘ g') k).symm)
  rw [coev_tensorLeft, coev_tensorLeft]
  change (h₁.coev ≫ X₂ ⊴ᵣ _ ≫ (αᵣ X₂ b₁' (b₁ ⊗ h₁.obj)).hom) ≫
      (X₂ ⊙ᵣ b₁') ⊴ᵣ (g ⊗ₘ map h₁ h₂ f k) =
    k ≫ (h₂.coev ≫ X₁ ⊴ᵣ _ ≫ (αᵣ X₁ b₂' (b₂ ⊗ h₂.obj)).hom) ≫ (f ⊙ᵣₘ g') ⊵ᵣ (b₂ ⊗ h₂.obj)
  have e₁ : (αᵣ X₂ b₁' (b₁ ⊗ h₁.obj)).hom ≫ (X₂ ⊙ᵣ b₁') ⊴ᵣ (g ⊗ₘ map h₁ h₂ f k) =
      X₂ ⊴ᵣ (b₁' ◁ (g ⊗ₘ map h₁ h₂ f k)) ≫ (αᵣ X₂ b₁' (b₂ ⊗ h₂.obj)).hom := by
    rw [MonoidalRightAction.action_actionHomRight]
    simp
  have e₂ : (αᵣ X₁ b₂' (b₂ ⊗ h₂.obj)).hom ≫ (f ⊙ᵣₘ g') ⊵ᵣ (b₂ ⊗ h₂.obj) =
      f ⊵ᵣ (b₂' ⊗ b₂ ⊗ h₂.obj) ≫ X₂ ⊴ᵣ (g' ▷ (b₂ ⊗ h₂.obj)) ≫
        (αᵣ X₂ b₁' (b₂ ⊗ h₂.obj)).hom := by
    rw [← MonoidalRightAction.actionHom_id, ← MonoidalRightAction.actionAssocIso_hom_naturality,
      tensorHom_id, MonoidalRightAction.actionHom_def, Category.assoc]
  have e₃ : Expansion.left (η_ b₁' b₁) h₁.obj ≫ b₁' ◁ (g ⊗ₘ map h₁ h₂ f k) =
      map h₁ h₂ f k ≫ Expansion.left (η_ b₂' b₂) h₂.obj ≫ g' ▷ (b₂ ⊗ h₂.obj) := by
    have e₄ := Expansion.left_naturality_assoc (η_ b₁' b₁) (map h₁ h₂ f k) (b₁' ◁ g ▷ h₂.obj)
    have e₅ := Expansion.left_mate _ _ g' g hg h₂.obj
    refine Eq.trans ?_ (e₄.symm.trans (congrArg (_ ≫ ·) e₅.symm))
    rw [tensorHom_def', MonoidalCategory.whiskerLeft_comp]
    rfl
  rw [Category.assoc, Category.assoc, e₁, ← MonoidalRightAction.actionHomRight_comp_assoc, e₃,
    MonoidalRightAction.actionHomRight_comp_assoc, coev_map_assoc, Category.assoc, Category.assoc,
    e₂, MonoidalRightAction.actionHomRight_comp_assoc,
    MonoidalRightAction.action_exchange_assoc]

/-- The associator of `B` at `⟨X, Y⟩` is induced by the associator of the action, for the tensor
product `d' ⊗ b'` of two left duals and a left dual `z` of `b ⊗ d` with a morphism `s : d' ⊗ b' ⟶ z`
that respects the coevaluations. -/
private theorem map_tensorLeft_associator {X Y : M} {b d b' d' z : B} [ExactPairing b' b]
    [ExactPairing d' d] [ExactPairing z (b ⊗ d)] (h : InternalCoHom B X Y) (s : d' ⊗ b' ⟶ z)
    (hs : η_ (d' ⊗ b') (b ⊗ d) ≫ s ▷ (b ⊗ d) = η_ z (b ⊗ d)) :
    map (h.tensorLeft (b ⊗ d) z) ((h.tensorLeft d d').tensorLeft b b')
      ((αᵣ X d' b').inv ≫ X ⊴ᵣ s) (𝟙 Y) = (α_ b d h.obj).hom := by
  have e₁ : map (h.tensorLeft (b ⊗ d) z) (h.tensorLeft (b ⊗ d) (d' ⊗ b')) (X ⊴ᵣ s) (𝟙 Y) =
      𝟙 ((b ⊗ d) ⊗ h.obj) := by
    have e := tensorHom_map h h (𝟙 X) (𝟙 Y) (𝟙 (b ⊗ d)) s (by
      rw [hs, MonoidalCategory.whiskerLeft_id, Category.comp_id])
    rw [MonoidalRightAction.id_actionHom, map_id, id_tensorHom_id] at e
    exact e.symm
  have e₂ : map (h.tensorLeft (b ⊗ d) (d' ⊗ b')) ((h.tensorLeft d d').tensorLeft b b')
      (αᵣ X d' b').inv (𝟙 Y) = (α_ b d h.obj).hom := by
    refine (h.tensorLeft (b ⊗ d) (d' ⊗ b')).hom_ext ((coev_map _ _ _ _).trans ?_)
    rw [coev_tensorLeft, coev_tensorLeft, coev_tensorLeft]
    change 𝟙 Y ≫ ((h.coev ≫ X ⊴ᵣ _ ≫ (αᵣ X d' (d ⊗ h.obj)).hom) ≫
      (X ⊙ᵣ d') ⊴ᵣ Expansion.left (η_ b' b) (d ⊗ h.obj) ≫
        (αᵣ (X ⊙ᵣ d') b' (b ⊗ d ⊗ h.obj)).hom) ≫ (αᵣ X d' b').inv ⊵ᵣ (b ⊗ d ⊗ h.obj) =
      (h.coev ≫ X ⊴ᵣ _ ≫ (αᵣ X (d' ⊗ b') ((b ⊗ d) ⊗ h.obj)).hom) ≫
        (X ⊙ᵣ (d' ⊗ b')) ⊴ᵣ (α_ b d h.obj).hom
    have e₃ : (αᵣ X d' (d ⊗ h.obj)).hom ≫
        (X ⊙ᵣ d') ⊴ᵣ Expansion.left (η_ b' b) (d ⊗ h.obj) =
          X ⊴ᵣ (d' ◁ Expansion.left (η_ b' b) (d ⊗ h.obj)) ≫
            (αᵣ X d' (b' ⊗ b ⊗ d ⊗ h.obj)).hom := by
      rw [MonoidalRightAction.action_actionHomRight]
      simp
    have e₄ : (αᵣ X (d' ⊗ b') ((b ⊗ d) ⊗ h.obj)).hom ≫
        (X ⊙ᵣ (d' ⊗ b')) ⊴ᵣ (α_ b d h.obj).hom =
          X ⊴ᵣ ((d' ⊗ b') ◁ (α_ b d h.obj).hom) ≫
            (αᵣ X (d' ⊗ b') (b ⊗ d ⊗ h.obj)).hom := by
      rw [MonoidalRightAction.action_actionHomRight]
      simp
    have e₅ : Expansion.left (η_ d' d) h.obj ≫ d' ◁ Expansion.left (η_ b' b) (d ⊗ h.obj) =
        Expansion.left (η_ (d' ⊗ b') (b ⊗ d)) h.obj ≫ (d' ⊗ b') ◁ (α_ b d h.obj).hom ≫
          (α_ d' b' (b ⊗ d ⊗ h.obj)).hom :=
      Expansion.left_tensor h.obj
    simp only [Category.id_comp, Category.assoc]
    rw [reassoc_of% e₃, e₄, ← MonoidalRightAction.actionHomRight_comp_assoc, e₅,
      MonoidalRightAction.actionHomRight_comp_assoc, MonoidalRightAction.actionHomRight_comp_assoc,
      MonoidalRightAction.actionHom_associator_assoc, MonoidalRightAction.hom_inv_actionHomLeft,
      Category.comp_id]
  have e₃ := map_comp_map (h.tensorLeft (b ⊗ d) z) (h.tensorLeft (b ⊗ d) (d' ⊗ b'))
    ((h.tensorLeft d d').tensorLeft b b') (αᵣ X d' b').inv (X ⊴ᵣ s) (𝟙 Y) (𝟙 Y)
  rw [e₁, e₂, Category.comp_id] at e₃
  exact e₃.symm.trans (Category.id_comp _)

/-- The left unitor of `B` at `⟨X, Y⟩` is induced by the unitor of the action, for a left dual `z`
of the unit object with a morphism `s : 𝟙_ B ⟶ z` that respects the coevaluations. -/
private theorem map_tensorLeft_unitor {X Y : M} {z : B} [ExactPairing z (𝟙_ B)]
    (h : InternalCoHom B X Y) (s : 𝟙_ B ⟶ z) (hs : η_ (𝟙_ B) (𝟙_ B) ≫ s ▷ 𝟙_ B = η_ z (𝟙_ B)) :
    map (h.tensorLeft (𝟙_ B) z) h ((ρᵣ X).inv ≫ X ⊴ᵣ s) (𝟙 Y) = (λ_ h.obj).hom := by
  have e₁ : map (h.tensorLeft (𝟙_ B) z) (h.tensorLeft (𝟙_ B) (𝟙_ B)) (X ⊴ᵣ s) (𝟙 Y) =
      𝟙 (𝟙_ B ⊗ h.obj) := by
    have e := tensorHom_map h h (𝟙 X) (𝟙 Y) (𝟙 (𝟙_ B)) s (by
      rw [hs, MonoidalCategory.whiskerLeft_id, Category.comp_id])
    rw [MonoidalRightAction.id_actionHom, map_id, id_tensorHom_id] at e
    exact e.symm
  have e₂ : map (h.tensorLeft (𝟙_ B) (𝟙_ B)) h (ρᵣ X).inv (𝟙 Y) = (λ_ h.obj).hom := by
    refine (h.tensorLeft (𝟙_ B) (𝟙_ B)).hom_ext ((coev_map _ _ _ _).trans ?_)
    rw [coev_tensorLeft]
    change 𝟙 Y ≫ h.coev ≫ (ρᵣ X).inv ⊵ᵣ h.obj =
      (h.coev ≫ X ⊴ᵣ _ ≫ (αᵣ X (𝟙_ B) (𝟙_ B ⊗ h.obj)).hom) ≫ (X ⊙ᵣ 𝟙_ B) ⊴ᵣ (λ_ h.obj).hom
    have e₃ : (αᵣ X (𝟙_ B) (𝟙_ B ⊗ h.obj)).hom ≫ (X ⊙ᵣ 𝟙_ B) ⊴ᵣ (λ_ h.obj).hom =
        X ⊴ᵣ (𝟙_ B ◁ (λ_ h.obj).hom) ≫ (αᵣ X (𝟙_ B) h.obj).hom := by
      rw [MonoidalRightAction.action_actionHomRight]
      simp
    have e₄ : Expansion.left (η_ (𝟙_ B) (𝟙_ B)) h.obj ≫ 𝟙_ B ◁ (λ_ h.obj).hom = (λ_ h.obj).inv :=
      Expansion.left_unit h.obj
    have e₅ : X ⊴ᵣ (λ_ h.obj).inv ≫ (αᵣ X (𝟙_ B) h.obj).hom = (ρᵣ X).inv ⊵ᵣ h.obj := by
      rw [← cancel_mono ((ρᵣ X).hom ⊵ᵣ h.obj), Category.assoc,
        ← MonoidalRightAction.actionHom_leftUnitor, MonoidalRightAction.actionHomRight_inv_hom,
        MonoidalRightAction.inv_hom_actionHomLeft]
    rw [Category.id_comp, Category.assoc, Category.assoc, e₃,
      ← MonoidalRightAction.actionHomRight_comp_assoc, e₄, e₅]
  have e₃ := map_comp_map (h.tensorLeft (𝟙_ B) z) (h.tensorLeft (𝟙_ B) (𝟙_ B)) h (ρᵣ X).inv
    (X ⊴ᵣ s) (𝟙 Y) (𝟙 Y)
  rw [e₁, e₂, Category.comp_id] at e₃
  exact e₃.symm.trans (Category.id_comp _)

/-- The isomorphisms `⟨X ⊙ᵣ b', Y⟩ ≅ b ⊗ ⟨X, Y⟩` are natural in `X`, `Y` and `b`. -/
theorem map_comp_tensorLeftIso_hom {X₁ X₂ Y₁ Y₂ : M} {b₁ b₂ b₁' b₂' : B} [ExactPairing b₁' b₁]
    [ExactPairing b₂' b₂] (h₁ : InternalCoHom B X₂ Y₁) (h₂ : InternalCoHom B X₁ Y₂)
    (k₁ : InternalCoHom B (X₂ ⊙ᵣ b₁') Y₁) (k₂ : InternalCoHom B (X₁ ⊙ᵣ b₂') Y₂) (f : X₁ ⟶ X₂)
    (p : Y₁ ⟶ Y₂) (g : b₁ ⟶ b₂) (g' : b₂' ⟶ b₁')
    (hg : η_ b₂' b₂ ≫ g' ▷ b₂ = η_ b₁' b₁ ≫ b₁' ◁ g) :
    map k₁ k₂ (f ⊙ᵣₘ g') p ≫ (h₂.tensorLeftIso b₂ k₂).hom =
      (h₁.tensorLeftIso b₁ k₁).hom ≫ (g ⊗ₘ map h₁ h₂ f p) := by
  rw [tensorHom_map h₁ h₂ f p g g' hg]
  exact (map_comp_map _ _ _ _ _ _ _).trans (Eq.trans (by simp) (map_comp_map _ _ _ _ _ _ _).symm)

/-- The isomorphisms `⟨X ⊙ᵣ b', Y⟩ ≅ b ⊗ ⟨X, Y⟩` are compatible with tensor products, for a left
dual `z` of `b ⊗ d` with a morphism `s : d' ⊗ b' ⟶ z` that respects the coevaluations. -/
theorem tensorLeftIso_associator {X Y : M} {b d b' d' z : B} [ExactPairing b' b]
    [ExactPairing d' d] [ExactPairing z (b ⊗ d)] (h : InternalCoHom B X Y)
    (k : InternalCoHom B (X ⊙ᵣ d') Y) (k' : InternalCoHom B ((X ⊙ᵣ d') ⊙ᵣ b') Y)
    (l : InternalCoHom B (X ⊙ᵣ z) Y) (s : d' ⊗ b' ⟶ z)
    (hs : η_ (d' ⊗ b') (b ⊗ d) ≫ s ▷ (b ⊗ d) = η_ z (b ⊗ d)) :
    (h.tensorLeftIso (b ⊗ d) l).hom ≫ (α_ b d h.obj).hom =
      map l k' ((αᵣ X d' b').inv ≫ X ⊴ᵣ s) (𝟙 Y) ≫ (k.tensorLeftIso b k').hom ≫
        b ◁ (h.tensorLeftIso d k).hom := by
  have e : b ◁ (h.tensorLeftIso d k).hom = map (k.tensorLeft b b')
      ((h.tensorLeft d d').tensorLeft b b') (𝟙 _) (𝟙 Y) := by
    have e := tensorHom_map k (h.tensorLeft d d') (𝟙 _) (𝟙 Y) (𝟙 b) (𝟙 b') (by simp)
    rw [id_tensorHom, MonoidalRightAction.actionHom_id, MonoidalRightAction.id_actionHomLeft] at e
    exact e
  rw [← map_tensorLeft_associator h s hs, e]
  refine (map_comp_map _ _ _ _ _ _ _).trans (Eq.trans ?_ (congrArg (_ ≫ ·)
    (map_comp_map _ _ _ _ _ _ _)).symm)
  exact Eq.trans (by simp) (map_comp_map _ _ _ _ _ _ _).symm

/-- The isomorphisms `⟨X ⊙ᵣ b', Y⟩ ≅ b ⊗ ⟨X, Y⟩` are compatible with the unit object, for a left
dual `z` of it with a morphism `s : 𝟙_ B ⟶ z` that respects the coevaluations. -/
theorem tensorLeftIso_unitor {X Y : M} {z : B} [ExactPairing z (𝟙_ B)] (h : InternalCoHom B X Y)
    (k : InternalCoHom B (X ⊙ᵣ z) Y) (s : 𝟙_ B ⟶ z)
    (hs : η_ (𝟙_ B) (𝟙_ B) ≫ s ▷ 𝟙_ B = η_ z (𝟙_ B)) :
    (h.tensorLeftIso (𝟙_ B) k).hom ≫ (λ_ h.obj).hom =
      map k h ((ρᵣ X).inv ≫ X ⊴ᵣ s) (𝟙 Y) := by
  rw [← map_tensorLeft_unitor h s hs]
  exact (map_comp_map _ _ _ _ _ _ _).trans (by simp)

end Right

section Bimodule

universe v u

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {B : Type u} [Category.{v} B]
  [MonoidalCategory B] {M : Type u} [Category.{v} M] [MonoidalLeftAction A M]
  [MonoidalRightAction B M] [TensorCat.BimoduleCategory A B M]

/-- The coevaluation of `⟨X, a ⊙ₗ Y⟩` as an internal co-Hom `⟨a' ⊙ₗ X, Y⟩`. -/
theorem coev_actLeft {X Y : M} {a : A} (h : InternalCoHom B X (a ⊙ₗ Y)) (a' : A)
    [ExactPairing a' a] :
    (h.actLeft a').coev =
      Expansion.left (η_ a' a) Y ≫ a' ⊴ₗ h.coev ≫ (middleAssocIso a' X h.obj).inv :=
  Category.assoc _ _ _

/-- The morphism induced by the action of a morphism `g` of `A` is induced by the mate of `g`. -/
theorem map_actHom {X₁ X₂ Y₁ Y₂ : M} {a₁ a₂ a₁' a₂' : A} [ExactPairing a₁' a₁]
    [ExactPairing a₂' a₂] (h₁ : InternalCoHom B X₂ (a₁ ⊙ₗ Y₁)) (h₂ : InternalCoHom B X₁ (a₂ ⊙ₗ Y₂))
    (f : X₁ ⟶ X₂) (k : Y₁ ⟶ Y₂) (g : a₁ ⟶ a₂) (g' : a₂' ⟶ a₁')
    (hg : η_ a₂' a₂ ≫ g' ▷ a₂ = η_ a₁' a₁ ≫ a₁' ◁ g) :
    map h₁ h₂ f (g ⊙ₗₘ k) = map (h₁.actLeft a₁') (h₂.actLeft a₂') (g' ⊙ₗₘ f) k := by
  refine (h₁.actLeft a₁').hom_ext (Eq.trans ?_ (coev_map (h₁.actLeft a₁') (h₂.actLeft a₂')
    (g' ⊙ₗₘ f) k).symm)
  rw [coev_actLeft, coev_actLeft]
  have e₁ : (g' ⊙ₗₘ f) ⊵ᵣ h₂.obj = (a₂' ⊴ₗ f) ⊵ᵣ h₂.obj ≫ (g' ⊵ₗ X₂) ⊵ᵣ h₂.obj := by
    rw [MonoidalLeftAction.actionHom_def', MonoidalRightAction.comp_actionHomLeft]
  have e₂ := congrArg (a₁' ⊴ₗ ·) (coev_map h₁ h₂ f (g ⊙ₗₘ k))
  simp only [MonoidalLeftAction.actionHomRight_comp] at e₂
  change (_ ≫ _ ≫ (middleAssocIso a₁' X₂ h₁.obj).inv) ≫ (a₁' ⊙ₗ X₂) ⊴ᵣ map h₁ h₂ f (g ⊙ₗₘ k) =
    k ≫ (_ ≫ _ ≫ (middleAssocIso a₂' X₁ h₂.obj).inv) ≫ (g' ⊙ₗₘ f) ⊵ᵣ h₂.obj
  simp only [Category.assoc]
  rw [e₁, ← MiddleAssociator.inv_naturality_middle_assoc, ← MiddleAssociator.inv_naturality_left,
    ← MiddleAssociator.inv_naturality_right, reassoc_of% e₂,
    MonoidalLeftAction.action_exchange_assoc, MonoidalLeftAction.action_exchange_assoc,
    Expansion.left_mate_assoc _ _ g' g hg, Expansion.left_naturality_assoc,
    MonoidalLeftAction.actionHom_def', MonoidalLeftAction.actionHomRight_comp_assoc]

/-- The morphism induced by the associator of the left action is induced by the associator on the
left duals, for the tensor product `d' ⊗ a'` of two left duals and a left dual `z` of `a ⊗ d` with a
morphism `s : d' ⊗ a' ⟶ z` that respects the coevaluations. -/
private theorem map_actLeft_associator {X Y : M} {a d a' d' z : A} [ExactPairing a' a]
    [ExactPairing d' d] [ExactPairing z (a ⊗ d)] (h : InternalCoHom B X ((a ⊗ d) ⊙ₗ Y))
    (h' : InternalCoHom B X (a ⊙ₗ (d ⊙ₗ Y))) (s : d' ⊗ a' ⟶ z)
    (hs : η_ (d' ⊗ a') (a ⊗ d) ≫ s ▷ (a ⊗ d) = η_ z (a ⊗ d)) :
    map (h.actLeft z) ((h'.actLeft a').actLeft d') ((αₗ d' a' X).inv ≫ s ⊵ₗ X) (𝟙 Y) =
      map h h' (𝟙 X) (αₗ a d Y).hom := by
  have e₁ : map (h.actLeft z) (h.actLeft (d' ⊗ a')) (s ⊵ₗ X) (𝟙 Y) = 𝟙 h.obj := by
    have e := map_actHom h h (𝟙 X) (𝟙 Y) (𝟙 (a ⊗ d)) s (by
      rw [hs, MonoidalCategory.whiskerLeft_id, Category.comp_id])
    rw [MonoidalLeftAction.actionHom_id, MonoidalLeftAction.actionHom_id,
      MonoidalLeftAction.id_actionHomLeft, map_id] at e
    exact e.symm
  have e₂ : map (h.actLeft (d' ⊗ a')) ((h'.actLeft a').actLeft d') (αₗ d' a' X).inv (𝟙 Y) =
      map h h' (𝟙 X) (αₗ a d Y).hom := by
    refine (h.actLeft (d' ⊗ a')).hom_ext ((coev_map _ _ _ _).trans ?_)
    rw [coev_actLeft, coev_actLeft, coev_actLeft]
    have e₃ := congrArg ((d' ⊗ a') ⊴ₗ ·) (coev_map h h' (𝟙 X) (αₗ a d Y).hom)
    have e₄ := MiddleAssociator.tensor_left (𝟙 (d' ⊗ a')) X h'.obj
    simp only [MonoidalLeftAction.actionHomRight_comp, MonoidalRightAction.id_actionHomLeft,
      MonoidalLeftAction.id_actionHomLeft, Category.comp_id, Category.assoc] at e₃ e₄
    have e₅ := Expansion.left_tensor (p := d') (q := d) (p' := a') (q' := a) Y
    change 𝟙 Y ≫ (_ ≫ d' ⊴ₗ (_ ≫ _ ≫ (middleAssocIso a' X h'.obj).inv) ≫
      (middleAssocIso d' (a' ⊙ₗ X) h'.obj).inv) ≫ (αₗ d' a' X).inv ⊵ᵣ h'.obj =
        (_ ≫ _ ≫ (middleAssocIso (d' ⊗ a') X h.obj).inv) ≫ ((d' ⊗ a') ⊙ₗ X) ⊴ᵣ map h h' _ _
    simp only [Category.id_comp, Category.assoc]
    rw [← MiddleAssociator.inv_naturality_right, reassoc_of% e₃]
    have e₆ : (middleAssocIso d' (a' ⊙ₗ X) h'.obj).inv ≫ (αₗ d' a' X).inv ⊵ᵣ h'.obj =
        d' ⊴ₗ (middleAssocIso a' X h'.obj).hom ≫ (αₗ d' a' (X ⊙ᵣ h'.obj)).inv ≫
          (middleAssocIso (d' ⊗ a') X h'.obj).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← Category.assoc, Iso.eq_comp_inv, e₄, Category.assoc]
    have e₇ : d' ⊴ₗ a' ⊴ₗ h'.coev ≫ (αₗ d' a' (X ⊙ᵣ h'.obj)).inv =
        (αₗ d' a' (a ⊙ₗ (d ⊙ₗ Y))).inv ≫ (d' ⊗ a') ⊴ₗ h'.coev := by
      rw [MonoidalLeftAction.tensor_actionHomRight, Iso.inv_hom_id_assoc]
    rw [e₆, ← MonoidalLeftAction.actionHomRight_comp_assoc]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [MonoidalLeftAction.actionHomRight_comp_assoc, reassoc_of% e₅, reassoc_of% e₇,
      Iso.hom_inv_id_assoc]
  have e₃ := map_comp_map (h.actLeft z) (h.actLeft (d' ⊗ a')) ((h'.actLeft a').actLeft d')
    (αₗ d' a' X).inv (s ⊵ₗ X) (𝟙 Y) (𝟙 Y)
  rw [e₁, e₂, Category.comp_id] at e₃
  exact e₃.symm.trans (Category.id_comp _)

/-- The morphism induced by the unitor of the left action is induced by the unitor on the first
variable, for a left dual `z` of the unit object with a morphism `s : 𝟙_ A ⟶ z` that respects the
coevaluations. -/
private theorem map_actLeft_unitor {X Y : M} {z : A} [ExactPairing z (𝟙_ A)]
    (h : InternalCoHom B X (𝟙_ A ⊙ₗ Y)) (h' : InternalCoHom B X Y) (s : 𝟙_ A ⟶ z)
    (hs : η_ (𝟙_ A) (𝟙_ A) ≫ s ▷ 𝟙_ A = η_ z (𝟙_ A)) :
    map (h.actLeft z) h' ((λₗ X).inv ≫ s ⊵ₗ X) (𝟙 Y) = map h h' (𝟙 X) (λₗ Y).hom := by
  have e₁ : map (h.actLeft z) (h.actLeft (𝟙_ A)) (s ⊵ₗ X) (𝟙 Y) = 𝟙 h.obj := by
    have e := map_actHom h h (𝟙 X) (𝟙 Y) (𝟙 (𝟙_ A)) s (by
      rw [hs, MonoidalCategory.whiskerLeft_id, Category.comp_id])
    rw [MonoidalLeftAction.actionHom_id, MonoidalLeftAction.actionHom_id,
      MonoidalLeftAction.id_actionHomLeft, map_id] at e
    exact e.symm
  have e₂ : map (h.actLeft (𝟙_ A)) h' (λₗ X).inv (𝟙 Y) = map h h' (𝟙 X) (λₗ Y).hom := by
    refine (h.actLeft (𝟙_ A)).hom_ext ((coev_map _ _ _ _).trans ?_)
    rw [coev_actLeft]
    have e₃ := congrArg (𝟙_ A ⊴ₗ ·) (coev_map h h' (𝟙 X) (λₗ Y).hom)
    have e₄ := MiddleAssociator.unit_left (𝟙 (𝟙_ A)) X h'.obj
    simp only [MonoidalLeftAction.actionHomRight_comp, MonoidalRightAction.id_actionHomLeft,
      MonoidalLeftAction.id_actionHomLeft, Category.comp_id] at e₃ e₄
    change 𝟙 Y ≫ h'.coev ≫ (λₗ X).inv ⊵ᵣ h'.obj =
      (_ ≫ _ ≫ (middleAssocIso (𝟙_ A) X h.obj).inv) ≫ (𝟙_ A ⊙ₗ X) ⊴ᵣ map h h' _ _
    simp only [Category.id_comp, Category.assoc]
    rw [← MiddleAssociator.inv_naturality_right, reassoc_of% e₃]
    rw [reassoc_of% (Expansion.left_unit Y), MonoidalLeftAction.actionUnitIso_inv_naturality_assoc,
      ← e₄, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have e₃ := map_comp_map (h.actLeft z) (h.actLeft (𝟙_ A)) h' (λₗ X).inv (s ⊵ₗ X) (𝟙 Y) (𝟙 Y)
  rw [e₁, e₂, Category.comp_id] at e₃
  exact e₃.symm.trans (Category.id_comp _)

/-- The isomorphisms `⟨a' ⊙ₗ X, Y⟩ ≅ ⟨X, a ⊙ₗ Y⟩` are natural in `X`, `Y` and `a`. -/
theorem map_comp_actLeftIso_hom {X₁ X₂ Y₁ Y₂ : M} {a₁ a₂ a₁' a₂' : A} [ExactPairing a₁' a₁]
    [ExactPairing a₂' a₂] (h₁ : InternalCoHom B (a₁' ⊙ₗ X₂) Y₁)
    (h₂ : InternalCoHom B (a₂' ⊙ₗ X₁) Y₂) (k₁ : InternalCoHom B X₂ (a₁ ⊙ₗ Y₁))
    (k₂ : InternalCoHom B X₁ (a₂ ⊙ₗ Y₂)) (f : X₁ ⟶ X₂) (p : Y₁ ⟶ Y₂) (g : a₁ ⟶ a₂)
    (g' : a₂' ⟶ a₁') (hg : η_ a₂' a₂ ≫ g' ▷ a₂ = η_ a₁' a₁ ≫ a₁' ◁ g) :
    map h₁ h₂ (g' ⊙ₗₘ f) p ≫ (actLeftIso h₂ k₂).hom =
      (actLeftIso h₁ k₁).hom ≫ map k₁ k₂ f (g ⊙ₗₘ p) := by
  rw [map_actHom k₁ k₂ f p g g' hg]
  exact (map_comp_map _ _ _ _ _ _ _).trans (Eq.trans (by simp) (map_comp_map _ _ _ _ _ _ _).symm)

/-- The isomorphisms `⟨a' ⊙ₗ X, Y⟩ ≅ ⟨X, a ⊙ₗ Y⟩` are compatible with tensor products, for a left
dual `z` of `a ⊗ d` with a morphism `s : d' ⊗ a' ⟶ z` that respects the coevaluations. -/
theorem actLeftIso_associator {X Y : M} {a d a' d' z : A} [ExactPairing a' a] [ExactPairing d' d]
    [ExactPairing z (a ⊗ d)] (h : InternalCoHom B (z ⊙ₗ X) Y)
    (h' : InternalCoHom B (d' ⊙ₗ (a' ⊙ₗ X)) Y) (k : InternalCoHom B (a' ⊙ₗ X) (d ⊙ₗ Y))
    (l : InternalCoHom B X ((a ⊗ d) ⊙ₗ Y)) (l' : InternalCoHom B X (a ⊙ₗ (d ⊙ₗ Y)))
    (s : d' ⊗ a' ⟶ z) (hs : η_ (d' ⊗ a') (a ⊗ d) ≫ s ▷ (a ⊗ d) = η_ z (a ⊗ d)) :
    map h h' ((αₗ d' a' X).inv ≫ s ⊵ₗ X) (𝟙 Y) ≫ (actLeftIso h' k).hom ≫ (actLeftIso k l').hom =
      (actLeftIso h l).hom ≫ map l l' (𝟙 X) (αₗ a d Y).hom := by
  have e : (actLeftIso k l').hom = map (k.actLeft d') ((l'.actLeft a').actLeft d') (𝟙 _) (𝟙 Y) := by
    have e := map_actHom k (l'.actLeft a') (𝟙 _) (𝟙 Y) (𝟙 d) (𝟙 d') (by simp)
    rw [MonoidalLeftAction.actionHom_id, MonoidalLeftAction.actionHom_id,
      MonoidalLeftAction.id_actionHomLeft, MonoidalLeftAction.id_actionHomLeft] at e
    exact e
  rw [← map_actLeft_associator l l' s hs, e]
  refine (congrArg (_ ≫ ·) (map_comp_map _ _ _ _ _ _ _)).trans
    ((map_comp_map _ _ _ _ _ _ _).trans (Eq.trans (by simp) (map_comp_map _ _ _ _ _ _ _).symm))

/-- The isomorphisms `⟨a' ⊙ₗ X, Y⟩ ≅ ⟨X, a ⊙ₗ Y⟩` are compatible with the unit object, for a left
dual `z` of it with a morphism `s : 𝟙_ A ⟶ z` that respects the coevaluations. -/
theorem actLeftIso_unitor {X Y : M} {z : A} [ExactPairing z (𝟙_ A)]
    (h : InternalCoHom B (z ⊙ₗ X) Y) (k : InternalCoHom B X (𝟙_ A ⊙ₗ Y)) (l : InternalCoHom B X Y)
    (s : 𝟙_ A ⟶ z) (hs : η_ (𝟙_ A) (𝟙_ A) ≫ s ▷ 𝟙_ A = η_ z (𝟙_ A)) :
    (actLeftIso h k).hom ≫ map k l (𝟙 X) (λₗ Y).hom = map h l ((λₗ X).inv ≫ s ⊵ₗ X) (𝟙 Y) := by
  rw [← map_actLeft_unitor k l s hs]
  exact (map_comp_map _ _ _ _ _ _ _).trans (by simp)

end Bimodule

end Published2.InternalCoHom
