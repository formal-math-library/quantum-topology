import Canon.TensorCat.Bimodule
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Morphisms acting on a bimodule category

Rules for composites of constraints of a bimodule category that are precomposed with the action of a
morphism `t : x' ⟶ x`: the morphism moves past a half-braiding, past the middle constraint and past
a tensor structure.
-/

namespace TensorCat.BimoduleCategory

open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u} [Category.{v} D]
  [MonoidalCategory D] {M : Type u} [Category.{v} M] [MonoidalLeftAction C M]
  [MonoidalRightAction D M]

/-- An isomorphism that carries `b'` to `b` has an inverse that carries `b` to `b'`. -/
theorem comp_whiskerLeft_inv {x' x c : C} (s : x' ≅ x) {b' : x' ⊗ c ⟶ c ⊗ x'} {b : x ⊗ c ⟶ c ⊗ x}
    (h : b' ≫ c ◁ s.hom = s.hom ▷ c ≫ b) : b ≫ c ◁ s.inv = s.inv ▷ c ≫ b' := by
  rw [← cancel_epi (s.hom ▷ c), ← reassoc_of% h]
  simp

/-- Isomorphisms compatible with the tensor structures `d` and `d'` have inverses compatible with
the inverse tensor structures `e` and `e'`. -/
theorem comp_inv_tensor {x x' y₁ y₂ y₁' y₂' : C} {d : x ⟶ y₁ ⊗ y₂} {e : y₁ ⊗ y₂ ⟶ x}
    (he : e ≫ d = 𝟙 _) {d' : x' ⟶ y₁' ⊗ y₂'} {e' : y₁' ⊗ y₂' ⟶ x'} (he' : d' ≫ e' = 𝟙 _)
    (s : x' ≅ x) (s₁ : y₁' ≅ y₁) (s₂ : y₂' ≅ y₂) (h : s.hom ≫ d = d' ≫ (s₁.hom ⊗ₘ s₂.hom)) :
    e ≫ s.inv = (s₁.inv ⊗ₘ s₂.inv) ≫ e' := by
  have h' : e ≫ s.inv ≫ d' = s₁.inv ⊗ₘ s₂.inv := by
    rw [← cancel_mono (s₁.hom ⊗ₘ s₂.hom), Category.assoc, Category.assoc, ← h, Iso.inv_hom_id_assoc,
      he]
    simp
  rw [← h', Category.assoc, Category.assoc, he', Category.comp_id]

/-- A monoidal functor, followed by its inverse tensor structure, preserves a pair of morphisms
whose composite is the identity. -/
theorem map_comp_tensor {E : Type*} [Category E] [MonoidalCategory E] (K : E ⥤ C) [K.Monoidal]
    {w x y : E} {f : w ⟶ x ⊗ y} {g : x ⊗ y ⟶ w} (h : f ≫ g = 𝟙 w) :
    (K.map f ≫ Functor.OplaxMonoidal.δ K x y) ≫ Functor.LaxMonoidal.μ K x y ≫ K.map g = 𝟙 _ := by
  rw [Category.assoc, Functor.Monoidal.δ_μ_assoc, ← K.map_comp, h, K.map_id]

/-- The action of a composite, bracketed with the morphism that follows. -/
theorem comp_actionHomLeft_comp {x y z : C} {l m n : M} (f : x ⟶ y) (g : y ⟶ z) (a : z ⊙ₗ m ⟶ n)
    (r : n ⟶ l) : (f ≫ g) ⊵ₗ m ≫ a ≫ r = f ⊵ₗ m ≫ (g ⊵ₗ m ≫ a) ≫ r := by
  simp

/-- If `t : x' ⟶ x` carries `b' : x' ⊗ c ⟶ c ⊗ x'` to `b`, then it moves past the composite
`x ⊙ₗ (c ⊙ₗ m) ≅ (x ⊗ c) ⊙ₗ m ⟶ (c ⊗ x) ⊙ₗ m ≅ c ⊙ₗ (x ⊙ₗ m)` of `b`. -/
theorem actionHomLeft_comp_exchange {x' x c : C} {m n : M} (t : x' ⟶ x) {b' : x' ⊗ c ⟶ c ⊗ x'}
    {b : x ⊗ c ⟶ c ⊗ x} (h : b' ≫ c ◁ t = t ▷ c ≫ b) (e : x ⊙ₗ m ⟶ n) :
    t ⊵ₗ (c ⊙ₗ m) ≫ (αₗ x c m).inv ≫ b ⊵ₗ m ≫ (αₗ c x m).hom ≫ c ⊴ₗ e =
      (αₗ x' c m).inv ≫ b' ⊵ₗ m ≫ (αₗ c x' m).hom ≫ c ⊴ₗ (t ⊵ₗ m ≫ e) := by
  have h' := congrArg (· ⊵ₗ m) h
  simp only [MonoidalLeftAction.comp_actionHomLeft] at h'
  rw [MonoidalLeftAction.actionHomLeft_action, MonoidalLeftAction.actionHomRight_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← reassoc_of% h', MonoidalLeftAction.whiskerLeft_actionHomLeft]
  simp

/-- If `t : x ⟶ x'` carries `b : x ⊗ c ⟶ c ⊗ x` to `b'`, then it moves past the composite
`(m ⊙ᵣ x) ⊙ᵣ c ≅ m ⊙ᵣ (x ⊗ c) ⟶ m ⊙ᵣ (c ⊗ x) ≅ (m ⊙ᵣ c) ⊙ᵣ x` of `b`. -/
theorem exchange_comp_actionHomRight {x' x c : D} {m n : M} (t : x ⟶ x') {b : x ⊗ c ⟶ c ⊗ x}
    {b' : x' ⊗ c ⟶ c ⊗ x'} (h : b ≫ c ◁ t = t ▷ c ≫ b') (e : n ⟶ m ⊙ᵣ x) :
    e ⊵ᵣ c ≫ (αᵣ m x c).inv ≫ m ⊴ᵣ b ≫ (αᵣ m c x).hom ≫ (m ⊙ᵣ c) ⊴ᵣ t =
      (e ≫ m ⊴ᵣ t) ⊵ᵣ c ≫ (αᵣ m x' c).inv ≫ m ⊴ᵣ b' ≫ (αᵣ m c x').hom := by
  have h₁ : (αᵣ m c x).hom ≫ (m ⊙ᵣ c) ⊴ᵣ t = m ⊴ᵣ (c ◁ t) ≫ (αᵣ m c x').hom := by
    rw [MonoidalRightAction.whiskerRight_actionHomLeft]
    simp
  have h₂ : (αᵣ m x c).inv ≫ m ⊴ᵣ (t ▷ c) = (m ⊴ᵣ t) ⊵ᵣ c ≫ (αᵣ m x' c).inv := by
    rw [MonoidalRightAction.actionHomRight_whiskerRight]
    simp
  rw [h₁, ← MonoidalRightAction.actionHomRight_comp_assoc, h,
    MonoidalRightAction.actionHomRight_comp_assoc, reassoc_of% h₂,
    MonoidalRightAction.comp_actionHomLeft_assoc]

/-- The action of a composite of three morphisms, bracketed with its neighbours. -/
theorem comp_actionHomRight_comp {w x y z : D} {l m n : M} (a : l ⟶ m ⊙ᵣ w) (f : w ⟶ x) (g : x ⟶ y)
    (h : y ⟶ z) (r : m ⊙ᵣ z ⟶ n) :
    a ≫ m ⊴ᵣ (f ≫ g ≫ h) ≫ r = (a ≫ m ⊴ᵣ f) ≫ m ⊴ᵣ g ≫ m ⊴ᵣ h ≫ r := by
  simp

variable [BimoduleCategory C D M]

/-- The inverse of the middle constraint is natural in the object that acts on the left. -/
theorem actionHomLeft_comp_middle_inv {x' x : C} (t : x' ⟶ x) (m : M) (d : D) :
    t ⊵ₗ (m ⊙ᵣ d) ≫ (middleAssocIso x m d).inv = (middleAssocIso x' m d).inv ≫ (t ⊵ₗ m) ⊵ᵣ d := by
  have h := middleAssocIso_hom_naturality t (𝟙 m) (𝟙 d)
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  simpa using h.symm

/-- Morphisms `t₁`, `t₂` which are carried to `t` by tensor structures `d'` and `d` move past the
action of a tensor product and the middle constraint. -/
theorem actionHomLeft_comp_tensor {x' x y₁' y₁ y₂' y₂ : C} {z : D} {m n₁ n₂ n₃ : M}
    (d' : x' ⟶ y₁' ⊗ y₂') (d : x ⟶ y₁ ⊗ y₂) (t : x' ⟶ x) (t₁ : y₁' ⟶ y₁) (t₂ : y₂' ⟶ y₂)
    (h : t ≫ d = d' ≫ (t₁ ⊗ₘ t₂)) (e₂ : y₂ ⊙ₗ m ⟶ n₂ ⊙ᵣ z) (e₁ : y₁ ⊙ₗ n₂ ⟶ n₁)
    (r : n₁ ⊙ᵣ z ⟶ n₃) :
    t ⊵ₗ m ≫ d ⊵ₗ m ≫ (αₗ y₁ y₂ m).hom ≫ y₁ ⊴ₗ e₂ ≫ (middleAssocIso y₁ n₂ z).inv ≫
        e₁ ⊵ᵣ z ≫ r =
      d' ⊵ₗ m ≫ (αₗ y₁' y₂' m).hom ≫ y₁' ⊴ₗ (t₂ ⊵ₗ m ≫ e₂) ≫
        (middleAssocIso y₁' n₂ z).inv ≫ (t₁ ⊵ₗ n₂ ≫ e₁) ⊵ᵣ z ≫ r := by
  have h1 := MonoidalLeftAction.actionAssocIso_hom_naturality t₁ t₂ (𝟙 m)
  simp only [MonoidalLeftAction.actionHom_id] at h1
  rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, h,
    MonoidalLeftAction.comp_actionHomLeft_assoc, reassoc_of% h1,
    MonoidalLeftAction.actionHom_def', Category.assoc, MonoidalLeftAction.actionHomRight_comp,
    MonoidalRightAction.comp_actionHomLeft, ← MonoidalLeftAction.action_exchange_assoc,
    reassoc_of% actionHomLeft_comp_middle_inv, Category.assoc, Category.assoc]

/-- The inverse of the middle constraint is natural in the object that acts on the right. -/
theorem actionHomRight_comp_middle_inv {x x' : D} (t : x ⟶ x') (c : C) (m : M) :
    c ⊴ₗ (m ⊴ᵣ t) ≫ (middleAssocIso c m x').inv = (middleAssocIso c m x).inv ≫ (c ⊙ₗ m) ⊴ᵣ t := by
  have h := middleAssocIso_hom_naturality (𝟙 c) (𝟙 m) t
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  simpa using h.symm

/-- Morphisms `t₁`, `t₂` which are carried to `t` by tensor structures `d` and `f ≫ g` move past the
middle constraint and the action of a tensor product. -/
theorem tensor_comp_actionHomRight {a : C} {w x x' y₁ y₁' y₂ y₂' : D} {l m n n' n'' : M}
    (d : y₁ ⊗ y₂ ⟶ x) (f : y₁' ⊗ y₂' ⟶ w) (g : w ⟶ x') (t : x ⟶ x') (t₁ : y₁ ⟶ y₁')
    (t₂ : y₂ ⟶ y₂') (h : d ≫ t = (t₁ ⊗ₘ t₂) ≫ f ≫ g) (u : n'' ⟶ n') (v : n' ⟶ a ⊙ₗ n)
    (e₂ : n ⟶ l ⊙ᵣ y₂) (e₁ : a ⊙ₗ l ⟶ m ⊙ᵣ y₁) :
    (u ≫ v ≫ a ⊴ₗ e₂ ≫ (middleAssocIso a l y₂).inv ≫ e₁ ⊵ᵣ y₂ ≫ (αᵣ m y₁ y₂).inv ≫ m ⊴ᵣ d) ≫
        m ⊴ᵣ t =
      u ≫ v ≫ a ⊴ₗ (e₂ ≫ l ⊴ᵣ t₂) ≫ (middleAssocIso a l y₂').inv ≫ (e₁ ≫ m ⊴ᵣ t₁) ⊵ᵣ y₂' ≫
        ((αᵣ m y₁' y₂').inv ≫ m ⊴ᵣ f) ≫ m ⊴ᵣ g := by
  have h1 : (αᵣ m y₁ y₂).inv ≫ m ⊴ᵣ (t₁ ⊗ₘ t₂) =
      (m ⊴ᵣ t₁) ⊵ᵣ y₂ ≫ (m ⊙ᵣ y₁') ⊴ᵣ t₂ ≫ (αᵣ m y₁' y₂').inv := by
    have := MonoidalRightAction.actionAssocIso_inv_naturality (𝟙 m) t₁ t₂
    simp only [MonoidalRightAction.id_actionHom] at this
    rw [← this, MonoidalRightAction.actionHom_def, Category.assoc]
  simp only [Category.assoc]
  rw [← MonoidalRightAction.actionHomRight_comp, h, MonoidalRightAction.actionHomRight_comp,
    reassoc_of% h1, MonoidalLeftAction.actionHomRight_comp, MonoidalRightAction.comp_actionHomLeft]
  simp only [Category.assoc]
  rw [reassoc_of% actionHomRight_comp_middle_inv, MonoidalRightAction.action_exchange_assoc,
    MonoidalRightAction.action_exchange_assoc, MonoidalRightAction.actionHomRight_comp]

end TensorCat.BimoduleCategory
