/-
The middle associator of a bimodule category and morphisms out of tensor products.
-/
import Canon.TensorCat.Bimodule

/-!
# The middle associator of a bimodule category

Compatibilities of the middle associator `(c ⊙ₗ m) ⊙ᵣ d ≅ c ⊙ₗ (m ⊙ᵣ d)` with morphisms out of a
tensor product or out of a unit object that act on one side.

* `Published2.MiddleAssociator.naturality_left`, `naturality_middle`, `naturality_right`, and the
  same for the inverse.
* `Published2.MiddleAssociator.tensor_right`, `tensor_left`, `unit_right`, `unit_left`.
-/

namespace Published2.MiddleAssociator

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction TensorCat
  BimoduleCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u} [Category.{v} D]
  [MonoidalCategory D] {M : Type u} [Category.{v} M] [MonoidalLeftAction C M]
  [MonoidalRightAction D M] [BimoduleCategory C D M]

/-- The middle associator is natural in the left argument. -/
theorem naturality_left {c c' : C} (f : c ⟶ c') (m : M) (d : D) :
    (f ⊵ₗ m) ⊵ᵣ d ≫ (middleAssocIso c' m d).hom =
      (middleAssocIso c m d).hom ≫ f ⊵ₗ (m ⊙ᵣ d) := by
  simpa using middleAssocIso_hom_naturality f (𝟙 m) (𝟙 d)

/-- The middle associator is natural in the middle argument. -/
theorem naturality_middle (c : C) {m m' : M} (g : m ⟶ m') (d : D) :
    (c ⊴ₗ g) ⊵ᵣ d ≫ (middleAssocIso c m' d).hom =
      (middleAssocIso c m d).hom ≫ c ⊴ₗ (g ⊵ᵣ d) := by
  simpa using middleAssocIso_hom_naturality (𝟙 c) g (𝟙 d)

/-- The middle associator is natural in the right argument. -/
theorem naturality_right (c : C) (m : M) {d d' : D} (h : d ⟶ d') :
    (c ⊙ₗ m) ⊴ᵣ h ≫ (middleAssocIso c m d').hom =
      (middleAssocIso c m d).hom ≫ c ⊴ₗ (m ⊴ᵣ h) := by
  simpa using middleAssocIso_hom_naturality (𝟙 c) (𝟙 m) h

/-- The inverse of the middle associator is natural in the left argument. -/
@[reassoc]
theorem inv_naturality_left {c c' : C} (f : c ⟶ c') (m : M) (d : D) :
    f ⊵ₗ (m ⊙ᵣ d) ≫ (middleAssocIso c' m d).inv = (middleAssocIso c m d).inv ≫ (f ⊵ₗ m) ⊵ᵣ d := by
  rw [Iso.comp_inv_eq, Category.assoc, naturality_left, Iso.inv_hom_id_assoc]

/-- The inverse of the middle associator is natural in the middle argument. -/
@[reassoc]
theorem inv_naturality_middle (c : C) {m m' : M} (g : m ⟶ m') (d : D) :
    c ⊴ₗ (g ⊵ᵣ d) ≫ (middleAssocIso c m' d).inv = (middleAssocIso c m d).inv ≫ (c ⊴ₗ g) ⊵ᵣ d := by
  rw [Iso.comp_inv_eq, Category.assoc, naturality_middle, Iso.inv_hom_id_assoc]

/-- The inverse of the middle associator is natural in the right argument. -/
@[reassoc]
theorem inv_naturality_right (c : C) (m : M) {d d' : D} (h : d ⟶ d') :
    c ⊴ₗ (m ⊴ᵣ h) ≫ (middleAssocIso c m d').inv = (middleAssocIso c m d).inv ≫ (c ⊙ₗ m) ⊴ᵣ h := by
  rw [Iso.comp_inv_eq, Category.assoc, naturality_right, Iso.inv_hom_id_assoc]

/-- The pentagon of the inverse of the middle associator with the associator of the right action. -/
@[reassoc]
theorem inv_pentagon_right (c : C) (m : M) (d d' : D) :
    c ⊴ₗ (αᵣ m d d').inv ≫ (middleAssocIso c m (d ⊗ d')).inv =
      (middleAssocIso c (m ⊙ᵣ d) d').inv ≫ (middleAssocIso c m d).inv ⊵ᵣ d' ≫
        (αᵣ (c ⊙ₗ m) d d').inv := by
  rw [← cancel_mono ((middleAssocIso c m (d ⊗ d')).hom ≫ c ⊴ₗ (αᵣ m d d').hom), Category.assoc,
    Iso.inv_hom_id_assoc, MonoidalLeftAction.actionHomRight_inv_hom, pentagon_right]
  simp

/-- The triangle of the inverse of the middle associator with the unitor of the right action. -/
@[reassoc]
theorem inv_triangle_right (c : C) (m : M) :
    c ⊴ₗ (ρᵣ m).inv ≫ (middleAssocIso c m (𝟙_ D)).inv = (ρᵣ (c ⊙ₗ m)).inv := by
  rw [← cancel_mono ((middleAssocIso c m (𝟙_ D)).hom ≫ c ⊴ₗ (ρᵣ m).hom), Category.assoc,
    Iso.inv_hom_id_assoc, MonoidalLeftAction.actionHomRight_inv_hom, triangle_right,
    Iso.inv_hom_id]

/-- The middle associator and a morphism out of a tensor product that acts on the right. -/
theorem tensor_right (c : C) (m : M) {d d' e : D} (h : d ⊗ d' ⟶ e) :
    ((αᵣ (c ⊙ₗ m) d d').inv ≫ (c ⊙ₗ m) ⊴ᵣ h) ≫ (middleAssocIso c m e).hom =
      ((middleAssocIso c m d).hom ⊵ᵣ d' ≫ (middleAssocIso c (m ⊙ᵣ d) d').hom) ≫
        c ⊴ₗ ((αᵣ m d d').inv ≫ m ⊴ᵣ h) := by
  rw [Category.assoc, naturality_right, MonoidalLeftAction.actionHomRight_comp, ← Category.assoc,
    ← Category.assoc]
  congr 1
  rw [Iso.inv_comp_eq, ← cancel_mono (c ⊴ₗ (αᵣ m d d').hom), pentagon_right]
  simp only [Category.assoc, MonoidalLeftAction.actionHomRight_inv_hom, Category.comp_id]

/-- The middle associator and a morphism out of a tensor product that acts on the left. -/
theorem tensor_left {c c' e : C} (h : c ⊗ c' ⟶ e) (m : M) (d : D) :
    ((αₗ c c' m).inv ≫ h ⊵ₗ m) ⊵ᵣ d ≫ (middleAssocIso e m d).hom =
      ((middleAssocIso c (c' ⊙ₗ m) d).hom ≫ c ⊴ₗ (middleAssocIso c' m d).hom) ≫
        (αₗ c c' (m ⊙ᵣ d)).inv ≫ h ⊵ₗ (m ⊙ᵣ d) := by
  rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc, naturality_left, ← Category.assoc,
    ← Category.assoc]
  congr 1
  rw [Iso.eq_comp_inv, Category.assoc, ← pentagon_left,
    MonoidalRightAction.inv_hom_actionHomLeft_assoc]

/-- The middle associator and a morphism out of the unit object that acts on the right. -/
theorem unit_right (c : C) (m : M) {e : D} (h : 𝟙_ D ⟶ e) :
    ((ρᵣ (c ⊙ₗ m)).inv ≫ (c ⊙ₗ m) ⊴ᵣ h) ≫ (middleAssocIso c m e).hom =
      c ⊴ₗ ((ρᵣ m).inv ≫ m ⊴ᵣ h) := by
  rw [Category.assoc, naturality_right, MonoidalLeftAction.actionHomRight_comp, ← Category.assoc]
  congr 1
  rw [Iso.inv_comp_eq, ← triangle_right, Category.assoc, ← MonoidalLeftAction.actionHomRight_comp,
    Iso.hom_inv_id, MonoidalLeftAction.actionHomRight_id, Category.comp_id]

/-- The middle associator and a morphism out of the unit object that acts on the left. -/
theorem unit_left {e : C} (h : 𝟙_ C ⟶ e) (m : M) (d : D) :
    ((λₗ m).inv ≫ h ⊵ₗ m) ⊵ᵣ d ≫ (middleAssocIso e m d).hom =
      (λₗ (m ⊙ᵣ d)).inv ≫ h ⊵ₗ (m ⊙ᵣ d) := by
  rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc, naturality_left, ← Category.assoc]
  congr 1
  rw [← cancel_mono (λₗ (m ⊙ᵣ d)).hom, Category.assoc, triangle_left,
    ← MonoidalRightAction.comp_actionHomLeft, Iso.inv_hom_id,
    MonoidalRightAction.id_actionHomLeft, Iso.inv_hom_id]

end Published2.MiddleAssociator
