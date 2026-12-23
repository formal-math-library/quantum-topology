/-
Coherence of the balancing of the internal Hom of a bimodule category.
-/
import Canon.Lemmas.Links2.InternalHom.Transpose
import Canon.Lemmas.Links2.ModuleCategory.Contraction
import Canon.Published2.ModuleCategory.DualBimodule

/-!
# Coherence of the balancing of the internal Hom

For a `(C, D)`-bimodule category `M` with internal Homs over `C` and left duals in `D`, the
isomorphisms `Hom(m, n ⊙ d) ≅ Hom(m ⊙ ᘁd, n)` are natural in `d` and compatible with tensor products
and with the unit object of `D`.

* `Published2.InternalHom.balancingMap`: the map with its domain and codomain.
* `Published2.InternalHom.balancingMap_mate`, `balancingMap_tensor`, `balancingMap_unit`.
-/

namespace Published2.InternalHom

open CategoryTheory MonoidalCategory MonoidalCategory.MonoidalLeftAction Opposite
  TensorCat.BimoduleCategory

open scoped MonoidalRightAction

universe v u

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] {D : Type u} [Category.{v} D]
  [MonoidalCategory D] {M : Type u} [Category.{v} M] [MonoidalLeftAction C M]
  [MonoidalRightAction D M] [TensorCat.BimoduleCategory C D M] [HasInternalHom C M]

/-- The map `Hom(m, n ⊙ y) ⟶ Hom(m ⊙ x, n)` of the balancing. -/
noncomputable def balancingMap (x y : D) [ExactPairing x y] (m n : M) :
    (internalHomFunctor C m).obj (n ⊙ᵣ y) ⟶ (internalHomFunctor C (m ⊙ᵣ x)).obj n :=
  ((balancing C M x y).hom.app (op m)).app n

@[reassoc]
theorem balancingMap_ev (x y : D) [ExactPairing x y] (m n : M) :
    balancingMap C x y m n ⊵ₗ (m ⊙ᵣ x) ≫ internalHomEv C (m ⊙ᵣ x) n =
      (middleAssocIso _ m x).inv ≫ (internalHomEv C m (n ⊙ᵣ y)) ⊵ᵣ x ≫
        Contraction.right (ε_ x y) n :=
  balancing_hom_ev C x y m n

/-- The balancing is natural in the acting object. -/
theorem balancingMap_mate {x y x' y' : D} [ExactPairing x y] [ExactPairing x' y'] (g : y ⟶ y')
    (f : x' ⟶ x) (h : g ▷ x' ≫ ε_ x' y' = y ◁ f ≫ ε_ x y) (m n : M) :
    (internalHomFunctor C m).map (n ⊴ᵣ g) ≫ balancingMap C x' y' m n =
      balancingMap C x y m n ≫ pre C (m ⊴ᵣ f) n := by
  apply hom_ext C
  rw [comp_actionHomLeft, comp_actionHomLeft, Category.assoc, Category.assoc, balancingMap_ev,
    MiddleAssociator.inv_naturality_left_assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc,
    map_ev, MonoidalRightAction.comp_actionHomLeft_assoc, Contraction.right_mate _ _ g f h, pre_ev,
    ← action_exchange_assoc, balancingMap_ev, MiddleAssociator.inv_naturality_right_assoc,
    MonoidalRightAction.action_exchange_assoc]

/-- The balancing is compatible with tensor products of the acting objects. -/
theorem balancingMap_tensor {x y x' y' z : D} [ExactPairing x y] [ExactPairing x' y']
    [ExactPairing z (y ⊗ y')] (s : x' ⊗ x ⟶ z)
    (h : (y ⊗ y') ◁ s ≫ ε_ z (y ⊗ y') = (α_ y y' (x' ⊗ x)).hom ≫ y ◁ (α_ y' x' x).inv ≫
      y ◁ ε_ x' y' ▷ x ≫ y ◁ (λ_ x).hom ≫ ε_ x y) (m n : M) :
    (internalHomFunctor C m).map (αᵣ n y y').hom ≫ balancingMap C x' y' m (n ⊙ᵣ y) ≫
        balancingMap C x y (m ⊙ᵣ x') n =
      balancingMap C z (y ⊗ y') m n ≫ pre C ((αᵣ m x' x).inv ≫ m ⊴ᵣ s) n := by
  apply hom_ext C
  have hl : ((internalHomFunctor C m).map (αᵣ n y y').hom ≫ balancingMap C x' y' m (n ⊙ᵣ y) ≫
        balancingMap C x y (m ⊙ᵣ x') n) ⊵ₗ ((m ⊙ᵣ x') ⊙ᵣ x) ≫ internalHomEv C ((m ⊙ᵣ x') ⊙ᵣ x) n =
      (middleAssocIso _ (m ⊙ᵣ x') x).inv ≫ (middleAssocIso _ m x').inv ⊵ᵣ x ≫
        (internalHomEv C m (n ⊙ᵣ (y ⊗ y')) ⊵ᵣ x') ⊵ᵣ x ≫ (αᵣ _ x' x).inv ≫
          (n ⊙ᵣ (y ⊗ y')) ⊴ᵣ s ≫ Contraction.right (ε_ z (y ⊗ y')) n := by
    rw [comp_actionHomLeft, comp_actionHomLeft, Category.assoc, Category.assoc, balancingMap_ev,
      MiddleAssociator.inv_naturality_left_assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc,
      balancingMap_ev, MiddleAssociator.inv_naturality_left_assoc,
      ← MonoidalRightAction.comp_actionHomLeft_assoc, MiddleAssociator.inv_naturality_left_assoc,
      ← MonoidalRightAction.comp_actionHomLeft_assoc, map_ev]
    simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
    rw [Contraction.right_nested, ← h, ← Contraction.actionHomRight_right]
    have e : ((αᵣ n y y').hom ⊵ᵣ x') ⊵ᵣ x ≫ ((αᵣ n y y').inv ⊵ᵣ x') ⊵ᵣ x = 𝟙 _ := by
      rw [← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft,
        Iso.hom_inv_id, MonoidalRightAction.id_actionHomLeft, MonoidalRightAction.id_actionHomLeft]
    rw [reassoc_of% e]
  have hr : (balancingMap C z (y ⊗ y') m n ≫ pre C ((αᵣ m x' x).inv ≫ m ⊴ᵣ s) n) ⊵ₗ
        ((m ⊙ᵣ x') ⊙ᵣ x) ≫ internalHomEv C ((m ⊙ᵣ x') ⊙ᵣ x) n =
      (middleAssocIso _ (m ⊙ᵣ x') x).inv ≫ (middleAssocIso _ m x').inv ⊵ᵣ x ≫
        (internalHomEv C m (n ⊙ᵣ (y ⊗ y')) ⊵ᵣ x') ⊵ᵣ x ≫ (αᵣ _ x' x).inv ≫
          (n ⊙ᵣ (y ⊗ y')) ⊴ᵣ s ≫ Contraction.right (ε_ z (y ⊗ y')) n := by
    rw [comp_actionHomLeft, Category.assoc, pre_ev, ← action_exchange_assoc, balancingMap_ev,
      actionHomRight_comp_assoc, MiddleAssociator.inv_naturality_right_assoc,
      MiddleAssociator.inv_pentagon_right_assoc, MonoidalRightAction.action_exchange_assoc,
      MonoidalRightAction.actionHomLeft_tensor_assoc, Iso.inv_hom_id_assoc]
  exact hl.trans hr.symm

/-- The balancing is compatible with the unit of the acting category. -/
theorem balancingMap_unit {z : D} [ExactPairing z (𝟙_ D)] (s : 𝟙_ D ⟶ z)
    (h : 𝟙_ D ◁ s ≫ ε_ z (𝟙_ D) = (λ_ (𝟙_ D)).hom) (m n : M) :
    balancingMap C z (𝟙_ D) m n ≫ pre C ((ρᵣ m).inv ≫ m ⊴ᵣ s) n =
      (internalHomFunctor C m).map (ρᵣ n).hom := by
  apply hom_ext C
  have e : (ρᵣ (n ⊙ᵣ 𝟙_ D)).inv ≫ Contraction.right (𝟙_ D ◁ s ≫ ε_ z (𝟙_ D)) n = (ρᵣ n).hom := by
    rw [h, Contraction.right, unitors_equal, MonoidalRightAction.actionHom_rightUnitor]
    simp
  rw [comp_actionHomLeft, Category.assoc, pre_ev, ← action_exchange_assoc, balancingMap_ev,
    actionHomRight_comp_assoc, MiddleAssociator.inv_naturality_right_assoc,
    MiddleAssociator.inv_triangle_right_assoc, MonoidalRightAction.action_exchange_assoc,
    MonoidalRightAction.actionUnitIso_inv_naturality_assoc, Contraction.actionHomRight_right, e,
    map_ev]

end Published2.InternalHom
