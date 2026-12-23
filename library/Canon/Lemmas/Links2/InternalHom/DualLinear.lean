/-
Coherence of the isomorphisms between internal Homs that are given by duals.
-/
import Canon.Lemmas.Links2.InternalHom.Transpose
import Canon.Lemmas.Links2.ModuleCategory.Contraction

/-!
# Coherence of the internal Hom and duals

For a category `M` with a left action of `C` and internal Homs, the maps
`Hom(m, n) ⊗ y ⟶ Hom(x ⊙ m, n)` for an object `y` dual to `x` are natural in `y` and compatible with
tensor products and with the unit object of `C`.

* `Published2.InternalHom.dualMap`: the map with its domain and codomain.
* `Published2.InternalHom.dualMap_mate`, `dualMap_tensor`, `dualMap_unit`.
-/

namespace Published2.InternalHom

open CategoryTheory MonoidalCategory MonoidalCategory.MonoidalLeftAction Opposite

universe v₁ u₁ v₂ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M]

/-- The contraction `(h ⊗ p) ⊗ q ⟶ h` along `t : p ⊗ q ⟶ 𝟙_ C`. -/
private def contract {p q : C} (t : p ⊗ q ⟶ 𝟙_ C) (h : C) : (h ⊗ p) ⊗ q ⟶ h :=
  (α_ h p q).hom ≫ h ◁ t ≫ (ρ_ h).hom

private theorem comp_ev_left {p q z : C} {m w : M} (t : p ⟶ q) (v : q ⊙ₗ (z ⊙ₗ m) ⟶ w) :
    t ⊵ₗ (z ⊙ₗ m) ≫ v = (αₗ p z m).inv ≫ (t ▷ z) ⊵ₗ m ≫ (αₗ q z m).hom ≫ v := by
  simp

private theorem comp_ev_right {p q z : C} {m w : M} (t : p ⟶ q) (v : z ⊙ₗ (q ⊙ₗ m) ⟶ w) :
    z ⊴ₗ (t ⊵ₗ m) ≫ v = (αₗ z p m).inv ≫ (z ◁ t) ⊵ₗ m ≫ (αₗ z q m).hom ≫ v := by
  simp

variable [HasInternalHom C M]

/-- The map `Hom(m, n) ⊗ y ⟶ Hom(x ⊙ m, n)` for an object `y` dual to `x`. -/
noncomputable def dualMap (x y : C) [ExactPairing x y] (m n : M) :
    (internalHomFunctor C m).obj n ⊗ y ⟶ (internalHomFunctor C (x ⊙ₗ m)).obj n :=
  ((actDualIso M x y).inv.app (op m)).app n

@[reassoc]
private theorem dualMap_ev (x y : C) [ExactPairing x y] (m n : M) :
    dualMap x y m n ⊵ₗ (x ⊙ₗ m) ≫ internalHomEv C (x ⊙ₗ m) n =
      (αₗ _ x m).inv ≫ contract (ε_ x y) ((internalHomFunctor C m).obj n) ⊵ₗ m ≫
        internalHomEv C m n :=
  actDualIso_inv_ev C x y m n

/-- The maps are natural in the objects that have duals. -/
theorem dualMap_mate {x y x' y' : C} [ExactPairing x y] [ExactPairing x' y'] (g : y ⟶ y')
    (f : x' ⟶ x) (h : g ▷ x' ≫ ε_ x' y' = y ◁ f ≫ ε_ x y) (m n : M) :
    (internalHomFunctor C m).obj n ◁ g ≫ dualMap x' y' m n =
      dualMap x y m n ≫ pre C (f ⊵ₗ m) n := by
  apply hom_ext C
  have hc : ((internalHomFunctor C m).obj n ◁ g) ▷ x' ≫ contract (ε_ x' y') _ =
      (_ ⊗ y) ◁ f ≫ contract (ε_ x y) _ :=
    Contraction.right_mate (ε_ x y) (ε_ x' y') g f h ((internalHomFunctor C m).obj n)
  rw [comp_actionHomLeft, comp_actionHomLeft, Category.assoc, Category.assoc, dualMap_ev, pre_ev,
    ← action_exchange_assoc, dualMap_ev, comp_ev_left, comp_ev_right, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id_assoc, ← comp_actionHomLeft_assoc, ← comp_actionHomLeft_assoc, hc]

/-- The maps are compatible with tensor products of the objects that have duals. -/
theorem dualMap_tensor {x y x' y' z : C} [ExactPairing x y] [ExactPairing x' y']
    [ExactPairing z (y ⊗ y')] (s : x' ⊗ x ⟶ z)
    (h : (y ⊗ y') ◁ s ≫ ε_ z (y ⊗ y') = (α_ y y' (x' ⊗ x)).hom ≫ y ◁ (α_ y' x' x).inv ≫
      y ◁ ε_ x' y' ▷ x ≫ y ◁ (λ_ x).hom ≫ ε_ x y) (m n : M) :
    dualMap z (y ⊗ y') m n ≫ pre C ((αₗ x' x m).inv ≫ s ⊵ₗ m) n =
      (α_ _ y y').inv ≫ dualMap x y m n ▷ y' ≫ dualMap x' y' (x ⊙ₗ m) n := by
  apply hom_ext C
  set H := (internalHomFunctor C m).obj n with hH
  have h1 : (H ⊗ (y ⊗ y')) ◁ s ≫ contract (ε_ z (y ⊗ y')) H =
      contract ((y ⊗ y') ◁ s ≫ ε_ z (y ⊗ y')) H :=
    Contraction.actionHomRight_right (ε_ z (y ⊗ y')) s H
  have h2 : (dualMap x y m n ▷ y') ▷ x' ≫ contract (ε_ x' y') _ =
      contract (ε_ x' y') (H ⊗ y) ≫ dualMap x y m n :=
    Contraction.right_naturality (ε_ x' y') (dualMap x y m n)
  have h3 : contract (ε_ x' y') (H ⊗ y) ▷ x ≫ contract (ε_ x y) H =
      ((α_ H y y').hom ▷ x') ▷ x ≫ (α_ (H ⊗ (y ⊗ y')) x' x).hom ≫
        contract ((y ⊗ y') ◁ s ≫ ε_ z (y ⊗ y')) H := by
    rw [h]
    exact Contraction.right_nested (ε_ x y) (ε_ x' y') H
  have h4 : (αₗ (H ⊗ (y ⊗ y')) x' (x ⊙ₗ m)).inv ≫ (αₗ ((H ⊗ (y ⊗ y')) ⊗ x') x m).inv ≫
      (α_ (H ⊗ (y ⊗ y')) x' x).hom ⊵ₗ m =
        (H ⊗ (y ⊗ y')) ⊴ₗ (αₗ x' x m).inv ≫ (αₗ (H ⊗ (y ⊗ y')) (x' ⊗ x) m).inv := by
    rw [Iso.inv_comp_eq, Iso.inv_comp_eq, ← associator_actionHom_assoc,
      actionHomRight_hom_inv_assoc, Iso.hom_inv_id, Category.comp_id]
  have hl : (dualMap z (y ⊗ y') m n ≫ pre C ((αₗ x' x m).inv ≫ s ⊵ₗ m) n) ⊵ₗ (x' ⊙ₗ (x ⊙ₗ m)) ≫
        internalHomEv C (x' ⊙ₗ (x ⊙ₗ m)) n =
      (αₗ (H ⊗ (y ⊗ y')) x' (x ⊙ₗ m)).inv ≫ (αₗ ((H ⊗ (y ⊗ y')) ⊗ x') x m).inv ≫
        ((α_ (H ⊗ (y ⊗ y')) x' x).hom ≫ contract ((y ⊗ y') ◁ s ≫ ε_ z (y ⊗ y')) H) ⊵ₗ m ≫
          internalHomEv C m n := by
    rw [comp_actionHomLeft, Category.assoc, pre_ev, ← action_exchange_assoc, dualMap_ev,
      actionHomRight_comp_assoc, comp_ev_right, Iso.hom_inv_id_assoc, ← comp_actionHomLeft_assoc,
      h1, comp_actionHomLeft_assoc, reassoc_of% h4]
  have hr : ((α_ H y y').inv ≫ dualMap x y m n ▷ y' ≫ dualMap x' y' (x ⊙ₗ m) n) ⊵ₗ
        (x' ⊙ₗ (x ⊙ₗ m)) ≫ internalHomEv C (x' ⊙ₗ (x ⊙ₗ m)) n =
      (αₗ (H ⊗ (y ⊗ y')) x' (x ⊙ₗ m)).inv ≫ (αₗ ((H ⊗ (y ⊗ y')) ⊗ x') x m).inv ≫
        ((α_ (H ⊗ (y ⊗ y')) x' x).hom ≫ contract ((y ⊗ y') ◁ s ≫ ε_ z (y ⊗ y')) H) ⊵ₗ m ≫
          internalHomEv C m n := by
    rw [comp_actionHomLeft, comp_actionHomLeft, Category.assoc, Category.assoc, dualMap_ev,
      comp_ev_left (dualMap x y m n ▷ y'), Iso.hom_inv_id_assoc, ← comp_actionHomLeft_assoc, h2,
      comp_actionHomLeft_assoc, dualMap_ev]
    have h5 : ((α_ H y y').inv ▷ x' ≫ contract (ε_ x' y') (H ⊗ y)) ▷ x ≫ contract (ε_ x y) H =
        (α_ (H ⊗ (y ⊗ y')) x' x).hom ≫ contract ((y ⊗ y') ◁ s ≫ ε_ z (y ⊗ y')) H := by
      rw [comp_whiskerRight, Category.assoc, h3, ← comp_whiskerRight_assoc, ← comp_whiskerRight,
        Iso.inv_hom_id, id_whiskerRight, id_whiskerRight, Category.id_comp]
    rw [comp_ev_left (α_ H y y').inv, Iso.hom_inv_id_assoc, ← comp_actionHomLeft_assoc,
      comp_ev_left (_ ≫ _), Iso.hom_inv_id_assoc, ← comp_actionHomLeft_assoc, h5]
  exact hl.trans hr.symm

/-- The maps are compatible with the unit object. -/
theorem dualMap_unit {z : C} [ExactPairing z (𝟙_ C)] (s : 𝟙_ C ⟶ z)
    (h : 𝟙_ C ◁ s ≫ ε_ z (𝟙_ C) = (λ_ (𝟙_ C)).hom) (m n : M) :
    dualMap z (𝟙_ C) m n ≫ pre C ((λₗ m).inv ≫ s ⊵ₗ m) n = (ρ_ _).hom := by
  apply hom_ext C
  set H := (internalHomFunctor C m).obj n with hH
  have h1 : (H ⊗ 𝟙_ C) ◁ s ≫ contract (ε_ z (𝟙_ C)) H = contract (𝟙_ C ◁ s ≫ ε_ z (𝟙_ C)) H :=
    Contraction.actionHomRight_right (ε_ z (𝟙_ C)) s H
  have h2 : (H ⊗ 𝟙_ C) ⊴ₗ (λₗ m).inv ≫ (αₗ (H ⊗ 𝟙_ C) (𝟙_ C) m).inv =
      (ρ_ (H ⊗ 𝟙_ C)).inv ⊵ₗ m := by
    rw [← cancel_mono ((ρ_ (H ⊗ 𝟙_ C)).hom ⊵ₗ m), inv_hom_actionHomLeft, Category.assoc,
      rightUnitor_actionHom, Iso.inv_hom_id_assoc, actionHomRight_inv_hom]
  have h3 : (ρ_ (H ⊗ 𝟙_ C)).inv ≫ contract (𝟙_ C ◁ s ≫ ε_ z (𝟙_ C)) H = (ρ_ H).hom := by
    rw [h, contract]
    monoidal
  rw [comp_actionHomLeft, Category.assoc, pre_ev, ← action_exchange_assoc, dualMap_ev,
    actionHomRight_comp_assoc, comp_ev_right, Iso.hom_inv_id_assoc, ← comp_actionHomLeft_assoc, h1,
    reassoc_of% h2, ← comp_actionHomLeft_assoc, h3]

end Published2.InternalHom
