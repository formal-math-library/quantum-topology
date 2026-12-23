import Canon.TensorCat.Modular
import Canon.TensorCat.RightModule.Monoidal

/-!
# Pairings of modules over a commutative algebra

Let `A` be a commutative algebra in a braided monoidal category `C`. A module map
`f : M ⊗_A N ⟶ A` is the same as a morphism `M ⊗ N ⟶ A` of `C` that is balanced over `A` and linear
in `N`, the *pairing* of `f`.

If `C` has a twist that is trivial on `A`, then the twist of `N` and the braiding
`M ⊗ N ⟶ N ⊗ M` turn a balanced and linear pairing of `N` with `M` into one of `M` with `N`.

## Main definitions

* `Published.Links.ModulePairing.pairing f`: the morphism `M ⊗ N ⟶ A` of a module map `M ⊗_A N ⟶ A`.
* `Published.Links.ModulePairing.ofPairing`: the module map of a balanced and linear morphism.
-/

open CategoryTheory MonoidalCategory BraidedCategory Limits MonObj TensorCat TensorCat.RightMod

universe v u

namespace Published.Links.ModulePairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The twist of `X ⊗ A` when the twist of `A` is trivial. -/
theorem twist_app_tensor {A : C} {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ)
    (hA : θ.hom.app A = 𝟙 A) (X : C) :
    θ.hom.app (X ⊗ A) = (θ.hom.app X : X ⟶ X) ▷ A ≫ (β_ X A).hom ≫ (β_ A X).hom := by
  have key : ∀ t : X ⟶ X, (β_ X A).hom ≫ (β_ A X).hom ≫ (t ⊗ₘ 𝟙 A) =
      t ▷ A ≫ (β_ X A).hom ≫ (β_ A X).hom := by
    intro t
    rw [tensorHom_id, braiding_naturality_left_assoc, braiding_naturality_right]
  have h := hθ X A
  rw [hA] at h
  exact h.trans (key _)

/-- Moving `X ⊗ Y` with its twist past `Z` is moving first `Y` and then `X`, each with its own
twist. -/
theorem twist_comp_braiding_tensor (X Y Z : C) {t : X ⟶ X} {s : Y ⟶ Y} {r : X ⊗ Y ⟶ X ⊗ Y}
    (h : r = (β_ X Y).hom ≫ (β_ Y X).hom ≫ (t ⊗ₘ s)) :
    Z ◁ r ≫ (β_ Z (X ⊗ Y)).hom ≫ (α_ X Y Z).hom =
      (α_ Z X Y).inv ≫ (Z ⊗ X) ◁ s ≫ (β_ (Z ⊗ X) Y).hom ≫ (α_ Y Z X).inv ≫
        (Y ⊗ Z) ◁ t ≫ (β_ (Y ⊗ Z) X).hom := by
  have h' : r = (X ◁ s ≫ (β_ X Y).hom ≫ Y ◁ t) ≫ (β_ Y X).hom := by
    rw [h, tensorHom_def', ← braiding_naturality_left_assoc, ← braiding_naturality_right,
      ← braiding_naturality_right_assoc, Category.assoc, Category.assoc]
  rw [h', whiskerLeft_comp, Category.assoc, braiding_naturality_right_assoc Z (β_ Y X).hom,
    braiding_tensor_right_hom, braiding_tensor_left_hom, braiding_tensor_left_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← whisker_exchange_assoc]
  simp only [whiskerLeft_comp, tensor_whiskerLeft, Category.assoc, Iso.inv_hom_id_assoc]

variable {A : C} [MonObj A] [IsCommMonObj A]

section Swap

variable {M N : RightMod A} {t : N.X ⟶ N.X} {t' : N.X ⊗ A ⟶ N.X ⊗ A}
  (ht : N.act ≫ t = t' ≫ N.act) (ht' : t' = t ▷ A ≫ (β_ N.X A).hom ≫ (β_ A N.X).hom)
  {e : N.X ⊗ M.X ⟶ A} (hl : (α_ N.X M.X A).hom ≫ N.X ◁ M.act ≫ e = e ▷ A ≫ μ[A])
  (hb : N.act ▷ M.X ≫ e = (α_ N.X A M.X).hom ≫ N.X ◁ ((β_ A M.X).hom ≫ M.act) ≫ e)

include ht ht' hl hb

/-- The pairing of `M` with `N` made from a balanced and linear pairing of `N` with `M` by a twist
`t` of `N` and the braiding is linear in `N`. -/
theorem twisted_linear :
    (α_ M.X N.X A).hom ≫ M.X ◁ N.act ≫ M.X ◁ t ≫ (β_ M.X N.X).hom ≫ e =
      (M.X ◁ t ≫ (β_ M.X N.X).hom ≫ e) ▷ A ≫ μ[A] := by
  have hl' : N.X ◁ M.act ≫ e = (α_ N.X M.X A).inv ≫ e ▷ A ≫ μ[A] := by
    rw [← hl, Iso.inv_hom_id_assoc]
  have hc : ∀ {Z : C} (g : Z ⟶ A), g ▷ A ≫ μ[A] = (β_ Z A).hom ≫ A ◁ g ≫ μ[A] := by
    intro Z g
    rw [← braiding_naturality_left_assoc, IsCommMonObj.mul_comm]
  have hc' : ∀ {Z : C} (g : Z ⟶ A), (β_ A Z).hom ≫ g ▷ A ≫ μ[A] = A ◁ g ≫ μ[A] := by
    intro Z g
    rw [← braiding_naturality_right_assoc, IsCommMonObj.mul_comm]
  have hh : (β_ A N.X).hom ▷ M.X ≫ (α_ N.X A M.X).hom ≫ N.X ◁ (β_ A M.X).hom ≫
      (α_ N.X M.X A).inv ≫ e ▷ A ≫ μ[A] = (α_ A N.X M.X).hom ≫ A ◁ e ≫ μ[A] := by
    rw [← hc', braiding_tensor_right_hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  calc
    _ = (α_ M.X N.X A).hom ≫ M.X ◁ t' ≫ M.X ◁ N.act ≫ (β_ M.X N.X).hom ≫ e := by
      rw [← whiskerLeft_comp_assoc, ht, whiskerLeft_comp_assoc]
    _ = (α_ M.X N.X A).hom ≫ M.X ◁ t' ≫ (β_ M.X (N.X ⊗ A)).hom ≫ N.act ▷ M.X ≫ e := by
      rw [braiding_naturality_right_assoc]
    _ = (α_ M.X N.X A).hom ≫ M.X ◁ t' ≫ (β_ M.X (N.X ⊗ A)).hom ≫ (α_ N.X A M.X).hom ≫
          N.X ◁ (β_ A M.X).hom ≫ (α_ N.X M.X A).inv ≫ e ▷ A ≫ μ[A] := by
      rw [hb, whiskerLeft_comp_assoc, hl']
    _ = (α_ M.X N.X A).hom ≫ M.X ◁ (t ▷ A ≫ (β_ N.X A).hom) ≫ (β_ M.X (A ⊗ N.X)).hom ≫
          (β_ A N.X).hom ▷ M.X ≫ (α_ N.X A M.X).hom ≫
          N.X ◁ (β_ A M.X).hom ≫ (α_ N.X M.X A).inv ≫ e ▷ A ≫ μ[A] := by
      rw [ht', ← Category.assoc (t ▷ A), whiskerLeft_comp, Category.assoc,
        braiding_naturality_right_assoc]
    _ = (α_ M.X N.X A).hom ≫ M.X ◁ (t ▷ A ≫ (β_ N.X A).hom) ≫ (β_ M.X (A ⊗ N.X)).hom ≫
          (α_ A N.X M.X).hom ≫ A ◁ e ≫ μ[A] := by
      rw [hh]
    _ = (M.X ◁ t) ▷ A ≫ (β_ (M.X ⊗ N.X) A).hom ≫ A ◁ (β_ M.X N.X).hom ≫ A ◁ e ≫ μ[A] := by
      rw [braiding_tensor_right_hom, braiding_tensor_left_hom]
      simp only [whiskerLeft_comp, whisker_assoc, Category.assoc, Iso.inv_hom_id_assoc]
    _ = _ := by
      rw [comp_whiskerRight, Category.assoc, hc, whiskerLeft_comp, Category.assoc]

/-- The pairing of `M` with `N` made from a balanced and linear pairing of `N` with `M` by a twist
`t` of `N` and the braiding is balanced over `A`. -/
theorem twisted_balanced :
    M.act ▷ N.X ≫ M.X ◁ t ≫ (β_ M.X N.X).hom ≫ e =
      (α_ M.X A N.X).hom ≫ M.X ◁ ((β_ A N.X).hom ≫ N.act) ≫
        M.X ◁ t ≫ (β_ M.X N.X).hom ≫ e := by
  have hl' : N.X ◁ M.act ≫ e = (α_ N.X M.X A).inv ≫ e ▷ A ≫ μ[A] := by
    rw [← hl, Iso.inv_hom_id_assoc]
  have h' : M.X ◁ N.act ≫ M.X ◁ t ≫ (β_ M.X N.X).hom ≫ e =
      (α_ M.X N.X A).inv ≫ (M.X ◁ t ≫ (β_ M.X N.X).hom ≫ e) ▷ A ≫ μ[A] := by
    rw [← twisted_linear ht ht' hl hb, Iso.inv_hom_id_assoc]
  rw [whiskerLeft_comp_assoc, h', ← whisker_exchange_assoc, braiding_naturality_left_assoc, hl',
    braiding_tensor_left_hom]
  simp only [comp_whiskerRight, tensor_whiskerLeft, whisker_assoc, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  rw [← whiskerLeft_comp_assoc, braiding_naturality_right, whiskerLeft_comp_assoc]

end Swap

variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The morphism `M ⊗ N ⟶ A` of `C` given by a module map `M ⊗_A N ⟶ A`. -/
noncomputable def pairing {M N : RightMod A} (f : M ⊗ N ⟶ 𝟙_ (RightMod A)) : M.X ⊗ N.X ⟶ A :=
  tensorπ M N ≫ f.1

/-- A module map `M ⊗_A N ⟶ A` is determined by its pairing. -/
theorem pairing_injective {M N : RightMod A} {f g : M ⊗ N ⟶ 𝟙_ (RightMod A)}
    (h : pairing f = pairing g) : f = g :=
  hom_ext ((cancel_epi (tensorπ M N)).1 h)

/-- The pairing of a module map is linear in the second factor. -/
theorem pairing_linear {M N : RightMod A} (f : M ⊗ N ⟶ 𝟙_ (RightMod A)) :
    (α_ M.X N.X A).hom ≫ M.X ◁ N.act ≫ pairing f = pairing f ▷ A ≫ μ[A] := by
  have key : ∀ {g : (M ⊗ N).X ⟶ A} (_ : (M ⊗ N).act ≫ g = g ▷ A ≫ μ[A]),
      (α_ M.X N.X A).hom ≫ M.X ◁ N.act ≫ tensorπ M N ≫ g = (tensorπ M N ≫ g) ▷ A ≫ μ[A] := by
    intro g hg
    rw [← tensorπ_act_assoc, hg, comp_whiskerRight_assoc]
  exact key f.2

/-- The pairing of a module map is balanced over `A`. -/
theorem pairing_balanced {M N : RightMod A} (f : M ⊗ N ⟶ 𝟙_ (RightMod A)) :
    M.act ▷ N.X ≫ pairing f =
      (α_ M.X A N.X).hom ≫ M.X ◁ ((β_ A N.X).hom ≫ N.act) ≫ pairing f := by
  have key : ∀ g : (M ⊗ N).X ⟶ A, M.act ▷ N.X ≫ tensorπ M N ≫ g =
      (α_ M.X A N.X).hom ≫ M.X ◁ ((β_ A N.X).hom ≫ N.act) ≫ tensorπ M N ≫ g := by
    intro g
    rw [← Category.assoc, tensorπ_condition]
    simp only [Category.assoc]
  exact key f.1

/-- The module map `M ⊗_A N ⟶ A` of a morphism `M ⊗ N ⟶ A` that is balanced over `A` and linear in
the second factor. -/
noncomputable def ofPairing {M N : RightMod A} (e : M.X ⊗ N.X ⟶ A)
    (hb : M.act ▷ N.X ≫ e = (α_ M.X A N.X).hom ≫ M.X ◁ ((β_ A N.X).hom ≫ N.act) ≫ e)
    (hl : (α_ M.X N.X A).hom ≫ M.X ◁ N.act ≫ e = e ▷ A ≫ μ[A]) : M ⊗ N ⟶ 𝟙_ (RightMod A) :=
  ⟨tensorDesc e hb, by
    have : Epi (tensorπ M N ▷ A) := inferInstanceAs (Epi ((tensorRight A).map (tensorπ M N)))
    have h : tensorπ M N ▷ A ≫ (M ⊗ N).act ≫ tensorDesc e hb =
        tensorπ M N ▷ A ≫ tensorDesc e hb ▷ A ≫ μ[A] := by
      rw [tensorπ_act_assoc, tensorπ_desc, ← comp_whiskerRight_assoc, tensorπ_desc, hl]
    exact (cancel_epi _).1 h⟩

/-- The pairing of the module map of a balanced and linear morphism is that morphism. -/
theorem pairing_ofPairing {M N : RightMod A} (e : M.X ⊗ N.X ⟶ A)
    (hb : M.act ▷ N.X ≫ e = (α_ M.X A N.X).hom ≫ M.X ◁ ((β_ A N.X).hom ≫ N.act) ≫ e)
    (hl : (α_ M.X N.X A).hom ≫ M.X ◁ N.act ≫ e = e ▷ A ≫ μ[A]) :
    pairing (ofPairing e hb hl) = e :=
  tensorπ_desc e hb

/-- The pairing of `(M ⊗_A g) ≫ f`. -/
theorem pairing_whiskerLeft_comp {M N N' : RightMod A} (g : N' ⟶ N)
    (f : M ⊗ N ⟶ 𝟙_ (RightMod A)) : pairing (M ◁ g ≫ f) = M.X ◁ g.1 ≫ pairing f := by
  have key : ∀ e : (M ⊗ N).X ⟶ A, tensorπ M N' ≫ (M ◁ g).1 ≫ e = M.X ◁ g.1 ≫ tensorπ M N ≫ e :=
    fun e => by rw [reassoc_of% (tensorπ_whiskerLeft M g)]
  exact key f.1

/-- The pairing of `(g ⊗_A N) ≫ f`. -/
theorem pairing_whiskerRight_comp {M M' N : RightMod A} (g : M' ⟶ M)
    (f : M ⊗ N ⟶ 𝟙_ (RightMod A)) : pairing (g ▷ N ≫ f) = g.1 ▷ N.X ≫ pairing f := by
  have key : ∀ e : (M ⊗ N).X ⟶ A, tensorπ M' N ≫ (g ▷ N).1 ≫ e = g.1 ▷ N.X ≫ tensorπ M N ≫ e :=
    fun e => by rw [reassoc_of% (tensorπ_whiskerRight g N)]
  exact key f.1

/-- The pairing of a module map out of `M ⊗_A (N ⊗_A K)` preceded by the associator. -/
theorem pairing_associator_comp {M N K : RightMod A} (f : M ⊗ (N ⊗ K) ⟶ 𝟙_ (RightMod A)) :
    tensorπ M N ▷ K.X ≫ pairing ((α_ M N K).hom ≫ f) =
      (α_ M.X N.X K.X).hom ≫ M.X ◁ tensorπ N K ≫ pairing f := by
  have key : ∀ e : (M ⊗ (N ⊗ K)).X ⟶ A,
      tensorπ M N ▷ K.X ≫ tensorπ (M ⊗ N) K ≫ (α_ M N K).hom.1 ≫ e =
        (α_ M.X N.X K.X).hom ≫ M.X ◁ tensorπ N K ≫ tensorπ M (N ⊗ K) ≫ e :=
    fun e => tensorπ_associator_assoc M N K e
  exact key f.1

/-- The pairing of a module map out of `(M ⊗_A N) ⊗_A K` preceded by the inverse associator. -/
theorem pairing_associator_inv_comp {M N K : RightMod A} (f : (M ⊗ N) ⊗ K ⟶ 𝟙_ (RightMod A)) :
    M.X ◁ tensorπ N K ≫ pairing ((α_ M N K).inv ≫ f) =
      (α_ M.X N.X K.X).inv ≫ tensorπ M N ▷ K.X ≫ pairing f := by
  have key : ∀ e : ((M ⊗ N) ⊗ K).X ⟶ A,
      M.X ◁ tensorπ N K ≫ tensorπ M (N ⊗ K) ≫ (α_ M N K).inv.1 ≫ e =
        (α_ M.X N.X K.X).inv ≫ tensorπ M N ▷ K.X ≫ tensorπ (M ⊗ N) K ≫ e :=
    fun e => tensorπ_associator_inv_assoc M N K e
  exact key f.1

end Published.Links.ModulePairing
