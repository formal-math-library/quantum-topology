/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.CutWeight

/-!
# Weights for equal colours

## Main results

* `FurtherTheory.GraphHQFT.couponWeight_eqToHom`: the weight of a coupon with the identity.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT.StateSum

universe w v v'' u u'

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {D : Type u'} [Category.{v''} D]
  [MonoidalCategory D] [RightRigidCategory D] [PivotalCategoryB D] {F : D ⥤ C} [F.Monoidal]

/-- The weight of a strip for equal colours. -/
theorem halfArc_congr {ρ : Bool → Bool} {e e' : Bool} {V V' U U' : D}
    {κ : ∀ A : C, A ⊗ F.obj (signed (e != false) V) ⟶ F.obj (signed (e != false) U) ⊗ A}
    {κ' : ∀ A : C, A ⊗ F.obj (signed (e' != false) V') ⟶ F.obj (signed (e' != false) U') ⊗ A}
    (he : e = e') (hV : V = V') (hU : U = U') (hκ : ∀ A, κ A ≍ κ' A)
    (ob : Bool → Bool → Fin 3 → C) (s : Bool → Bool → ℕ) (m n : ℕ) :
    halfArc (k := k) F ρ e κ ob s m n = halfArc F ρ e' κ' ob s m n := by
  subst he hV hU
  obtain rfl : κ = κ' := funext fun A => eq_of_heq (hκ A)
  rfl

section Coupon

omit [RightRigidCategory D] [PivotalCategoryB D]

variable {m n : ℕ} {A : Fin m → D} {B : Fin n → D} {f : tensorObj A ⟶ tensorObj B}
  {i : Fin (m + 1) → C} {j : Fin (n + 1) → C} {x : ∀ l, i l.castSucc ⟶ F.obj (A l) ⊗ i l.succ}
  {y : ∀ l, F.obj (B l) ⊗ j l.succ ⟶ j l.castSucc}

/-- The weight of a coupon for equal colours. -/
theorem couponWeight_cast {m' n' : ℕ} (hm : m' = m) (hn : n' = n) {A' : Fin m' → D}
    (hA : ∀ l, A' l = A (l.cast hm)) {B' : Fin n' → D} (hB : ∀ l, B' l = B (l.cast hn))
    {f' : tensorObj A' ⟶ tensorObj B'} (hf : f' ≍ f) {i' : Fin (m' + 1) → C}
    (hi : ∀ l, i' l = i (l.cast (congrArg Nat.succ hm))) {j' : Fin (n' + 1) → C}
    (hj : ∀ l, j' l = j (l.cast (congrArg Nat.succ hn)))
    {x' : ∀ l, i' l.castSucc ⟶ F.obj (A' l) ⊗ i' l.succ} (hx : ∀ l, x' l ≍ x (l.cast hm))
    {y' : ∀ l, F.obj (B' l) ⊗ j' l.succ ⟶ j' l.castSucc} (hy : ∀ l, y' l ≍ y (l.cast hn)) :
    couponWeight k F f' i' j' x' y' = couponWeight k F f i j x y := by
  subst hm hn
  obtain rfl : A' = A := funext hA
  obtain rfl : B' = B := funext hB
  obtain rfl := eq_of_heq hf
  obtain rfl : i' = i := funext hi
  obtain rfl : j' = j := funext hj
  obtain rfl : x' = x := funext fun l => eq_of_heq (hx l)
  obtain rfl : y' = y := funext fun l => eq_of_heq (hy l)
  rfl

/-- **The weight of a coupon with the identity** and with one input and one output. -/
theorem couponWeight_eqToHom (hm : 1 = m) (hn : 1 = n) {Z : D} (hA : ∀ l, A l = Z)
    (hB : ∀ l, B l = Z) (hf : ∃ h, f = eqToHom h) {X Y : C} (hi : ∀ l : Fin m, i l.castSucc = X)
    (hi' : ∀ l : Fin m, i l.succ = Y) (hj : ∀ l : Fin n, j l.castSucc = X)
    (hj' : ∀ l : Fin n, j l.succ = Y) {x₀ : X ⟶ F.obj Z ⊗ Y} (hx : ∀ l, x l ≍ x₀)
    {y₀ : F.obj Z ⊗ Y ⟶ X} (hy : ∀ l, y l ≍ y₀) :
    couponWeight k F f i j x y = StateSum.sphericalTrace k X (x₀ ≫ y₀) := by
  subst hm hn
  obtain rfl : A = fun _ => Z := funext hA
  obtain rfl : B = fun _ => Z := funext hB
  obtain rfl := hi 0
  obtain rfl := hi' 0
  obtain rfl : j = i := funext fun l => by
    refine l.cases (hj 0) fun l => ?_
    obtain rfl := Subsingleton.elim l 0
    exact hj' 0
  obtain rfl := eq_of_heq (hx 0)
  obtain rfl := eq_of_heq (hy 0)
  obtain ⟨h, rfl⟩ := hf
  have h₁ : eqToHom h =
      (tensorIso (𝟭 D) (Y := fun _ : Fin 1 => Z) rfl fun _ => Iso.refl _).hom := by
    have h₂ : (tensorIso (𝟭 D) (Y := fun _ : Fin 1 => Z) rfl fun _ => Iso.refl _).hom =
      𝟙 Z ⊗ₘ 𝟙 (𝟙_ D) := Category.comp_id _
    rw [h₂, id_tensorHom_id]
    rfl
  rw [h₁, couponWeight_tensorIso F rfl rfl _ rfl rfl]
  simp

end Coupon

/-- The chosen vectors for equal objects. -/
theorem vec_heq {X X' Y Y' : C} {n n' : ℕ} (hX : X = X') (hY : Y = Y') (hn : n = n') :
    vec k X Y n ≍ vec k X' Y' n' := by
  subst hX hY hn
  rfl

/-- The chosen vectors of outputs, for equal colours. -/
theorem asOutput_vec_heq {U U' : D} {e e' : Bool} {X X' Y Y' : C} {n n' : ℕ} (hU : U = U')
    (he : e = e') (hX : X = X') (hY : Y = Y') (hn : n = n') :
    asOutput F U e (vec k X (F.obj (signed (e != false) U) ⊗ Y) n) ≍
      asOutput F U' e' (vec k X' (F.obj (signed (e' != false) U') ⊗ Y') n') := by
  subst hU he hX hY hn
  rfl

end FurtherTheory.GraphHQFT

end
