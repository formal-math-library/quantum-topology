/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheorems.GraphHQFT.StateSum

/-!
# The weight of a coupon is multilinear and natural

The weight of a coupon is linear in the vector of every strand, and it does not change under
isomorphisms of the colours of the strands.

## Main results

* `FurtherTheory.GraphHQFT.isLinearMap_couponWeight_left`, `isLinearMap_couponWeight_right`
* `FurtherTheory.GraphHQFT.couponWeight_iso`
-/

open CategoryTheory MonoidalCategory Function
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v'' v u' u

noncomputable section

namespace FurtherTheory.GraphHQFT

section Strand

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v''} D] [MonoidalCategory D] (F : D ⥤ C) [F.Monoidal]

theorem row_succ {m : ℕ} (A : Fin (m + 1) → D) (i : Fin (m + 1 + 1) → C)
    (x : ∀ l, i l.castSucc ⟶ F.obj (A l) ⊗ i l.succ) :
    row F A i x = x 0 ≫ F.obj (A 0) ◁ row F (fun l => A l.succ) (fun l => i l.succ)
      (fun l => x l.succ) ≫ (α_ _ _ _).inv ≫ μ F _ _ ▷ _ :=
  rfl

theorem corow_succ {m : ℕ} (A : Fin (m + 1) → D) (i : Fin (m + 1 + 1) → C)
    (x : ∀ l, F.obj (A l) ⊗ i l.succ ⟶ i l.castSucc) :
    corow F A i x = δ F _ _ ▷ _ ≫ (α_ _ _ _).hom ≫
      F.obj (A 0) ◁ corow F (fun l => A l.succ) (fun l => i l.succ) (fun l => x l.succ) ≫ x 0 :=
  rfl

variable [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The composite of a row is linear in every morphism. -/
theorem isLinearMap_row : ∀ {m : ℕ} (A : Fin m → D) (i : Fin (m + 1) → C)
    (x : ∀ l, i l.castSucc ⟶ F.obj (A l) ⊗ i l.succ) (l : Fin m),
      IsLinearMap k fun v => row F A i (update x l v)
  | 0, _, _, _, l => l.elim0
  | m + 1, A, i, x, l => by
    refine l.cases ?_ fun l => ?_
    · have h : ∀ v, (fun l : Fin m => update x 0 v l.succ) = fun l : Fin m => x l.succ :=
        fun v => funext fun l => update_of_ne (Fin.succ_ne_zero l) v x
      simp only [row_succ, update_self, h]
      exact ⟨fun v v' => by rw [Preadditive.add_comp]; rfl,
        fun c v => by rw [Linear.smul_comp]; rfl⟩
    · have h : ∀ v, (fun l' : Fin m => update x l.succ v l'.succ) =
          update (fun l' => x l'.succ) l v := fun v => funext fun l' => by
        by_cases e : l' = l
        · subst e
          rw [update_self, update_self]
        · rw [update_of_ne e, update_of_ne fun e' => e (Fin.succ_injective _ e')]
      have ih := isLinearMap_row (fun l => A l.succ) (fun l => i l.succ) (fun l => x l.succ) l
      simp only [row_succ, update_of_ne (Fin.succ_ne_zero l).symm, h]
      refine ⟨fun v v' => ?_, fun c v => ?_⟩
      · rw [ih.map_add, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp,
          Preadditive.comp_add]
        rfl
      · rw [ih.map_smul, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
        rfl

/-- The composite of a row of outputs is linear in every morphism. -/
theorem isLinearMap_corow : ∀ {m : ℕ} (A : Fin m → D) (i : Fin (m + 1) → C)
    (x : ∀ l, F.obj (A l) ⊗ i l.succ ⟶ i l.castSucc) (l : Fin m),
      IsLinearMap k fun v => corow F A i (update x l v)
  | 0, _, _, _, l => l.elim0
  | m + 1, A, i, x, l => by
    refine l.cases ?_ fun l => ?_
    · have h : ∀ v, (fun l : Fin m => update x 0 v l.succ) = fun l : Fin m => x l.succ :=
        fun v => funext fun l => update_of_ne (Fin.succ_ne_zero l) v x
      simp only [corow_succ, update_self, h]
      exact ⟨fun v v' => by simp only [Preadditive.comp_add]; rfl,
        fun c v => by simp only [Linear.comp_smul]; rfl⟩
    · have h : ∀ v, (fun l' : Fin m => update x l.succ v l'.succ) =
          update (fun l' => x l'.succ) l v := fun v => funext fun l' => by
        by_cases e : l' = l
        · subst e
          rw [update_self, update_self]
        · rw [update_of_ne e, update_of_ne fun e' => e (Fin.succ_injective _ e')]
      have ih := isLinearMap_corow (fun l => A l.succ) (fun l => i l.succ) (fun l => x l.succ) l
      simp only [corow_succ, update_of_ne (Fin.succ_ne_zero l).symm, h]
      refine ⟨fun v v' => ?_, fun c v => ?_⟩
      · rw [ih.map_add, MonoidalPreadditive.whiskerLeft_add]
        simp only [Preadditive.add_comp, Preadditive.comp_add]
        rfl
      · rw [ih.map_smul, MonoidalLinear.whiskerLeft_smul]
        simp only [Linear.smul_comp, Linear.comp_smul]
        rfl

end Strand

section Iso

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v''} D]
  [MonoidalCategory D] (F : D ⥤ C) [F.Monoidal]

theorem row_step {a a' b b' : D} {i j l : C} (f : a' ⟶ a) (g : b' ⟶ b) (x : i ⟶ F.obj a' ⊗ j)
    (r : j ⟶ F.obj b' ⊗ l) : (x ≫ F.obj a' ◁ r ≫ (α_ _ _ _).inv ≫ μ F a' b' ▷ l) ≫
      F.map (f ⊗ₘ g) ▷ l = (x ≫ F.map f ▷ j) ≫ F.obj a ◁ (r ≫ F.map g ▷ l) ≫ (α_ _ _ _).inv ≫
        μ F a b ▷ l := by
  simp only [Category.assoc]
  rw [← comp_whiskerRight, ← μ_natural, ← whisker_exchange_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    MonoidalCategory.tensorHom_def']
  simp

theorem corow_step {a a' b b' : D} {i j l : C} (f : a' ⟶ a) (g : b' ⟶ b) (x : F.obj a ⊗ j ⟶ i)
    (r : F.obj b ⊗ l ⟶ j) : F.map (f ⊗ₘ g) ▷ l ≫ δ F a b ▷ l ≫ (α_ _ _ _).hom ≫
      F.obj a ◁ r ≫ x = δ F a' b' ▷ l ≫ (α_ _ _ _).hom ≫ F.obj a' ◁ (F.map g ▷ l ≫ r) ≫
        F.map f ▷ j ≫ x := by
  rw [← comp_whiskerRight_assoc, ← δ_natural, whisker_exchange_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    MonoidalCategory.tensorHom_def]
  simp

/-- Isomorphisms of the colours in a row. -/
theorem row_iso : ∀ {m : ℕ} {A A' : Fin m → D} (α : ∀ l, A' l ≅ (𝟭 D).obj (A l))
    (i : Fin (m + 1) → C) {x : ∀ l, i l.castSucc ⟶ F.obj (A l) ⊗ i l.succ}
    {x' : ∀ l, i l.castSucc ⟶ F.obj (A' l) ⊗ i l.succ}
    (_ : ∀ l, x' l ≫ F.map (α l).hom ▷ _ = x l),
      row F A' i x' ≫ F.map (tensorIso (𝟭 D) rfl α).hom ▷ _ = row F A i x
  | 0, _, _, _, i, _, _, _ => by
    have h : ((λ_ (i 0)).inv ≫ ε F ▷ i 0) ≫ F.map (ε (𝟭 D)) ▷ i 0 = (λ_ (i 0)).inv ≫ ε F ▷ i 0 := by
      simp
    exact h
  | m + 1, A, A', α, i, x, x', h => by
    have ih := row_iso (fun l => α l.succ) (fun l => i l.succ) fun l => h l.succ
    have hT : (tensorIso (𝟭 D) rfl α).hom =
        (α 0).hom ⊗ₘ (tensorIso (𝟭 D) rfl fun l => α l.succ).hom := by
      exact Category.comp_id _
    rw [hT]
    have e := row_step F (α 0).hom
      (tensorIso (𝟭 D) (Y := fun l => A l.succ) rfl fun l => α l.succ).hom (x' 0)
      (row F (fun l => A' l.succ) (fun l => i l.succ) fun l => x' l.succ)
    rw [ih, h 0] at e
    exact e

/-- Isomorphisms of the colours in a row of outputs. -/
theorem corow_iso : ∀ {m : ℕ} {A A' : Fin m → D} (α : ∀ l, A' l ≅ (𝟭 D).obj (A l))
    (i : Fin (m + 1) → C) {x : ∀ l, F.obj (A l) ⊗ i l.succ ⟶ i l.castSucc}
    {x' : ∀ l, F.obj (A' l) ⊗ i l.succ ⟶ i l.castSucc}
    (_ : ∀ l, F.map (α l).hom ▷ _ ≫ x l = x' l),
      F.map (tensorIso (𝟭 D) rfl α).hom ▷ _ ≫ corow F A i x = corow F A' i x'
  | 0, _, _, _, i, _, _, _ => by
    have h : F.map (ε (𝟭 D)) ▷ i 0 ≫ η F ▷ i 0 ≫ (λ_ (i 0)).hom = η F ▷ i 0 ≫ (λ_ (i 0)).hom := by
      simp
    exact h
  | m + 1, A, A', α, i, x, x', h => by
    have ih := corow_iso (fun l => α l.succ) (fun l => i l.succ) fun l => h l.succ
    have hT : (tensorIso (𝟭 D) rfl α).hom =
        (α 0).hom ⊗ₘ (tensorIso (𝟭 D) rfl fun l => α l.succ).hom := by
      exact Category.comp_id _
    rw [hT]
    have e := corow_step F (α 0).hom (tensorIso (𝟭 D) rfl fun l => α l.succ).hom (x 0)
      (corow F (fun l => A l.succ) (fun l => i l.succ) fun l => x l.succ)
    rw [ih, h 0] at e
    exact e

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]

section Linear

variable {m n : ℕ} {A : Fin m → D} {B : Fin n → D} (f : tensorObj A ⟶ tensorObj B)
  (i : Fin (m + 1) → C) (j : Fin (n + 1) → C) (x : ∀ l, i l.castSucc ⟶ F.obj (A l) ⊗ i l.succ)
  (y : ∀ l, F.obj (B l) ⊗ j l.succ ⟶ j l.castSucc)

/-- **The weight of a coupon** is linear in the vector of every input. -/
theorem isLinearMap_couponWeight_left (l : Fin m) :
    IsLinearMap k fun v => couponWeight k F f i j (update x l v) y := by
  have h := isLinearMap_row (k := k) F A i x l
  unfold couponWeight
  split_ifs with h'
  · refine ⟨fun v v' => ?_, fun c v => ?_⟩
    · rw [h.map_add, Preadditive.add_comp, map_add]
    · rw [h.map_smul, Linear.smul_comp, map_smul]
  · exact ⟨fun _ _ => (add_zero 0).symm, fun _ _ => (smul_zero _).symm⟩

/-- **The weight of a coupon** is linear in the vector of every output. -/
theorem isLinearMap_couponWeight_right (l : Fin n) :
    IsLinearMap k fun v => couponWeight k F f i j x (update y l v) := by
  have h := isLinearMap_corow (k := k) F B j y l
  unfold couponWeight
  split_ifs with h'
  · refine ⟨fun v v' => ?_, fun c v => ?_⟩
    · rw [h.map_add]
      simp only [Preadditive.add_comp, Preadditive.comp_add, map_add]
    · rw [h.map_smul]
      simp only [Linear.smul_comp, Linear.comp_smul, map_smul]
  · exact ⟨fun _ _ => (add_zero 0).symm, fun _ _ => (smul_zero _).symm⟩

end Linear

/-- **The weight of a coupon for isomorphic colours.** -/
theorem couponWeight_iso {m m' n n' : ℕ} (hm : m' = m) (hn : n' = n) {A : Fin m → D}
    {A' : Fin m' → D} {B : Fin n → D} {B' : Fin n' → D} {f : tensorObj A ⟶ tensorObj B}
    {f' : tensorObj A' ⟶ tensorObj B'} (α : ∀ l, A' l ≅ (𝟭 D).obj (A (l.cast hm)))
    (β : ∀ l, B' l ≅ (𝟭 D).obj (B (l.cast hn)))
    (hf : (tensorIso (𝟭 D) hm α).hom ≫ f = f' ≫ (tensorIso (𝟭 D) hn β).hom)
    {i : Fin (m + 1) → C} {i' : Fin (m' + 1) → C} {j : Fin (n + 1) → C} {j' : Fin (n' + 1) → C}
    (hi : ∀ l, i' l = i (l.cast (congrArg Nat.succ hm)))
    (hj : ∀ l, j' l = j (l.cast (congrArg Nat.succ hn)))
    {x : ∀ l, i l.castSucc ⟶ F.obj (A l) ⊗ i l.succ}
    {x' : ∀ l, i' l.castSucc ⟶ F.obj (A' l) ⊗ i' l.succ}
    {y : ∀ l, F.obj (B l) ⊗ j l.succ ⟶ j l.castSucc}
    {y' : ∀ l, F.obj (B' l) ⊗ j' l.succ ⟶ j' l.castSucc}
    (hx : ∀ l, x' l ≫ (F.map (α l).hom ⊗ₘ eqToHom (hi l.succ)) =
      eqToHom (hi l.castSucc) ≫ x (l.cast hm))
    (hy : ∀ l, (F.map (β l).hom ⊗ₘ eqToHom (hj l.succ)) ≫ y (l.cast hn) =
      y' l ≫ eqToHom (hj l.castSucc)) :
    couponWeight k F f' i' j' x' y' = couponWeight k F f i j x y := by
  subst hm hn
  obtain rfl : i' = i := funext hi
  obtain rfl : j' = j := funext hj
  have hx' := row_iso F (A := A) α i' (x := x) (x' := x') fun l => by
    simpa [MonoidalCategory.tensorHom_def] using hx l
  have hy' := corow_iso F (A := B) β j' (x := y) (x' := y') fun l => by
    simpa [MonoidalCategory.tensorHom_def] using hy l
  unfold couponWeight
  by_cases h : j' 0 = i' 0 ∧ i' (Fin.last _) = j' (Fin.last _)
  · rw [dif_pos h, dif_pos h, ← hx', ← hy']
    refine congrArg _ ?_
    simp only [Category.assoc]
    rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← F.map_comp,
      ← F.map_comp, hf]
    rfl
  · rw [dif_neg h, dif_neg h]

end Iso

end FurtherTheory.GraphHQFT

end
