/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.CellCovectors
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.WeightDegrees
import Canon.Lemmas.FurtherTheory.GraphHQFT.Row
import Canon.FurtherTheorems.GraphHQFT.StateSum

/-!
# The vectors of a row of strands

Vectors of the strands of a row, between the labels of the cells along the row, give a vector of the
whole row.

## Main definitions

* `FurtherTheorems.GraphHQFT.rowVector`, `FurtherTheorems.GraphHQFT.rowCovector`: the vector and the
  covector of a row.

## Main results

* `FurtherTheorems.GraphHQFT.row_eq`, `FurtherTheorems.GraphHQFT.corow_eq`: the composites at the base of
  a coupon are vectors and covectors of a row.
* `FurtherTheorems.GraphHQFT.rowVector_map`, `FurtherTheorems.GraphHQFT.rowCovector_map`: other labels.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT FurtherTheory.GraphHQFT
open Functor.LaxMonoidal Functor.OplaxMonoidal FieldTheoryResults.CouponRows

universe w w' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {γ : Grading G C} (S : BraidedGCrossed k G γ.GCentre) {ι : Type} (V : ι → γ.GCentre)
  {J J' I₀ : Type*} [DecidableEq J] [DecidableEq J'] (T : J → C)

/-- The vector of a row, for vectors of its strands. -/
def rowVector (X : ∀ (s : G × ι) (v : J) (y : Cell J I₀),
      T v ⟶ ((S.action.F s.1).obj (V s.2)).1 ⊗ T y.side)
    (t : J) : ∀ (r : List (G × ι)) (v : J) (_ : List (Cell J I₀)),
      T v ⟶ (rowObj S V r).1 ⊗ T t
  | [], v, [] => (endTo T t v ≫ (λ_ (T t)).inv : T v ⟶ 𝟙_ C ⊗ T t)
  | s :: r, v, y :: l =>
    X s v y ≫ ((S.action.F s.1).obj (V s.2)).1 ◁ rowVector X t r y.side l ≫ (α_ _ _ _).inv
  | [], _, _ :: _ => 0
  | _ :: _, _, [] => 0

/-- The covector of a row, for covectors of its strands. -/
def rowCovector (Y : ∀ (s : G × ι) (v : J) (y : Cell J I₀),
      ((S.action.F s.1).obj (V s.2)).1 ⊗ T y.side ⟶ T v)
    (t : J) : ∀ (r : List (G × ι)) (v : J) (_ : List (Cell J I₀)),
      (rowObj S V r).1 ⊗ T t ⟶ T v
  | [], v, [] => ((λ_ (T t)).hom ≫ fromSide T t v : 𝟙_ C ⊗ T t ⟶ T v)
  | s :: r, v, y :: l =>
    (α_ _ _ _).hom ≫ ((S.action.F s.1).obj (V s.2)).1 ◁ rowCovector Y t r y.side l ≫ Y s v y
  | [], _, _ :: _ => 0
  | _ :: _, _, [] => 0

section Row

variable {T S V} (X : ∀ (s : G × ι) (v : J) (y : Cell J I₀),
    T v ⟶ ((S.action.F s.1).obj (V s.2)).1 ⊗ T y.side)
  (Y : ∀ (s : G × ι) (v : J) (y : Cell J I₀), ((S.action.F s.1).obj (V s.2)).1 ⊗ T y.side ⟶ T v)

theorem rowVector_eqToHom (t : J) {r r' : List (G × ι)} (hr : r = r') {v v' : J} (hv : v = v')
    {l l' : List (Cell J I₀)} (hl : l = l') :
    rowVector S V T X t r v l ≫ (eqToHom (congrArg (rowObj S V) hr)).f ▷ T t =
      eqToHom (congrArg T hv) ≫ rowVector S V T X t r' v' l' := by
  subst hr hv hl
  simp

theorem rowCovector_eqToHom (t : J) {r r' : List (G × ι)} (hr : r = r') {v v' : J} (hv : v = v')
    {l l' : List (Cell J I₀)} (hl : l = l') :
    (eqToHom (congrArg (rowObj S V) hr)).f ▷ T t ≫ rowCovector S V T Y t r' v' l' =
      rowCovector S V T Y t r v l ≫ eqToHom (congrArg T hv) := by
  subst hr hv hl
  simp

variable {m : ℕ} (A : Fin m → γ.GCentre) (l : Fin m → G × ι)
  (θ : ∀ i, A i ≅ (S.action.F (l i).1).obj (V (l i).2)) (v : Fin (m + 1) → J)
  (y : Fin m → Cell J I₀)

/-- The composite of vectors at the base of a coupon is the vector of a row. -/
theorem row_eq (hy : ∀ i, (y i).side = v i.succ)
    (x : ∀ i : Fin m, T (v i.castSucc) ⟶ (A i).1 ⊗ T (v i.succ))
    (hx : ∀ i, x i ≫ (θ i).hom.f ▷ _ =
      X (l i) (v i.castSucc) (y i) ≫ _ ◁ eqToHom (congrArg T (hy i))) :
    row (Grading.GCentre.forget γ) A (fun i => T (v i)) x ≫ (rowIso S V rfl θ).hom.f ▷ _ =
      rowVector S V T X (v (Fin.last m)) (List.ofFn l) (v 0) (List.ofFn y) := by
  induction m with
  | zero =>
    change ((λ_ (T (v 0))).inv ≫ 𝟙 (𝟙_ C) ▷ T (v 0)) ≫ 𝟙 (𝟙_ C) ▷ T (v 0) =
      endTo T (v 0) (v 0) ≫ (λ_ (T (v 0))).inv
    simp [endTo]
  | succ m ih =>
    have h := ih (fun i => A i.succ) (fun i => l i.succ) (fun i => θ i.succ) (fun i => v i.succ)
      (fun i => y i.succ) (fun i => hy i.succ) (fun i => x i.succ) fun i => hx i.succ
    have h₁ := rowVector_eqToHom X (v (Fin.last (m + 1))) (List.ofFn_succ (f := l)).symm
      (rfl : v 0 = v 0) (List.ofFn_succ (f := y)).symm
    rw [eqToHom_refl, Category.id_comp] at h₁
    rw [← h₁]
    have h₂ := rowVector_eqToHom X (v (Fin.last (m + 1)))
      (rfl : List.ofFn (fun i => l i.succ) = List.ofFn fun i => l i.succ) (hy 0)
      (rfl : List.ofFn (fun i => y i.succ) = List.ofFn fun i => y i.succ)
    have h₃ : (eqToHom (congrArg (rowObj S V)
        (rfl : List.ofFn (fun i => l i.succ) = List.ofFn fun i => l i.succ))).f = 𝟙 _ := rfl
    rw [h₃, id_whiskerRight, Category.comp_id] at h₂
    have key : ∀ {a b c A W A₁ W₁ Q : C} (x : a ⟶ A ⊗ b) (r : b ⟶ W ⊗ c) (f : A ⟶ A₁)
        (g : W ⟶ W₁) (e : A₁ ⊗ W₁ ⟶ Q),
        (x ≫ A ◁ r ≫ (α_ A W c).inv ≫ 𝟙 (A ⊗ W) ▷ c) ≫ ((f ⊗ₘ g) ≫ e) ▷ c =
          ((x ≫ f ▷ b) ≫ A₁ ◁ (r ≫ g ▷ c) ≫ (α_ A₁ W₁ c).inv) ≫ e ▷ c := by
      intro a b c A W A₁ W₁ Q x r f g e
      have h := whisker_exchange_assoc f (r ≫ g ▷ c) ((α_ A₁ W₁ c).inv ≫ e ▷ c)
      simp only [Category.assoc, ← h]
      simp [MonoidalCategory.tensorHom_def']
    refine (key _ _ _ _ _).trans (congrArg (· ≫ _) ?_)
    refine (congrArg₂ (fun f g => f ≫ _ ◁ g ≫ _) (hx 0) h).trans ?_
    change (X (l 0) (v 0) (y 0) ≫ _ ◁ _) ≫ _ =
      X (l 0) (v 0) (y 0) ≫ _ ◁ rowVector _ _ _ _ _ _ _ _ ≫ _
    rw [h₂, MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc]
    rfl

/-- The composite of covectors at the base of a coupon is the covector of a row. -/
theorem corow_eq (hy : ∀ i, v i.succ = (y i).side)
    (x : ∀ i : Fin m, (A i).1 ⊗ T (v i.succ) ⟶ T (v i.castSucc))
    (hx : ∀ i, (θ i).inv.f ▷ _ ≫ x i =
      _ ◁ eqToHom (congrArg T (hy i)) ≫ Y (l i) (v i.castSucc) (y i)) :
    (rowIso S V rfl θ).inv.f ▷ _ ≫ corow (Grading.GCentre.forget γ) A (fun i => T (v i)) x =
      rowCovector S V T Y (v (Fin.last m)) (List.ofFn l) (v 0) (List.ofFn y) := by
  induction m with
  | zero =>
    change 𝟙 (𝟙_ C) ▷ T (v 0) ≫ 𝟙 (𝟙_ C) ▷ T (v 0) ≫ (λ_ (T (v 0))).hom =
      (λ_ (T (v 0))).hom ≫ fromSide T (v 0) (v 0)
    simp [fromSide]
  | succ m ih =>
    have h := ih (fun i => A i.succ) (fun i => l i.succ) (fun i => θ i.succ) (fun i => v i.succ)
      (fun i => y i.succ) (fun i => hy i.succ) (fun i => x i.succ) fun i => hx i.succ
    have h₁ := rowCovector_eqToHom Y (v (Fin.last (m + 1))) (List.ofFn_succ (f := l))
      (rfl : v 0 = v 0) (List.ofFn_succ (f := y))
    rw [eqToHom_refl, Category.comp_id] at h₁
    rw [← h₁]
    have h₂ := rowCovector_eqToHom Y (v (Fin.last (m + 1)))
      (rfl : List.ofFn (fun i => l i.succ) = List.ofFn fun i => l i.succ) (hy 0)
      (rfl : List.ofFn (fun i => y i.succ) = List.ofFn fun i => y i.succ)
    have h₃ : (eqToHom (congrArg (rowObj S V)
        (rfl : List.ofFn (fun i => l i.succ) = List.ofFn fun i => l i.succ))).f = 𝟙 _ := rfl
    rw [h₃, id_whiskerRight, Category.id_comp] at h₂
    have key : ∀ {a b c A W A₁ W₁ Q : C} (x : A ⊗ b ⟶ a) (r : W ⊗ c ⟶ b) (f : A₁ ⟶ A)
        (g : W₁ ⟶ W) (e : Q ⟶ A₁ ⊗ W₁),
        (e ≫ (f ⊗ₘ g)) ▷ c ≫ 𝟙 (A ⊗ W) ▷ c ≫ (α_ A W c).hom ≫ A ◁ r ≫ x =
          e ▷ c ≫ (α_ A₁ W₁ c).hom ≫ A₁ ◁ (g ▷ c ≫ r) ≫ f ▷ b ≫ x := by
      intro a b c A W A₁ W₁ Q x r f g e
      rw [whisker_exchange_assoc f (g ▷ c ≫ r) x]
      simp [MonoidalCategory.tensorHom_def]
    refine (key _ _ _ _ _).trans (congrArg (_ ≫ ·) ?_)
    refine (congrArg₂ (fun f g => (α_ _ _ _).hom ≫ _ ◁ g ≫ f) (hx 0) h).trans ?_
    change _ ≫ _ ◁ _ ≫ _ ◁ _ ≫ Y (l 0) (v 0) (y 0) =
      (α_ _ _ _).hom ≫ _ ◁ rowCovector _ _ _ _ _ _ _ _ ≫ Y (l 0) (v 0) (y 0)
    rw [← MonoidalCategory.whiskerLeft_comp_assoc]
    exact congrArg (fun f => _ ≫ _ ◁ f ≫ _) h₂.symm

end Row

section Map

variable {T : J' → C} {e : J → J'} (he : Function.Injective e)

include he

omit [MonoidalCategory C] [MonoidalPreadditive C] in
theorem endTo_comp (t v : J) : endTo (fun j => T (e j)) t v = endTo T (e t) (e v) := by
  by_cases h : v = t
  · subst h
    simp [endTo]
  · simp [endTo, h, he.ne h]

omit [MonoidalCategory C] [MonoidalPreadditive C] in
theorem fromSide_comp (t v : J) : fromSide (fun j => T (e j)) t v = fromSide T (e t) (e v) := by
  by_cases h : t = v
  · subst h
    simp [fromSide]
  · simp [fromSide, h, he.ne h]

/-- The vector of a row with other labels. -/
theorem rowVector_map (X : ∀ (s : G × ι) (v : J') (y : Cell J' I₀),
      T v ⟶ ((S.action.F s.1).obj (V s.2)).1 ⊗ T y.side) (t : J) :
    ∀ (r : List (G × ι)) (v : J) (l : List (Cell J I₀)),
      rowVector S V (fun j => T (e j)) (fun s v y => X s (e v) (y.map e)) t r v l =
        rowVector S V T X (e t) r (e v) (l.map (Cell.map e))
  | [], v, [] => by
    simp only [rowVector, List.map_nil, endTo_comp he]
    rfl
  | s :: r, v, y :: l => by
    have h := rowVector_map X t r y.side l
    exact congrArg (fun f => X s (e v) (y.map e) ≫ _ ◁ f ≫ _) h
  | [], _, _ :: _ => rfl
  | _ :: _, _, [] => rfl

/-- The covector of a row with other labels. -/
theorem rowCovector_map (Y : ∀ (s : G × ι) (v : J') (y : Cell J' I₀),
      ((S.action.F s.1).obj (V s.2)).1 ⊗ T y.side ⟶ T v) (t : J) :
    ∀ (r : List (G × ι)) (v : J) (l : List (Cell J I₀)),
      rowCovector S V (fun j => T (e j)) (fun s v y => Y s (e v) (y.map e)) t r v l =
        rowCovector S V T Y (e t) r (e v) (l.map (Cell.map e))
  | [], v, [] => by
    simp only [rowCovector, List.map_nil, fromSide_comp he]
    rfl
  | s :: r, v, y :: l => by
    have h := rowCovector_map Y t r y.side l
    exact congrArg (fun f => _ ≫ _ ◁ f ≫ Y s (e v) (y.map e)) h
  | [], _, _ :: _ => rfl
  | _ :: _, _, [] => rfl

end Map

end FurtherTheorems.GraphHQFT

end
