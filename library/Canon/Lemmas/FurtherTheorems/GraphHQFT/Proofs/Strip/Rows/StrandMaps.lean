/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.Strand

/-!
# The vector of a row is natural

Morphisms between the objects in front of a row of triangles, and between those behind it, commute
with the vector of a strand that passes the row.

## Main definitions

* `FurtherTheory.GraphHQFT.objFrontOf`: the objects in front of a strand.

## Main results

* `FurtherTheory.GraphHQFT.whiskerRight_rowStrand`, `whiskerLeft_rowStrand`.
* `FurtherTheory.GraphHQFT.rowStrand_true_true`, `rowStrand_false_false`: two triangles with the
  same mark.
* `FurtherTheory.GraphHQFT.rowStrand_front`, `rowStrand_back`: two faces as one.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT

universe w v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {U V : C} (y : ∀ L R : C, L ⟶ V ⊗ R)
  (κ : ∀ A : C, A ⊗ V ⟶ U ⊗ A)

/-- The objects in front of a strand that passes a row, if it begins behind `A`. -/
def objFrontOf (ts : List (Step C)) (A : C) : C :=
  ts.foldl (fun A t => if t.mark then A ⊗ t.ob true 0 else A) A

/-- **Morphisms between the objects in front of a row.** -/
theorem whiskerRight_rowStrand {P : C → Prop}
    (hκ : ∀ {A A' : C}, P A → P A' → ∀ a : A ⟶ A', a ▷ V ≫ κ A' = κ A ≫ U ◁ a)
    (ts : List (Step C)) {A A' : C} (h : P (objFrontOf ts A)) (h' : P (objFrontOf ts A'))
    (a : A ⟶ A') (L R B : C) : a ▷ (L ⊗ B) ≫ rowStrand k y κ ts A' L R B =
      rowStrand k y κ ts A L R B ≫ U ◁ a ▷ (R ⊗ B) := by
  induction ts generalizing A A' L R B with
  | nil =>
    change a ▷ (L ⊗ B) ≫ (A' ◁ y L R ▷ B ⊗≫ κ A' ▷ (R ⊗ B) ⊗≫ 𝟙 _) =
      (A ◁ y L R ▷ B ⊗≫ κ A ▷ (R ⊗ B) ⊗≫ 𝟙 _) ≫ U ◁ a ▷ (R ⊗ B)
    have hκ' : a ▷ V ≫ κ A' = κ A ≫ U ◁ a := hκ h h' a
    calc _ = (a ▷ (L ⊗ B) ≫ A' ◁ y L R ▷ B) ⊗≫ κ A' ▷ (R ⊗ B) ⊗≫ 𝟙 _ := by monoidal
      _ = A ◁ y L R ▷ B ⊗≫ (a ▷ V ≫ κ A') ▷ (R ⊗ B) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
      _ = _ := by
        rw [hκ']
        monoidal
  | cons t ts ih =>
    obtain ⟨_ | _, ob, s⟩ := t
    · simp only [rowStrand_cons_false]
      have ih' : a ▷ (ob true 0 ⊗ ob true 2 ⊗ B) ≫
          rowStrand k y κ ts A' (ob true 0) (ob false 0) (ob true 2 ⊗ B) =
            rowStrand k y κ ts A (ob true 0) (ob false 0) (ob true 2 ⊗ B) ≫ U ◁ a ▷ _ :=
        ih h h' a _ _ _
      calc _ = (a ▷ (L ⊗ B) ≫ A' ◁ vec k L (ob true 0 ⊗ ob true 2) (s true) ▷ B) ⊗≫
            rowStrand k y κ ts A' (ob true 0) (ob false 0) (ob true 2 ⊗ B) ⊗≫
              U ◁ A' ◁ covec k R (ob false 0 ⊗ ob true 2) (s false) ▷ B := by monoidal
        _ = A ◁ vec k L (ob true 0 ⊗ ob true 2) (s true) ▷ B ⊗≫ (a ▷ (ob true 0 ⊗ ob true 2 ⊗ B) ≫
            rowStrand k y κ ts A' (ob true 0) (ob false 0) (ob true 2 ⊗ B)) ⊗≫
              U ◁ A' ◁ covec k R (ob false 0 ⊗ ob true 2) (s false) ▷ B := by
          rw [← whisker_exchange]
          monoidal
        _ = A ◁ vec k L (ob true 0 ⊗ ob true 2) (s true) ▷ B ⊗≫
            rowStrand k y κ ts A (ob true 0) (ob false 0) (ob true 2 ⊗ B) ⊗≫
              U ◁ (a ▷ ((ob false 0 ⊗ ob true 2) ⊗ B) ≫
                A' ◁ covec k R (ob false 0 ⊗ ob true 2) (s false) ▷ B) := by
          rw [ih']
          monoidal
        _ = _ := by
          rw [← whisker_exchange]
          monoidal
    · simp only [rowStrand_cons_true]
      have ih' : a ▷ ob true 0 ▷ (ob true 2 ⊗ B) ≫
          rowStrand k y κ ts (A' ⊗ ob true 0) (ob true 2) (ob false 2) B =
            rowStrand k y κ ts (A ⊗ ob true 0) (ob true 2) (ob false 2) B ≫ U ◁ a ▷ ob true 0 ▷ _ :=
        ih h h' (a ▷ ob true 0) _ _ _
      calc _ = (a ▷ (L ⊗ B) ≫ A' ◁ vec k L (ob true 0 ⊗ ob true 2) (s true) ▷ B) ⊗≫
            rowStrand k y κ ts (A' ⊗ ob true 0) (ob true 2) (ob false 2) B ⊗≫
              U ◁ A' ◁ covec k R (ob true 0 ⊗ ob false 2) (s false) ▷ B := by monoidal
        _ = A ◁ vec k L (ob true 0 ⊗ ob true 2) (s true) ▷ B ⊗≫ (a ▷ ob true 0 ▷ (ob true 2 ⊗ B) ≫
            rowStrand k y κ ts (A' ⊗ ob true 0) (ob true 2) (ob false 2) B) ⊗≫
              U ◁ A' ◁ covec k R (ob true 0 ⊗ ob false 2) (s false) ▷ B := by
          rw [← whisker_exchange]
          monoidal
        _ = A ◁ vec k L (ob true 0 ⊗ ob true 2) (s true) ▷ B ⊗≫
            rowStrand k y κ ts (A ⊗ ob true 0) (ob true 2) (ob false 2) B ⊗≫
              U ◁ (a ▷ ((ob true 0 ⊗ ob false 2) ⊗ B) ≫
                A' ◁ covec k R (ob true 0 ⊗ ob false 2) (s false) ▷ B) := by
          rw [ih']
          monoidal
        _ = _ := by
          rw [← whisker_exchange]
          monoidal

/-- **Morphisms between the objects behind a row.** -/
theorem whiskerLeft_rowStrand (ts : List (Step C)) (A L R : C) {B B' : C} (b : B ⟶ B') :
    A ◁ L ◁ b ≫ rowStrand k y κ ts A L R B' = rowStrand k y κ ts A L R B ≫ U ◁ A ◁ R ◁ b := by
  induction ts generalizing A L R B B' with
  | nil =>
    change A ◁ L ◁ b ≫ (A ◁ y L R ▷ B' ⊗≫ κ A ▷ (R ⊗ B') ⊗≫ 𝟙 _) =
      (A ◁ y L R ▷ B ⊗≫ κ A ▷ (R ⊗ B) ⊗≫ 𝟙 _) ≫ U ◁ A ◁ R ◁ b
    calc _ = A ◁ (L ◁ b ≫ y L R ▷ B') ⊗≫ κ A ▷ (R ⊗ B') ⊗≫ 𝟙 _ := by monoidal
      _ = A ◁ y L R ▷ B ⊗≫ ((A ⊗ V) ◁ R ◁ b ≫ κ A ▷ (R ⊗ B')) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        monoidal
      _ = _ := by
        rw [whisker_exchange]
        monoidal
  | cons t ts ih =>
    obtain ⟨_ | _, ob, s⟩ := t
    · simp only [rowStrand_cons_false]
      calc _ = A ◁ (L ◁ b ≫ vec k L (ob true 0 ⊗ ob true 2) (s true) ▷ B') ⊗≫
            rowStrand k y κ ts A (ob true 0) (ob false 0) (ob true 2 ⊗ B') ⊗≫
              U ◁ A ◁ covec k R (ob false 0 ⊗ ob true 2) (s false) ▷ B' := by monoidal
        _ = A ◁ vec k L (ob true 0 ⊗ ob true 2) (s true) ▷ B ⊗≫ (A ◁ ob true 0 ◁ ob true 2 ◁ b ≫
            rowStrand k y κ ts A (ob true 0) (ob false 0) (ob true 2 ⊗ B')) ⊗≫
              U ◁ A ◁ covec k R (ob false 0 ⊗ ob true 2) (s false) ▷ B' := by
          rw [whisker_exchange]
          monoidal
        _ = A ◁ vec k L (ob true 0 ⊗ ob true 2) (s true) ▷ B ⊗≫
            rowStrand k y κ ts A (ob true 0) (ob false 0) (ob true 2 ⊗ B) ⊗≫
              U ◁ A ◁ ((ob false 0 ⊗ ob true 2) ◁ b ≫
                covec k R (ob false 0 ⊗ ob true 2) (s false) ▷ B') := by
          rw [ih]
          monoidal
        _ = _ := by
          rw [whisker_exchange]
          monoidal
    · simp only [rowStrand_cons_true]
      calc _ = A ◁ (L ◁ b ≫ vec k L (ob true 0 ⊗ ob true 2) (s true) ▷ B') ⊗≫
            rowStrand k y κ ts (A ⊗ ob true 0) (ob true 2) (ob false 2) B' ⊗≫
              U ◁ A ◁ covec k R (ob true 0 ⊗ ob false 2) (s false) ▷ B' := by monoidal
        _ = A ◁ vec k L (ob true 0 ⊗ ob true 2) (s true) ▷ B ⊗≫ ((A ⊗ ob true 0) ◁ ob true 2 ◁ b ≫
            rowStrand k y κ ts (A ⊗ ob true 0) (ob true 2) (ob false 2) B') ⊗≫
              U ◁ A ◁ covec k R (ob true 0 ⊗ ob false 2) (s false) ▷ B' := by
          rw [whisker_exchange]
          monoidal
        _ = A ◁ vec k L (ob true 0 ⊗ ob true 2) (s true) ▷ B ⊗≫
            rowStrand k y κ ts (A ⊗ ob true 0) (ob true 2) (ob false 2) B ⊗≫
              U ◁ A ◁ ((ob true 0 ⊗ ob false 2) ◁ b ≫
                covec k R (ob true 0 ⊗ ob false 2) (s false) ▷ B') := by
          rw [ih]
          monoidal
        _ = _ := by
          rw [whisker_exchange]
          monoidal

/-- **Two triangles with the mark `true`.** -/
theorem rowStrand_true_true (ob ob' : Bool → Fin 3 → C) (s s' : Bool → ℕ) (ts : List (Step C))
    (A L R B : C) : rowStrand k y κ (⟨true, ob, s⟩ :: ⟨true, ob', s'⟩ :: ts) A L R B =
      A ◁ sideVec k true L (ob true 2) (ob true 0) (ob' true 0) (ob' true 2)
        (fun b => bif b then s true else s' true) ▷ B ≫ (𝟙 _ ⊗≫
          rowStrand k y κ ts ((A ⊗ ob true 0) ⊗ ob' true 0) (ob' true 2) (ob' false 2) B ⊗≫ 𝟙 _) ≫
            U ◁ A ◁ sideCovec k true R (ob false 2) (ob true 0) (ob' true 0) (ob' false 2)
              (fun b => bif b then s false else s' false) ▷ B := by
  simp only [rowStrand_cons_true, sideVec, sideCovec, cond_true, cond_false]
  monoidal

/-- **Two triangles with the mark `false`.** -/
theorem rowStrand_false_false (ob ob' : Bool → Fin 3 → C) (s s' : Bool → ℕ) (ts : List (Step C))
    (A L R B : C) : rowStrand k y κ (⟨false, ob, s⟩ :: ⟨false, ob', s'⟩ :: ts) A L R B =
      A ◁ sideVec k false L (ob true 0) (ob' true 0) (ob' true 2) (ob true 2)
        (fun b => bif b then s true else s' true) ▷ B ≫ (𝟙 _ ⊗≫
          rowStrand k y κ ts A (ob' true 0) (ob' false 0) (ob' true 2 ⊗ ob true 2 ⊗ B) ⊗≫ 𝟙 _) ≫
            U ◁ A ◁ sideCovec k false R (ob false 0) (ob' false 0) (ob' true 2) (ob true 2)
              (fun b => bif b then s false else s' false) ▷ B := by
  simp only [rowStrand_cons_false, sideVec, sideCovec, cond_true, cond_false]
  monoidal

section Side

variable (ts : List (Step C)) (A B L L' R R' J X Y : C) (s s' : Bool → ℕ)

/-- **Two faces in front of a row** as one face. -/
theorem rowStrand_front {P : C → Prop}
    (hκ : ∀ {A A' : C}, P A → P A' → ∀ a : A ⟶ A', a ▷ V ≫ κ A' = κ A ≫ U ◁ a)
    (h : P (objFrontOf ts (A ⊗ J))) (h' : P (objFrontOf ts ((A ⊗ X) ⊗ Y))) :
    A ◁ sideVec k false L J X Y L' s ▷ B ≫ (𝟙 _ ⊗≫ rowStrand k y κ ts ((A ⊗ X) ⊗ Y) L' R' B ⊗≫
        𝟙 _) ≫ U ◁ A ◁ sideCovec k false R J X Y R' s' ▷ B =
      A ◁ vec k L (J ⊗ L') (s true) ▷ B ⊗≫ rowStrand k y κ ts (A ⊗ J) L' R' B ⊗≫
        U ◁ A ◁ ((vec k J (X ⊗ Y) (s false) ≫ covec k J (X ⊗ Y) (s' false)) ▷ R' ≫
          covec k R (J ⊗ R') (s' true)) ▷ B := by
  have key := whiskerRight_rowStrand (k := k) y κ hκ ts h h'
    (A ◁ vec k J (X ⊗ Y) (s false) ≫ (α_ A X Y).inv) L' R' B
  calc _ = A ◁ vec k L (J ⊗ L') (s true) ▷ B ⊗≫
        ((A ◁ vec k J (X ⊗ Y) (s false) ≫ (α_ A X Y).inv) ▷ (L' ⊗ B) ≫
          rowStrand k y κ ts ((A ⊗ X) ⊗ Y) L' R' B) ⊗≫
            U ◁ A ◁ (covec k J (X ⊗ Y) (s' false) ▷ R' ≫ covec k R (J ⊗ R') (s' true)) ▷ B := by
        simp only [sideVec, sideCovec]
        monoidal
    _ = _ := by
        rw [key]
        monoidal

/-- **Two faces behind a row** as one face. -/
theorem rowStrand_back :
    A ◁ sideVec k true L J L' X Y s ▷ B ≫ (𝟙 _ ⊗≫ rowStrand k y κ ts A L' R' (X ⊗ Y ⊗ B) ⊗≫
        𝟙 _) ≫ U ◁ A ◁ sideCovec k true R J R' X Y s' ▷ B =
      A ◁ vec k L (L' ⊗ J) (s true) ▷ B ⊗≫ rowStrand k y κ ts A L' R' (J ⊗ B) ⊗≫
        U ◁ A ◁ (R' ◁ (vec k J (X ⊗ Y) (s false) ≫ covec k J (X ⊗ Y) (s' false)) ≫
          covec k R (R' ⊗ J) (s' true)) ▷ B := by
  have key := whiskerLeft_rowStrand (k := k) y κ ts A L' R'
    (vec k J (X ⊗ Y) (s false) ▷ B ≫ (α_ X Y B).hom)
  calc _ = A ◁ vec k L (L' ⊗ J) (s true) ▷ B ⊗≫
        (A ◁ L' ◁ (vec k J (X ⊗ Y) (s false) ▷ B ≫ (α_ X Y B).hom) ≫
          rowStrand k y κ ts A L' R' (X ⊗ Y ⊗ B)) ⊗≫
            U ◁ A ◁ (R' ◁ covec k J (X ⊗ Y) (s' false) ≫ covec k R (R' ⊗ J) (s' true)) ▷ B := by
        simp only [sideVec, sideCovec]
        monoidal
    _ = _ := by
        rw [key]
        monoidal

end Side

end FurtherTheory.GraphHQFT

end
