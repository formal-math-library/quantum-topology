/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.CouponSlide

/-!
# A coupon in front of a face

If a new face `J` is behind a coupon and behind all of its strands, then the weight of the coupon is
multiplied by the dimension of `J`.

## Main definitions

* `FurtherTheory.GraphHQFT.inFront`: the vector of a strand in front of a face.

## Main results

* `FurtherTheory.GraphHQFT.couponWeight_inFront`
-/

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v'' v u' u

noncomputable section

namespace FurtherTheory.GraphHQFT

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (J : C) {U i j : C}

/-- **The vector of a strand in front of the face** `J`. -/
def inFront (x : i ⟶ U ⊗ j) : i ⊗ J ⟶ U ⊗ j ⊗ J :=
  x ▷ J ≫ (α_ U j J).hom

variable {D : Type u'} [Category.{v''} D] [MonoidalCategory D] (F : D ⥤ C) [F.Monoidal]

theorem asOutput_inFront [RightRigidCategory D] [PivotalCategoryB D] (U : D) (e : Bool)
    (x : i ⟶ F.obj (signed (e != false) U) ⊗ j) :
    asOutput F U e (inFront J x) = (α_ _ _ _).inv ≫ asOutput F U e x ▷ J := by
  simp only [asOutput, inFront]
  monoidal

theorem inFront_step {a b : D} {l : C} (x : i ⟶ F.obj a ⊗ j) (r : j ⟶ F.obj b ⊗ l) :
    inFront J x ≫ F.obj a ◁ inFront J r ≫ (α_ _ _ _).inv ≫ μ F a b ▷ (l ⊗ J) =
      inFront J (x ≫ F.obj a ◁ r ≫ (α_ _ _ _).inv ≫ μ F a b ▷ l) := by
  simp only [inFront]
  monoidal

/-- **A row of strands in front of a face.** -/
theorem row_inFront : ∀ {m : ℕ} (A : Fin m → D) (i : Fin (m + 1) → C)
    (x : ∀ l, i l.castSucc ⟶ F.obj (A l) ⊗ i l.succ),
      row F A (fun l => i l ⊗ J) (fun l => inFront J (x l)) = inFront J (row F A i x)
  | 0, _, i, _ => by
    change (λ_ (i 0 ⊗ J)).inv ≫ ε F ▷ (i 0 ⊗ J) =
      ((λ_ (i 0)).inv ≫ ε F ▷ i 0) ▷ J ≫ (α_ _ _ _).hom
    monoidal
  | m + 1, A, i, x => by
    have ih := row_inFront (fun l => A l.succ) (fun l => i l.succ) fun l => x l.succ
    rw [row_succ, ih]
    exact inFront_step J F _ _

theorem corow_inFront_step {a b : D} {l : C} (x : F.obj a ⊗ j ⟶ i) (r : F.obj b ⊗ l ⟶ j) :
    δ F a b ▷ (l ⊗ J) ≫ (α_ _ _ _).hom ≫ F.obj a ◁ ((α_ _ _ _).inv ≫ r ▷ J) ≫
        (α_ _ _ _).inv ≫ x ▷ J =
      (α_ _ _ _).inv ≫ (δ F a b ▷ l ≫ (α_ _ _ _).hom ≫ F.obj a ◁ r ≫ x) ▷ J := by
  monoidal

/-- **A row of outputs in front of a face.** -/
theorem corow_inFront : ∀ {m : ℕ} (A : Fin m → D) (i : Fin (m + 1) → C)
    (x : ∀ l, F.obj (A l) ⊗ i l.succ ⟶ i l.castSucc),
      corow F A (fun l => i l ⊗ J) (fun l => (α_ _ _ _).inv ≫ x l ▷ J) =
        (α_ _ _ _).inv ≫ corow F A i x ▷ J
  | 0, _, i, _ => by
    change η F ▷ (i 0 ⊗ J) ≫ (λ_ (i 0 ⊗ J)).hom =
      (α_ _ _ _).inv ≫ (η F ▷ i 0 ≫ (λ_ (i 0)).hom) ▷ J
    monoidal
  | m + 1, A, i, x => by
    have ih := corow_inFront (fun l => A l.succ) (fun l => i l.succ) fun l => x l.succ
    rw [corow_succ, ih]
    exact corow_inFront_step J F _ _

theorem inFront_comp {I K i₀ i₁ j₀ j₁ : C} (r : i₀ ⟶ I ⊗ i₁) (φ : I ⟶ K) (c : K ⊗ j₁ ⟶ j₀)
    (h₀ : j₀ = i₀) (h₁ : i₁ = j₁) (h₀' : j₀ ⊗ J = i₀ ⊗ J) (h₁' : i₁ ⊗ J = j₁ ⊗ J) :
    inFront J r ≫ φ ▷ _ ≫ _ ◁ eqToHom h₁' ≫ ((α_ _ _ _).inv ≫ c ▷ J) ≫ eqToHom h₀' =
      (r ≫ φ ▷ _ ≫ _ ◁ eqToHom h₁ ≫ c ≫ eqToHom h₀) ▷ J := by
  subst h₀ h₁
  simp only [inFront, eqToHom_refl]
  monoidal

end Monoidal

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {D : Type u'} [Category.{v''} D]
  [MonoidalCategory D] (F : D ⥤ C) [F.Monoidal]

/-- **The weight of a coupon in front of a face** `J`. -/
theorem couponWeight_inFront (J : C) {m n : ℕ} {A : Fin m → D} {B : Fin n → D}
    (f : tensorObj A ⟶ tensorObj B) {i : Fin (m + 1) → C} {j : Fin (n + 1) → C} (h₀ : j 0 = i 0)
    (h₁ : i (Fin.last m) = j (Fin.last n)) (x : ∀ l, i l.castSucc ⟶ F.obj (A l) ⊗ i l.succ)
    (y : ∀ l, F.obj (B l) ⊗ j l.succ ⟶ j l.castSucc) :
    couponWeight k F f (fun l => i l ⊗ J) (fun l => j l ⊗ J) (fun l => inFront J (x l))
        (fun l => (α_ _ _ _).inv ≫ y l ▷ J) =
      StateSum.sphericalTrace k J (𝟙 J) * couponWeight k F f i j x y := by
  rw [couponWeight, couponWeight, dif_pos ⟨congrArg (· ⊗ J) h₀, congrArg (· ⊗ J) h₁⟩,
    dif_pos ⟨h₀, h₁⟩, row_inFront, corow_inFront, mul_comm, ← sphericalTrace_tensorHom,
    tensorHom_id]
  exact congrArg _ (inFront_comp J _ _ _ h₀ h₁ _ _)

end FurtherTheory.GraphHQFT

end
