/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheorems.GraphHQFT.StateSum
import Mathlib.LinearAlgebra.Multilinear.Curry

/-!
# Rows of vectors are multilinear

The composites of the vectors at the inputs and at the outputs of a coupon are multilinear.

## Main results

* `MultilinearMap.exists_cons`: multilinear maps from a bilinear map and a multilinear one.
* `FurtherTheory.GraphHQFT.exists_row_eq`, `FurtherTheory.GraphHQFT.exists_corow_eq`: inputs and
  outputs.
-/

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v'' v u' u

noncomputable section

/-- A bilinear map, at the first vector and at a multilinear map of the other ones, is
multilinear. -/
theorem MultilinearMap.exists_cons {R : Type*} [CommSemiring R] {m : ℕ} {M : Fin (m + 1) → Type*}
    [∀ l, AddCommMonoid (M l)] [∀ l, Module R (M l)] {N P : Type*} [AddCommMonoid N] [Module R N]
    [AddCommMonoid P] [Module R P] (B : M 0 →ₗ[R] N →ₗ[R] P)
    (φ : MultilinearMap R (fun l : Fin m => M l.succ) N) :
    ∃ ψ : MultilinearMap R M P, ∀ x, ψ x = B (x 0) (φ fun l => x l.succ) :=
  ⟨LinearMap.uncurryLeft
    { toFun x := (B x).compMultilinearMap φ
      map_add' x y := by ext; simp
      map_smul' a x := by ext; simp }, fun _ => rfl⟩

namespace FurtherTheory.GraphHQFT

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {D : Type u'} [Category.{v''} D] [MonoidalCategory D] (F : D ⥤ C) [F.Monoidal]

/-- The composite of the vectors at the inputs of a coupon. -/
theorem exists_row_eq {m : ℕ} (A : Fin m → D) (i : Fin (m + 1) → C) :
    ∃ φ : MultilinearMap k (fun l : Fin m => (i l.castSucc ⟶ F.obj (A l) ⊗ i l.succ))
      (i 0 ⟶ F.obj (tensorObj A) ⊗ i (Fin.last m)), ∀ x, φ x = row F A i x := by
  induction m with
  | zero => exact ⟨MultilinearMap.constOfIsEmpty k _ _, fun x => rfl⟩
  | succ m ih =>
    obtain ⟨φ, hφ⟩ := ih (fun l => A l.succ) fun l => i l.succ
    obtain ⟨ψ, hψ⟩ := MultilinearMap.exists_cons
      (M := fun l : Fin (m + 1) => (i l.castSucc ⟶ F.obj (A l) ⊗ i l.succ))
      ((Linear.comp (i 0) (F.obj (A 0) ⊗ i 1) (F.obj (tensorObj A) ⊗ i (Fin.last (m + 1)))).compl₂
        (Linear.rightComp k _ ((α_ _ _ _).inv ≫ μ F _ _ ▷ _) ∘ₗ
          (tensorLeft (F.obj (A 0))).mapLinearMap k)) φ
    exact ⟨ψ, fun x => (hψ x).trans (congrArg _ (hφ _))⟩

/-- The composite of the vectors at the outputs of a coupon. -/
theorem exists_corow_eq {m : ℕ} (A : Fin m → D) (i : Fin (m + 1) → C) :
    ∃ φ : MultilinearMap k (fun l : Fin m => (F.obj (A l) ⊗ i l.succ ⟶ i l.castSucc))
      (F.obj (tensorObj A) ⊗ i (Fin.last m) ⟶ i 0), ∀ x, φ x = corow F A i x := by
  induction m with
  | zero => exact ⟨MultilinearMap.constOfIsEmpty k _ _, fun x => rfl⟩
  | succ m ih =>
    obtain ⟨φ, hφ⟩ := ih (fun l => A l.succ) fun l => i l.succ
    obtain ⟨ψ, hψ⟩ := MultilinearMap.exists_cons
      (M := fun l : Fin (m + 1) => (F.obj (A l) ⊗ i l.succ ⟶ i l.castSucc))
      ((Linear.comp (F.obj (tensorObj A) ⊗ i (Fin.last (m + 1))) (F.obj (A 0) ⊗ i 1)
        (i 0)).flip.compl₂ (Linear.leftComp k _ (δ F _ _ ▷ _ ≫ (α_ _ _ _).hom) ∘ₗ
          (tensorLeft (F.obj (A 0))).mapLinearMap k)) φ
    exact ⟨ψ, fun x => (hψ x).trans <| (congrArg _ (hφ _)).trans <|
      (Category.assoc _ _ _).trans (Category.assoc _ _ _)⟩

end FurtherTheory.GraphHQFT

end
