/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.RowVector
import Canon.Lemmas.TensorCat.GCentre.InducedTrace

/-!
# The weight of a coupon by the vectors of its rows

The weight of a coupon is the trace of its colour between the vector of the row below it and the
covector of the row above it.

## Main result

* `FurtherTheory.GraphHQFT.couponWeight_eq_row`.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT FieldTheoryResults.SurgeryHQFT
open FieldTheoryResults.CouponRows (Cell)
open FurtherTheorems.GraphHQFT (rowVector rowCovector row_eq corow_eq)
open _root_.StateSum (scalarTraceForm)

universe w w' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {γ : Grading G C} {S : BraidedGCrossed k G γ.GCentre} {ι : Type} {V : ι → γ.GCentre}
  {J I₀ : Type*} [DecidableEq J] {T : J → C}

theorem eqToHom_comp_rowCovector (Y : ∀ (s : G × ι) (v : J) (y : Cell J I₀),
    ((S.action.F s.1).obj (V s.2)).1 ⊗ T y.side ⟶ T v) {t t' : J} (ht : t = t') {v v' : J}
    (hv : v' = v) (r : List (G × ι)) (l : List (Cell J I₀)) :
    (rowObj S V r).1 ◁ eqToHom (congrArg T ht) ≫ rowCovector S V T Y t' r v' l ≫
      eqToHom (congrArg T hv) = rowCovector S V T Y t r v l := by
  subst ht hv
  simp

variable [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]

/-- **The weight of a coupon** is the trace of the composite of the vectors of its strands with its
colour. -/
theorem couponWeight_eq_row {n m : ℕ} (e : m = n) {A : Fin n → γ.GCentre}
    {B : Fin m → γ.GCentre} (f : tensorObj A ⟶ tensorObj B) {l l' : Fin n → G × ι}
    {θ : ∀ i, A i ≅ (S.action.F (l i).1).obj (V (l i).2)}
    {θ' : ∀ i, B i ≅ (S.action.F (l' (i.cast e)).1).obj (V (l' (i.cast e)).2)}
    {f' : rowObj S V (List.ofFn l) ⟶ rowObj S V (List.ofFn l')}
    (hf : f ≫ (rowIso S V e θ').hom = (rowIso S V rfl θ).hom ≫ f')
    {v : Fin (n + 1) → J} {v' : Fin (m + 1) → J} (h₀ : v' 0 = v 0)
    (h₁ : v (Fin.last n) = v' (Fin.last m)) {z z' : Fin n → Cell J I₀}
    (hz : ∀ i, (z i).side = v i.succ) (hz' : ∀ i : Fin m, v' i.succ = (z' (i.cast e)).side)
    {X : ∀ (s : G × ι) (v : J) (y : Cell J I₀),
      T v ⟶ ((S.action.F s.1).obj (V s.2)).1 ⊗ T y.side}
    {Y : ∀ (s : G × ι) (v : J) (y : Cell J I₀),
      ((S.action.F s.1).obj (V s.2)).1 ⊗ T y.side ⟶ T v}
    {x : ∀ i : Fin n, T (v i.castSucc) ⟶ (A i).1 ⊗ T (v i.succ)}
    (hx : ∀ i, x i ≫ (θ i).hom.f ▷ _ =
      X (l i) (v i.castSucc) (z i) ≫ _ ◁ eqToHom (congrArg T (hz i)))
    {y : ∀ i : Fin m, (B i).1 ⊗ T (v' i.succ) ⟶ T (v' i.castSucc)}
    (hy : ∀ i, (θ' i).inv.f ▷ _ ≫ y i =
      _ ◁ eqToHom (congrArg T (hz' i)) ≫ Y (l' (i.cast e)) (v' i.castSucc) (z' (i.cast e))) :
    couponWeight k (Grading.GCentre.forget γ) f (fun i => T (v i)) (fun i => T (v' i)) x y =
      scalarTraceForm k (T (v 0)) (rowVector S V T X (v (Fin.last n)) (List.ofFn l) (v 0)
          (List.ofFn z) ≫ f'.f ▷ _ ≫
        rowCovector S V T Y (v (Fin.last n)) (List.ofFn l') (v 0) (List.ofFn z')) := by
  subst e
  have h₂ := row_eq X A l θ v z hz x hx
  have h₃ := corow_eq Y B l' θ' v' z' hz' y hy
  have h₄ : (Grading.GCentre.forget γ).map f = (rowIso S V rfl θ).hom.f ≫ f'.f ≫
      (rowIso S V rfl θ').inv.f := by
    have : f = (rowIso S V rfl θ).hom ≫ f' ≫ (rowIso S V rfl θ').inv := by
      rw [← Category.assoc, ← hf, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact congrArg (fun m => m.f) this
  refine (dif_pos ⟨congrArg T h₀, congrArg T h₁⟩).trans ?_
  rw [_root_.StateSum.sphericalTrace_eq_scalarTraceForm, ← h₂,
    ← eqToHom_comp_rowCovector Y h₁ h₀, ← h₃, h₄]
  refine congrArg _ ?_
  have key : ∀ {a P b Q Q' P' b' a' a'' : C} (r : a ⟶ P ⊗ b) (t : P ⟶ Q) (f : Q ⟶ Q')
      (t' : Q' ⟶ P') (e : b ⟶ b') (c : P' ⊗ b' ⟶ a') (e' : a' ⟶ a''),
      r ≫ (t ≫ f ≫ t') ▷ b ≫ P' ◁ e ≫ c ≫ e' =
        (r ≫ t ▷ b) ≫ f ▷ b ≫ Q' ◁ e ≫ (t' ▷ b' ≫ c) ≫ e' := by
    intro a P b Q Q' P' b' a' a'' r t f t' e c e'
    simp [whisker_exchange_assoc]
  exact key _ _ _ _ _ _ _

end FurtherTheory.GraphHQFT

end
