/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.CouponWeight
import Canon.Lemmas.StateSum.TracePairing

/-!
# The weight of a coupon as a trace around it

The objects at the bases of a coupon are on lines around it.  A morphism on every line may belong to
the vector on either side.

## Main results

* `FurtherTheory.GraphHQFT.couponWeight_dinatural`: morphisms pass from one side to the other.
-/

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v'' v u' u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v''} D]
  [MonoidalCategory D] (F : D ⥤ C) [F.Monoidal]

section Natural

theorem row_natural_step {a b : D} {i i' j j' l l' : C} {x : i ⟶ F.obj a ⊗ j}
    {x' : i' ⟶ F.obj a ⊗ j'} {r : j ⟶ F.obj b ⊗ l} {r' : j' ⟶ F.obj b ⊗ l'} {p : i' ⟶ i}
    {q : j' ⟶ j} {s : l' ⟶ l} (h : x' ≫ F.obj a ◁ q = p ≫ x) (h' : r' ≫ F.obj b ◁ s = q ≫ r) :
    (x' ≫ F.obj a ◁ r' ≫ (α_ _ _ _).inv ≫ μ F a b ▷ l') ≫ F.obj (a ⊗ b) ◁ s =
      p ≫ x ≫ F.obj a ◁ r ≫ (α_ _ _ _).inv ≫ μ F a b ▷ l := by
  rw [← reassoc_of% h, ← MonoidalCategory.whiskerLeft_comp_assoc, ← h']
  simp [← whisker_exchange]

theorem corow_natural_step {a b : D} {i i' j j' l l' : C} {x : F.obj a ⊗ j ⟶ i}
    {x' : F.obj a ⊗ j' ⟶ i'} {r : F.obj b ⊗ l ⟶ j} {r' : F.obj b ⊗ l' ⟶ j'} {p : i' ⟶ i}
    {q : j' ⟶ j} {s : l' ⟶ l} (h : x' ≫ p = F.obj a ◁ q ≫ x) (h' : r' ≫ q = F.obj b ◁ s ≫ r) :
    (δ F a b ▷ l' ≫ (α_ _ _ _).hom ≫ F.obj a ◁ r' ≫ x') ≫ p =
      F.obj (a ⊗ b) ◁ s ≫ δ F a b ▷ l ≫ (α_ _ _ _).hom ≫ F.obj a ◁ r ≫ x := by
  rw [Category.assoc, Category.assoc, Category.assoc, h, ← MonoidalCategory.whiskerLeft_comp_assoc,
    h']
  simp [whisker_exchange_assoc]

variable {m : ℕ} (A : Fin m → D) {i i' : Fin (m + 1) → C} (p : ∀ l, i' l ⟶ i l)

/-- The composite of a row is natural in the objects between the strands. -/
theorem row_naturality {x : ∀ l, i l.castSucc ⟶ F.obj (A l) ⊗ i l.succ}
    {x' : ∀ l, i' l.castSucc ⟶ F.obj (A l) ⊗ i' l.succ}
    (h : ∀ l, x' l ≫ F.obj (A l) ◁ p l.succ = p l.castSucc ≫ x l) :
    row F A i' x' ≫ _ ◁ p (Fin.last m) = p 0 ≫ row F A i x := by
  induction m with
  | zero =>
    change ((λ_ (i' 0)).inv ≫ ε F ▷ i' 0) ≫ _ ◁ p 0 = p 0 ≫ (λ_ (i 0)).inv ≫ ε F ▷ i 0
    rw [Category.assoc, ← whisker_exchange, leftUnitor_inv_naturality_assoc]
  | succ m ih =>
    exact row_natural_step F (h 0) (ih (fun l => A l.succ) (fun l => p l.succ) fun l => h l.succ)

/-- The composite of a row of outputs is natural in the objects between the strands. -/
theorem corow_naturality {x : ∀ l, F.obj (A l) ⊗ i l.succ ⟶ i l.castSucc}
    {x' : ∀ l, F.obj (A l) ⊗ i' l.succ ⟶ i' l.castSucc}
    (h : ∀ l, x' l ≫ p l.castSucc = F.obj (A l) ◁ p l.succ ≫ x l) :
    corow F A i' x' ≫ p 0 = _ ◁ p (Fin.last m) ≫ corow F A i x := by
  induction m with
  | zero =>
    change (η F ▷ i' 0 ≫ (λ_ (i' 0)).hom) ≫ p 0 = _ ◁ p 0 ≫ η F ▷ i 0 ≫ (λ_ (i 0)).hom
    rw [Category.assoc, whisker_exchange_assoc, leftUnitor_naturality]
  | succ m ih =>
    exact corow_natural_step F (h 0) (ih (fun l => A l.succ) (fun l => p l.succ) fun l => h l.succ)

end Natural

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]

open _root_.StateSum (sphericalTrace sphericalTrace_comp_comm)

section Around

variable {I J i₀ i₀' i₁ i₁' j₀ j₀' j₁ j₁' : C} {φ : I ⟶ J} {e₀ : j₀ ⟶ i₀} {e₀' : j₀' ⟶ i₀'}
  {e₁ : i₁ ⟶ j₁} {e₁' : i₁' ⟶ j₁'} {p₀ : i₀' ⟶ i₀} {p₁ : i₁' ⟶ i₁} {q₀ : j₀' ⟶ j₀} {q₁ : j₁' ⟶ j₁}
  (h₀ : q₀ ≫ e₀ = e₀' ≫ p₀) (h₁ : p₁ ≫ e₁ = e₁' ≫ q₁)

include h₀ h₁

theorem trace_around_top {r : i₀ ⟶ I ⊗ i₁} {r' : i₀' ⟶ I ⊗ i₁'} {c : J ⊗ j₁ ⟶ j₀'}
    {c' : J ⊗ j₁' ⟶ j₀'} (hc : c' = J ◁ q₁ ≫ c) (hr : r' ≫ I ◁ p₁ = p₀ ≫ r) :
    sphericalTrace k i₀' (r' ≫ φ ▷ i₁' ≫ J ◁ e₁' ≫ c' ≫ e₀') =
      sphericalTrace k i₀ (r ≫ φ ▷ i₁ ≫ J ◁ e₁ ≫ (c ≫ q₀) ≫ e₀) := by
  rw [hc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ← h₁,
    MonoidalCategory.whiskerLeft_comp_assoc, ← whisker_exchange_assoc, reassoc_of% hr,
    sphericalTrace_comp_comm]
  simp only [Category.assoc, h₀]

theorem trace_around_bottom {r : i₀ ⟶ I ⊗ i₁} {r' : i₀ ⟶ I ⊗ i₁'} {c : J ⊗ j₁ ⟶ j₀}
    {c' : J ⊗ j₁' ⟶ j₀'} (hr : r' ≫ I ◁ p₁ = r) (hc : c' ≫ q₀ = J ◁ q₁ ≫ c) :
    sphericalTrace k i₀' ((p₀ ≫ r') ≫ φ ▷ i₁' ≫ J ◁ e₁' ≫ c' ≫ e₀') =
      sphericalTrace k i₀ (r ≫ φ ▷ i₁ ≫ J ◁ e₁ ≫ c ≫ e₀) := by
  rw [Category.assoc, sphericalTrace_comp_comm]
  simp only [Category.assoc, ← h₀, ← hr]
  rw [reassoc_of% hc, ← MonoidalCategory.whiskerLeft_comp_assoc, ← h₁,
    MonoidalCategory.whiskerLeft_comp_assoc, ← whisker_exchange_assoc]

end Around

/-- **Morphisms on the lines around a coupon** pass from the vectors on one side to those on the
other. -/
theorem couponWeight_dinatural {m n : ℕ} {A : Fin m → D} {B : Fin n → D}
    (f : tensorObj A ⟶ tensorObj B) {i i' : Fin (m + 1) → C} {j j' : Fin (n + 1) → C}
    (p : ∀ l, i' l ⟶ i l) (q : ∀ l, j' l ⟶ j l)
    (v : ∀ l : Fin m, i l.castSucc ⟶ F.obj (A l) ⊗ i' l.succ)
    (w : ∀ l : Fin n, F.obj (B l) ⊗ j l.succ ⟶ j' l.castSucc) (hmn : 0 < m + n)
    {h₀ : j 0 = i 0} {h₀' : j' 0 = i' 0} (hq₀ : q 0 ≫ eqToHom h₀ = eqToHom h₀' ≫ p 0)
    {h₁ : i (Fin.last m) = j (Fin.last n)} {h₁' : i' (Fin.last m) = j' (Fin.last n)}
    (hq₁ : p (Fin.last m) ≫ eqToHom h₁ = eqToHom h₁' ≫ q (Fin.last n)) :
    couponWeight k F f i' j' (fun l => p l.castSucc ≫ v l) (fun l => _ ◁ q l.succ ≫ w l) =
      couponWeight k F f i j (fun l => v l ≫ _ ◁ p l.succ) fun l => w l ≫ q l.castSucc := by
  rw [couponWeight, couponWeight, dif_pos ⟨h₀', h₁'⟩, dif_pos ⟨h₀, h₁⟩]
  obtain _ | n := n
  · obtain _ | m := m
    · exact absurd hmn (lt_irrefl 0)
    · have hr := row_natural_step F (x := v 0 ≫ F.obj (A 0) ◁ p 1) (x' := v 0) (p := 𝟙 _)
        (Category.id_comp _).symm (row_naturality F (fun l => A l.succ) (fun l => p l.succ)
          (x := fun l => v l.succ ≫ _ ◁ p l.succ.succ) (x' := fun l => p l.succ.castSucc ≫ v l.succ)
          fun l => Category.assoc _ _ _)
      have hc := corow_naturality F B q (x := fun l => w l ≫ q l.castSucc)
        (x' := fun l => _ ◁ q l.succ ≫ w l) fun l => Category.assoc _ _ _
      rw [Category.id_comp] at hr
      refine Eq.trans (congrArg (fun x => sphericalTrace k _ (x ≫ _)) ?_)
        ((trace_around_bottom hq₀ hq₁ hr hc).trans ?_)
      · exact Category.assoc _ _ _
      · rfl
  · have hr := row_naturality F A p (x := fun l => v l ≫ _ ◁ p l.succ)
      (x' := fun l => p l.castSucc ≫ v l) fun l => Category.assoc _ _ _
    have hc := corow_natural_step F (x := w 0) (x' := F.obj (B 0) ◁ q 1 ≫ w 0) (p := 𝟙 _)
      (Category.comp_id _) (corow_naturality F (fun l => B l.succ) (fun l => q l.succ)
        (x := fun l => w l.succ ≫ q l.succ.castSucc) (x' := fun l => _ ◁ q l.succ.succ ≫ w l.succ)
        fun l => Category.assoc _ _ _)
    rw [Category.comp_id] at hc
    refine (trace_around_top hq₀ hq₁ hc hr).trans
      (congrArg (fun x => sphericalTrace k _ (_ ≫ _ ≫ _ ≫ x ≫ _)) ?_)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _))))

end FurtherTheory.GraphHQFT

end
