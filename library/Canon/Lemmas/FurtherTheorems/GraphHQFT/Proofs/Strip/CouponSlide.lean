/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.CouponWeight
import Canon.Lemmas.Pivotal.RigidDuals
import Canon.Lemmas.StateSum.Bridge

/-!
# A coupon behind a face

If all strands at a coupon pass behind a new face `J`, then the coupon does so too.  This multiplies
its weight by the dimension of `J`.

## Main definitions

* `FurtherTheory.GraphHQFT.crossed`: the vector of a strand behind a face.
* `FurtherTheory.GraphHQFT.crossRow`: the way of a row of strands behind a face.

## Main results

* `FurtherTheory.GraphHQFT.couponWeight_crossed`
-/

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v'' v u' u

noncomputable section

namespace FurtherTheory.GraphHQFT

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {J U U' i j : C}

/-- **The vector of a strand behind the face** `J`. -/
def crossed (θ : J ⊗ U ⟶ U' ⊗ J) (x : i ⟶ U ⊗ j) : J ⊗ i ⟶ U' ⊗ J ⊗ j :=
  J ◁ x ≫ (α_ J U j).inv ≫ θ ▷ j ≫ (α_ U' J j).hom

theorem bend_crossed {P P' Q Q' : C} {θ : J ⊗ P ⟶ Q ⊗ J} {θ' : J ⊗ P' ⟶ Q' ⊗ J} {c : P' ⊗ P ⟶ 𝟙_ C}
    {d : Q' ⊗ Q ⟶ 𝟙_ C} (h : (α_ _ _ _).hom ≫ J ◁ c ≫ (ρ_ J).hom = θ' ▷ P ≫ (α_ _ _ _).hom ≫
      Q' ◁ θ ≫ (α_ _ _ _).inv ≫ d ▷ J ≫ (λ_ J).hom) (x : i ⟶ P ⊗ j) :
    θ' ▷ i ≫ (α_ _ _ _).hom ≫ Q' ◁ crossed θ x ≫ (α_ _ _ _).inv ≫ d ▷ (J ⊗ j) ≫ (λ_ _).hom =
      (α_ _ _ _).hom ≫ J ◁ (P' ◁ x ≫ (α_ _ _ _).inv ≫ c ▷ j ≫ (λ_ j).hom) := by
  have h₁ : (J ⊗ P') ◁ x ≫ θ' ▷ (P ⊗ j) = θ' ▷ i ≫ (Q' ⊗ J) ◁ x := whisker_exchange _ _
  calc
    _ = (θ' ▷ i ≫ (Q' ⊗ J) ◁ x) ≫ (α_ _ _ _).hom ≫ Q' ◁ ((α_ _ _ _).inv ≫ θ ▷ j ≫
        (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ d ▷ (J ⊗ j) ≫ (λ_ _).hom := by
      simp only [crossed]
      monoidal
    _ = (J ⊗ P') ◁ x ≫ (α_ _ _ _).inv ≫ (θ' ▷ P ≫ (α_ _ _ _).hom ≫ Q' ◁ θ ≫ (α_ _ _ _).inv ≫
        d ▷ J ≫ (λ_ J).hom) ▷ j := by
      rw [← h₁]
      monoidal
    _ = _ := by
      rw [← h]
      monoidal

variable {D : Type u'} [Category.{v''} D] [MonoidalCategory D] (F : D ⥤ C) [F.Monoidal]

/-- **A strand that is turned to an output**, behind a face. -/
theorem asOutput_crossed [RightRigidCategory D] [PivotalCategoryB D] {U U' : D} {e : Bool}
    {θ : J ⊗ F.obj (signed (e != false) U) ⟶ F.obj (signed (e != false) U') ⊗ J}
    {θ' : J ⊗ F.obj (signed (e != true) U) ⟶ F.obj (signed (e != true) U') ⊗ J}
    (h : (α_ _ _ _).hom ≫ J ◁ (μ F _ _ ≫ F.map (cap U e) ≫ η F) ≫ (ρ_ J).hom =
      θ' ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ θ ≫ (α_ _ _ _).inv ≫
        (μ F _ _ ≫ F.map (cap U' e) ≫ η F) ▷ J ≫ (λ_ J).hom)
    (x : i ⟶ F.obj (signed (e != false) U) ⊗ j) :
    θ' ▷ i ≫ (α_ _ _ _).hom ≫ asOutput F U' e (crossed θ x) =
      (α_ _ _ _).hom ≫ J ◁ asOutput F U e x :=
  bend_crossed h x

/-- The way of two strands behind a face. -/
def crossTensor {X X' Y Y' : D} (θ : J ⊗ F.obj X ⟶ F.obj X' ⊗ J) (θ' : J ⊗ F.obj Y ⟶ F.obj Y' ⊗ J) :
    J ⊗ F.obj (X ⊗ Y) ⟶ F.obj (X' ⊗ Y') ⊗ J :=
  J ◁ δ F X Y ≫ (α_ _ _ _).inv ≫ θ ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ θ' ≫ (α_ _ _ _).inv ≫ μ F X' Y' ▷ J

/-- **The way of a row of strands behind a face.** -/
def crossRow : ∀ {m : ℕ} {A A' : Fin m → D} (_ : ∀ l, J ⊗ F.obj (A l) ⟶ F.obj (A' l) ⊗ J),
    J ⊗ F.obj (tensorObj A) ⟶ F.obj (tensorObj A') ⊗ J
  | 0, _, _, _ => J ◁ η F ≫ (ρ_ J).hom ≫ (λ_ J).inv ≫ ε F ▷ J
  | _ + 1, _, _, θ => crossTensor F (θ 0) (crossRow fun l => θ l.succ)

theorem crossed_step {a a' b b' : D} {i j l : C} (θ : J ⊗ F.obj a ⟶ F.obj a' ⊗ J)
    (θ' : J ⊗ F.obj b ⟶ F.obj b' ⊗ J) (x : i ⟶ F.obj a ⊗ j) (r : j ⟶ F.obj b ⊗ l) :
    crossed θ x ≫ F.obj a' ◁ crossed θ' r ≫ (α_ _ _ _).inv ≫ μ F a' b' ▷ (J ⊗ l) =
      crossed (crossTensor F θ θ') (x ≫ F.obj a ◁ r ≫ (α_ _ _ _).inv ≫ μ F a b ▷ l) := by
  have h : (J ⊗ F.obj a) ◁ r ≫ θ ▷ (F.obj b ⊗ l) = θ ▷ j ≫ (F.obj a' ⊗ J) ◁ r :=
    whisker_exchange _ _
  have h' : μ F a b ≫ δ F a b = 𝟙 _ := Functor.Monoidal.μ_δ F a b
  calc
    _ = J ◁ x ≫ (α_ J (F.obj a) j).inv ≫ (θ ▷ j ≫ (F.obj a' ⊗ J) ◁ r) ≫ (α_ _ _ _).hom ≫
        F.obj a' ◁ ((α_ _ _ _).inv ≫ θ' ▷ l ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
          μ F a' b' ▷ (J ⊗ l) := by
      simp only [crossed]
      monoidal
    _ = J ◁ x ≫ J ◁ (F.obj a ◁ r ≫ (α_ _ _ _).inv ≫ (μ F a b ≫ δ F a b) ▷ l) ≫ (α_ _ _ _).inv ≫
        ((α_ _ _ _).inv ≫ θ ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ θ' ≫ (α_ _ _ _).inv) ▷ l ≫
          (α_ _ _ _).hom ≫ μ F a' b' ▷ (J ⊗ l) := by
      rw [← h, h']
      monoidal
    _ = _ := by
      simp only [crossed, crossTensor]
      monoidal

/-- **A row of strands behind a face.** -/
theorem row_crossed : ∀ {m : ℕ} {A A' : Fin m → D} (θ : ∀ l, J ⊗ F.obj (A l) ⟶ F.obj (A' l) ⊗ J)
    (i : Fin (m + 1) → C) (x : ∀ l, i l.castSucc ⟶ F.obj (A l) ⊗ i l.succ),
      row F A' (fun l => J ⊗ i l) (fun l => crossed (θ l) (x l)) =
        crossed (crossRow F θ) (row F A i x)
  | 0, _, _, _, i, _ => by
    have h : ε F ≫ η F = 𝟙 _ := Functor.Monoidal.ε_η F
    calc
      _ = J ◁ ((λ_ (i 0)).inv ≫ (ε F ≫ η F) ▷ i 0) ≫ (α_ _ _ _).inv ≫
          ((ρ_ J).hom ≫ (λ_ J).inv ≫ ε F ▷ J) ▷ i 0 ≫ (α_ _ _ _).hom := by
        rw [h]
        change (λ_ (J ⊗ i 0)).inv ≫ ε F ▷ (J ⊗ i 0) = _
        monoidal
      _ = _ := by
        change _ = J ◁ ((λ_ (i 0)).inv ≫ ε F ▷ i 0) ≫ (α_ _ _ _).inv ≫
          (J ◁ η F ≫ (ρ_ J).hom ≫ (λ_ J).inv ≫ ε F ▷ J) ▷ i 0 ≫ (α_ _ _ _).hom
        monoidal
  | m + 1, A, A', θ, i, x => by
    have ih := row_crossed (fun l => θ l.succ) (fun l => i l.succ) fun l => x l.succ
    rw [row_succ, ih]
    exact crossed_step F _ _ _ _

theorem corow_crossed_step {a a' b b' : D} {i j l : C} (θ : J ⊗ F.obj a ⟶ F.obj a' ⊗ J)
    (θ' : J ⊗ F.obj b ⟶ F.obj b' ⊗ J) {x : F.obj a ⊗ j ⟶ i} {x' : F.obj a' ⊗ J ⊗ j ⟶ J ⊗ i}
    {r : F.obj b ⊗ l ⟶ j} {r' : F.obj b' ⊗ J ⊗ l ⟶ J ⊗ j}
    (hx : θ ▷ j ≫ (α_ _ _ _).hom ≫ x' = (α_ _ _ _).hom ≫ J ◁ x)
    (hr : θ' ▷ l ≫ (α_ _ _ _).hom ≫ r' = (α_ _ _ _).hom ≫ J ◁ r) :
    crossTensor F θ θ' ▷ l ≫ (α_ _ _ _).hom ≫ δ F a' b' ▷ (J ⊗ l) ≫ (α_ _ _ _).hom ≫
      F.obj a' ◁ r' ≫ x' =
        (α_ _ _ _).hom ≫ J ◁ (δ F a b ▷ l ≫ (α_ _ _ _).hom ≫ F.obj a ◁ r ≫ x) := by
  have h : (J ⊗ F.obj a) ◁ r ≫ θ ▷ j = θ ▷ (F.obj b ⊗ l) ≫ (F.obj a' ⊗ J) ◁ r :=
    whisker_exchange _ _
  have h' : μ F a' b' ≫ δ F a' b' = 𝟙 _ := Functor.Monoidal.μ_δ F a' b'
  calc
    _ = (J ◁ δ F a b ≫ (α_ _ _ _).inv ≫ θ ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ θ' ≫ (α_ _ _ _).inv ≫
        (μ F a' b' ≫ δ F a' b') ▷ J) ▷ l ≫ (α_ _ _ _).hom ≫ (α_ _ _ _).hom ≫
          F.obj a' ◁ r' ≫ x' := by
      simp only [crossTensor]
      monoidal
    _ = (J ◁ δ F a b) ▷ l ≫ (α_ _ _ _).hom ≫ J ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
        θ ▷ _ ≫ (α_ _ _ _).hom ≫ F.obj a' ◁ ((α_ _ _ _).inv ≫ θ' ▷ l ≫ (α_ _ _ _).hom ≫ r') ≫
          x' := by
      rw [h']
      monoidal
    _ = (J ◁ δ F a b) ▷ l ≫ (α_ _ _ _).hom ≫ J ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
        (θ ▷ _ ≫ (F.obj a' ⊗ J) ◁ r) ≫ (α_ _ _ _).hom ≫ x' := by
      rw [hr]
      monoidal
    _ = (J ◁ δ F a b) ▷ l ≫ (α_ _ _ _).hom ≫ J ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
        (J ⊗ F.obj a) ◁ r ≫ θ ▷ j ≫ (α_ _ _ _).hom ≫ x' := by
      rw [← h]
      simp only [Category.assoc]
    _ = _ := by
      rw [hx]
      monoidal

/-- **A row of outputs behind a face.** -/
theorem corow_crossed : ∀ {m : ℕ} {A A' : Fin m → D} (θ : ∀ l, J ⊗ F.obj (A l) ⟶ F.obj (A' l) ⊗ J)
    (i : Fin (m + 1) → C) {x : ∀ l, F.obj (A l) ⊗ i l.succ ⟶ i l.castSucc}
    {x' : ∀ l, F.obj (A' l) ⊗ J ⊗ i l.succ ⟶ J ⊗ i l.castSucc}
    (_ : ∀ l, θ l ▷ _ ≫ (α_ _ _ _).hom ≫ x' l = (α_ _ _ _).hom ≫ J ◁ x l),
      crossRow F θ ▷ _ ≫ (α_ _ _ _).hom ≫ corow F A' (fun l => J ⊗ i l) x' =
        (α_ _ _ _).hom ≫ J ◁ corow F A i x
  | 0, _, _, _, i, _, _, _ => by
    have h : ε F ≫ η F = 𝟙 _ := Functor.Monoidal.ε_η F
    calc
      _ = (J ◁ η F ≫ (ρ_ J).hom ≫ (λ_ J).inv ≫ (ε F ≫ η F) ▷ J) ▷ i 0 ≫ (α_ _ _ _).hom ≫
          (λ_ (J ⊗ i 0)).hom := by
        change (J ◁ η F ≫ (ρ_ J).hom ≫ (λ_ J).inv ≫ ε F ▷ J) ▷ i 0 ≫ (α_ _ _ _).hom ≫
          η F ▷ (J ⊗ i 0) ≫ (λ_ (J ⊗ i 0)).hom = _
        monoidal
      _ = _ := by
        rw [h]
        change _ = (α_ _ _ _).hom ≫ J ◁ (η F ▷ i 0 ≫ (λ_ (i 0)).hom)
        monoidal
  | m + 1, A, A', θ, i, x, x', h => by
    have ih := corow_crossed (fun l => θ l.succ) (fun l => i l.succ) fun l => h l.succ
    exact corow_crossed_step F (θ 0) (crossRow F fun l => θ l.succ) (h 0) ih

theorem crossed_comp {I I' K K' i₀ i₁ j₀ j₁ : C} {r : i₀ ⟶ I ⊗ i₁} {φ : I ⟶ K} {c : K ⊗ j₁ ⟶ j₀}
    {θ : J ⊗ I ⟶ I' ⊗ J} {θ' : J ⊗ K ⟶ K' ⊗ J} {φ' : I' ⟶ K'} (hφ : J ◁ φ ≫ θ' = θ ≫ φ' ▷ J)
    {c' : K' ⊗ J ⊗ j₁ ⟶ J ⊗ j₀} (hc : θ' ▷ j₁ ≫ (α_ _ _ _).hom ≫ c' = (α_ _ _ _).hom ≫ J ◁ c)
    (h₀ : j₀ = i₀) (h₁ : i₁ = j₁) (h₀' : J ⊗ j₀ = J ⊗ i₀) (h₁' : J ⊗ i₁ = J ⊗ j₁) :
    crossed θ r ≫ φ' ▷ _ ≫ _ ◁ eqToHom h₁' ≫ c' ≫ eqToHom h₀' =
      J ◁ (r ≫ φ ▷ _ ≫ _ ◁ eqToHom h₁ ≫ c ≫ eqToHom h₀) := by
  subst h₀ h₁
  calc
    _ = J ◁ r ≫ (α_ _ _ _).inv ≫ (θ ≫ φ' ▷ J) ▷ i₁ ≫ (α_ _ _ _).hom ≫ c' := by
      simp only [crossed, eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.id_comp,
        Category.comp_id]
      monoidal
    _ = J ◁ r ≫ (α_ _ _ _).inv ≫ (J ◁ φ) ▷ i₁ ≫ θ' ▷ i₁ ≫ (α_ _ _ _).hom ≫ c' := by
      rw [← hφ, comp_whiskerRight_assoc]
    _ = _ := by
      rw [hc]
      simp

end Monoidal

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C]

open _root_.StateSum (sphericalTrace sphericalTrace_smul_id)

/-- The trace of a product is the product of the traces. -/
theorem sphericalTrace_tensorHom {X Y : C} (f : X ⟶ X) (g : Y ⟶ Y) :
    sphericalTrace k (X ⊗ Y) (f ⊗ₘ g) = sphericalTrace k X f * sphericalTrace k Y g := by
  have h : ∀ s : 𝟙_ C ⟶ 𝟙_ C, PivotalCategoryB.leftTrace (f ≫ (ρ_ X).inv ≫ X ◁ s ≫ (ρ_ X).hom) =
      PivotalCategoryB.leftTrace f ≫ s :=
    Pivotal.RigidDuals.loop_left_comp_rightUnitor_conj
      (fun X : C => PivotalCategoryB.pivotalIso X) f
  have h₂ : PivotalCategoryB.rightTrace (f ⊗ₘ g) = PivotalCategoryB.rightTrace
      (f ≫ (ρ_ X).inv ≫ X ◁ PivotalCategoryB.rightTrace g ≫ (ρ_ X).hom) :=
    Pivotal.RigidDuals.loop_right_tensorHom (fun X : C => PivotalCategoryB.pivotalIso X)
      (fun X Y => PivotalCategoryB.pivotalIso_tensor X Y) f g
  refine (IsAdditiveSpherical.algebraMap_bijective (k := k) (C := C)).1 ?_
  have h₃ : PivotalCategoryB.leftTrace (f ⊗ₘ g) =
      PivotalCategoryB.leftTrace f ≫ PivotalCategoryB.leftTrace g := by
    rw [IsSpherical.leftTrace_eq_rightTrace (f ⊗ₘ g), h₂, ← IsSpherical.leftTrace_eq_rightTrace, h,
      ← IsSpherical.leftTrace_eq_rightTrace]
  refine (sphericalTrace_smul_id k _).trans (h₃.trans ?_)
  rw [← sphericalTrace_smul_id k f, ← sphericalTrace_smul_id k g, Linear.smul_comp,
    Linear.comp_smul, Category.comp_id, smul_smul]
  rfl

variable {D : Type u'} [Category.{v''} D] [MonoidalCategory D] (F : D ⥤ C) [F.Monoidal]

/-- **The weight of a coupon behind a face** `J`. -/
theorem couponWeight_crossed {J : C} {m n : ℕ} {A A' : Fin m → D} {B B' : Fin n → D}
    {f : tensorObj A ⟶ tensorObj B} {f' : tensorObj A' ⟶ tensorObj B'}
    {θ : ∀ l, J ⊗ F.obj (A l) ⟶ F.obj (A' l) ⊗ J} {θ' : ∀ l, J ⊗ F.obj (B l) ⟶ F.obj (B' l) ⊗ J}
    (hf : J ◁ F.map f ≫ crossRow F θ' = crossRow F θ ≫ F.map f' ▷ J) {i : Fin (m + 1) → C}
    {j : Fin (n + 1) → C} (h₀ : j 0 = i 0) (h₁ : i (Fin.last m) = j (Fin.last n))
    (x : ∀ l, i l.castSucc ⟶ F.obj (A l) ⊗ i l.succ)
    {y : ∀ l, F.obj (B l) ⊗ j l.succ ⟶ j l.castSucc}
    {y' : ∀ l, F.obj (B' l) ⊗ J ⊗ j l.succ ⟶ J ⊗ j l.castSucc}
    (hy : ∀ l, θ' l ▷ _ ≫ (α_ _ _ _).hom ≫ y' l = (α_ _ _ _).hom ≫ J ◁ y l) :
    couponWeight k F f' (fun l => J ⊗ i l) (fun l => J ⊗ j l) (fun l => crossed (θ l) (x l)) y' =
      sphericalTrace k J (𝟙 J) * couponWeight k F f i j x y := by
  rw [couponWeight, couponWeight, dif_pos ⟨congrArg _ h₀, congrArg _ h₁⟩, dif_pos ⟨h₀, h₁⟩,
    row_crossed, ← sphericalTrace_tensorHom, id_tensorHom]
  exact congrArg _ (crossed_comp hf (corow_crossed F θ' j hy) h₀ h₁ _ _)

end FurtherTheory.GraphHQFT

end
