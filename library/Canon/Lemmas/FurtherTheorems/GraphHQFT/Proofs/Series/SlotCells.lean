/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.KernelModel

/-!
# A morphism at one slit of a row

A morphism of the induced object of one slit of a row acts on the vectors of the row.  By
completeness of the cells of this slit the action is a sum over its cells, with traces of the
morphism as coefficients.

## Main definitions

* `FurtherTheorems.GraphHQFT.slotHom`: a morphism at one slit of a row.

## Main results

* `FurtherTheorems.GraphHQFT.cellsVector_slotHom`: its action on the vectors of cells.
* `FurtherTheorems.GraphHQFT.slotHom_cellsCovector`: its action on the covectors.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat
  TensorCat.Grading.GCentre StateSum TensorNetwork FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CouponRows
open DefectTQFT DefectTQFT.SurgeryHQFT

universe u u₁ v₁ w

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {J : Type*} [Fintype J]
  [DecidableEq J] (S S' : J → C)
  (D : ∀ j, TraceDual tr (S j) (S' j)) {I₀ : Type*} [Fintype I₀]
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  {G : Type w} [Group G] [DecidableEq G] {γ : Grading G C} {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] {deg : J → G}
  (hS : ∀ j, γ.component (deg j) (S j))

/-- The cells of a slit with the side `b` after it. -/
abbrev SlotCell (J I₀ : Type*) : Type _ :=
  J × (J × I₀) × (J × I₀) × (J × I₀) × I₀

/-- The cell with given parts. -/
abbrev SlotCell.cell (b : J) (z : SlotCell J I₀) : Cell J I₀ :=
  ⟨z.2.2.2.1.1, z.2.2.1.1, z.2.1.1, z.1, b, ![z.2.2.2.2, z.2.2.2.1.2, z.2.2.1.2, z.2.1.2]⟩

variable (tr) in
/-- The dimensions of the sides at the ends of a slit but its cut. -/
def slotDims (y : Cell J I₀) : k :=
  tr (S y.upLeft) (𝟙 _) * tr (S y.upRight) (𝟙 _) * tr (S y.downLeft) (𝟙 _)

section Complete

variable (hL : Graded.IsLabelFamily k γ deg S) (hinv : ∀ j, Graded.Covers γ deg S (deg j)⁻¹)
  (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
  (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (t : G × J × J) (v b : J)
  (hc : IsCellsCovered S γ deg [t] (deg b))

include hL hinv hB hcyc hc in
omit [DecidableEq J] in
/-- Completeness of the cells of a slit, with the sides before it last. -/
theorem sum_slotCell : ∑ z : SlotCell J I₀, ∑ v, (tr (S v) (𝟙 _) * slotDims tr S (z.cell b)) •
      (cellCovector S S' D B B' hR hS t v (z.cell b) ≫
        cellVector S S' D B B' hR hS t v (z.cell b)) = 𝟙 (S b ⊗ cutObj S S' R t) := by
  obtain ⟨⟨h₀, h₁, h₂, h₃, h₄⟩, -⟩ := hc
  rw [← sum_cellCovector_comp_cellVector S S' D B B' hR hS hL hinv hB hcyc t b h₀ h₁ h₂ h₃ h₄]
  simp only [SlotCell, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun cut _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun q' _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun v _ => congrArg (· • _) ?_
  show tr (S v) (𝟙 _) * (tr (S r) (𝟙 _) * tr (S p) (𝟙 _) * tr (S q) (𝟙 _)) = _
  ring

include hL hinv hB hcyc hc

omit [DecidableEq J] in
/-- **A morphism from a side by its traces** with the covectors of the cells of a slit. -/
theorem sum_slotCell_vector (g : S v ⟶ S b ⊗ cutObj S S' R t) :
    ∑ z : SlotCell J I₀, (slotDims tr S (z.cell b) * tr (S v)
        (g ≫ cellCovector S S' D B B' hR hS t v (z.cell b))) •
      cellVector S S' D B B' hR hS t v (z.cell b) = g := by
  conv_rhs => rw [← Category.comp_id g,
    ← sum_slotCell S S' D B B' hR hS hL hinv hB hcyc t b hc]
  simp only [Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single v (fun v' _ hv => ?_) (by simp)]
  · obtain ⟨a, ha⟩ := hL.exists_smul_id_eq v
      (g ≫ cellCovector S S' D B B' hR hS t v (z.cell b))
    rw [Linear.comp_smul, ← Category.assoc, ← ha, map_smul, smul_eq_mul, Linear.smul_comp,
      Category.id_comp, smul_smul]
    exact congrArg (· • _) (by ring)
  · rw [Linear.comp_smul, ← Category.assoc, hL.eq_zero v v' (Ne.symm hv)
      (g ≫ cellCovector S S' D B B' hR hS t v' (z.cell b)), zero_comp, smul_zero]

omit [DecidableEq J] in
/-- **A morphism to a side by its traces** with the vectors of the cells of a slit. -/
theorem sum_slotCell_covector (g : S b ⊗ cutObj S S' R t ⟶ S v) :
    ∑ z : SlotCell J I₀, (slotDims tr S (z.cell b) * tr (S v)
        (cellVector S S' D B B' hR hS t v (z.cell b) ≫ g)) •
      cellCovector S S' D B B' hR hS t v (z.cell b) = g := by
  conv_rhs => rw [← Category.id_comp g,
    ← sum_slotCell S S' D B B' hR hS hL hinv hB hcyc t b hc]
  simp only [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single v (fun v' _ hv => ?_) (by simp)]
  · obtain ⟨a, ha⟩ := hL.exists_smul_id_eq v
      (cellVector S S' D B B' hR hS t v (z.cell b) ≫ g)
    rw [Linear.smul_comp, Category.assoc, ← ha, map_smul, smul_eq_mul, Linear.comp_smul,
      Category.comp_id, smul_smul]
    exact congrArg (· • _) (by ring)
  · rw [Linear.smul_comp, Category.assoc, hL.eq_zero v' v hv
      (cellVector S S' D B B' hR hS t v' (z.cell b) ≫ g), comp_zero, smul_zero]

end Complete

section Row

variable {ι : Type} (hi lo : ι → J) (r₂ : List (G × ι)) {x y : G × ι}

variable (R) in
/-- **A morphism at one slit of a row**, next to the identities of the others. -/
def slotHom (h : cutObj S S' R (dualSlit hi lo (moveLabel 1 x)) ⟶
      cutObj S S' R (dualSlit hi lo (moveLabel 1 y))) (X : C) : ∀ r₁ : List (G × ι),
    slotsObj S S' R (dualRow hi lo ((r₁ ++ x :: r₂).map (moveLabel 1))) X ⟶
      slotsObj S S' R (dualRow hi lo ((r₁ ++ y :: r₂).map (moveLabel 1))) X
  | [] => slotsObj S S' R (dualRow hi lo (r₂.map (moveLabel 1))) X ◁ h
  | a :: r₁ => slotHom h X r₁ ▷ cutObj S S' R (dualSlit hi lo (moveLabel 1 a))

variable (hL : Graded.IsLabelFamily k γ deg S) (hinv : ∀ j, Graded.Covers γ deg S (deg j)⁻¹)
  {I₁ : Type*} {B : ∀ a b c : J, I₁ → (S b ⟶ S a ⊗ S c)} {B' : ∀ a b c : J, I₁ → (S a ⊗ S c ⟶ S b)}
  (s : I₀ → I₁) (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c))
    (fun i => B a b c (s i)) fun i => B' a b c (s i))
  (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (h : cutObj S S' R (dualSlit hi lo (moveLabel 1 x)) ⟶
      cutObj S S' R (dualSlit hi lo (moveLabel 1 y)))
  (c : Cell J I₁) (l₂ : List (Cell J I₁)) {X : C}

include hL hinv hB hcyc

omit [DecidableEq J] in
/-- **The action of a morphism at one slit on the vectors of cells.** -/
theorem cellsVector_slotHom
    (hc : IsCellsCovered S γ deg [dualSlit hi lo (moveLabel 1 y)] (deg c.side)) (e : ∀ j, S j ⟶ X) :
    ∀ (r₁ : List (G × ι)) (l₁ : List (Cell J I₁)) (v : J), l₁.length = r₁.length →
    cellsVector S S' D B B' hR hS (dualRow hi lo ((r₁ ++ x :: r₂).map (moveLabel 1))) v
        (l₁ ++ c :: l₂) e ≫ slotHom S S' R hi lo r₂ h X r₁ =
      ∑ z : SlotCell J I₀, (slotDims tr S (z.cell c.side) * tr (S (endSide v l₁))
          (cellVector S S' D B B' hR hS (dualSlit hi lo (moveLabel 1 x)) (endSide v l₁) c ≫
            S c.side ◁ h ≫ cellCovector S S' D B B' hR hS (dualSlit hi lo (moveLabel 1 y))
              (endSide v l₁) ((z.cell c.side).mapState s))) •
        cellsVector S S' D B B' hR hS (dualRow hi lo ((r₁ ++ y :: r₂).map (moveLabel 1))) v
          (l₁ ++ (z.cell c.side).mapState s :: l₂) e
  | [], [], v, _ => by
    have key := sum_slotCell_vector S S' D (fun a b c i => B a b c (s i))
      (fun a b c i => B' a b c (s i)) hR hS hL hinv hB hcyc
      (dualSlit hi lo (moveLabel 1 y)) v c.side hc
      (cellVector S S' D B B' hR hS (dualSlit hi lo (moveLabel 1 x)) v c ≫ S c.side ◁ h)
    have step : ∀ {P Q A A' T : C} (g : T ⟶ P ⊗ A) (f : P ⟶ Q) (h : A ⟶ A'),
        (g ≫ f ▷ A) ≫ Q ◁ h = (g ≫ P ◁ h) ≫ f ▷ A' := fun g f h => by
      simp [whisker_exchange]
    refine (step _ (cellsVector S S' D B B' hR hS (dualRow hi lo (r₂.map (moveLabel 1))) c.side
      l₂ e) h).trans ?_
    rw [← key, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Linear.smul_comp, Category.assoc]
    rfl
  | a :: r₁, b :: l₁, v, hl => by
    have ih := cellsVector_slotHom hc e r₁ l₁ b.side (Nat.succ.inj hl)
    have step : ∀ {P Q Q' A T : C} (g : T ⟶ P ⊗ A) (f : P ⟶ Q) (h : Q ⟶ Q'),
        (g ≫ f ▷ A) ≫ h ▷ A = g ≫ (f ≫ h) ▷ A := fun g f h => by simp
    refine (step _ _ _).trans ((congrArg (fun f => _ ≫ f ▷ _) ih).trans ?_)
    rw [sum_whiskerRight, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [MonoidalLinear.smul_whiskerRight, Linear.comp_smul]
    rfl
  | [], _ :: _, _, hl => by simp at hl
  | _ :: _, [], _, hl => by simp at hl

omit [DecidableEq J] in
/-- **The action of a morphism at one slit on the covectors of cells.** -/
theorem slotHom_cellsCovector
    (hc : IsCellsCovered S γ deg [dualSlit hi lo (moveLabel 1 x)] (deg c.side)) (e : ∀ j, X ⟶ S j) :
    ∀ (r₁ : List (G × ι)) (l₁ : List (Cell J I₁)) (v : J), l₁.length = r₁.length →
    slotHom S S' R hi lo r₂ h X r₁ ≫ cellsCovector S S' D B B' hR hS
        (dualRow hi lo ((r₁ ++ y :: r₂).map (moveLabel 1))) v (l₁ ++ c :: l₂) e =
      ∑ z : SlotCell J I₀, (slotDims tr S (z.cell c.side) * tr (S (endSide v l₁))
          (cellVector S S' D B B' hR hS (dualSlit hi lo (moveLabel 1 x)) (endSide v l₁)
              ((z.cell c.side).mapState s) ≫ S c.side ◁ h ≫
            cellCovector S S' D B B' hR hS (dualSlit hi lo (moveLabel 1 y)) (endSide v l₁) c)) •
        cellsCovector S S' D B B' hR hS (dualRow hi lo ((r₁ ++ x :: r₂).map (moveLabel 1))) v
          (l₁ ++ (z.cell c.side).mapState s :: l₂) e
  | [], [], v, _ => by
    have key := sum_slotCell_covector S S' D (fun a b c i => B a b c (s i))
      (fun a b c i => B' a b c (s i)) hR hS hL hinv hB hcyc
      (dualSlit hi lo (moveLabel 1 x)) v c.side hc
      (S c.side ◁ h ≫ cellCovector S S' D B B' hR hS (dualSlit hi lo (moveLabel 1 y)) v c)
    have step : ∀ {P Q A A' T : C} (g : P ⊗ A' ⟶ T) (f : Q ⟶ P) (h : A ⟶ A'),
        Q ◁ h ≫ f ▷ A' ≫ g = f ▷ A ≫ P ◁ h ≫ g := fun g f h => by
      rw [whisker_exchange_assoc]
    refine (step _ (cellsCovector S S' D B B' hR hS (dualRow hi lo (r₂.map (moveLabel 1))) c.side
      l₂ e) h).trans ?_
    rw [← key, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Linear.comp_smul]
    rfl
  | a :: r₁, b :: l₁, v, hl => by
    have ih := slotHom_cellsCovector hc e r₁ l₁ b.side (Nat.succ.inj hl)
    have step : ∀ {P Q Q' A T : C} (g : P ⊗ A ⟶ T) (f : Q ⟶ P) (h : Q' ⟶ Q),
        h ▷ A ≫ f ▷ A ≫ g = (h ≫ f) ▷ A ≫ g := fun g f h => by simp
    refine (step _ _ _).trans ((congrArg (fun f => f ▷ _ ≫ _) ih).trans ?_)
    rw [sum_whiskerRight, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp]
    rfl
  | [], _ :: _, _, hl => by simp at hl
  | _ :: _, [], _, hl => by simp at hl

end Row

end FurtherTheorems.GraphHQFT

end
