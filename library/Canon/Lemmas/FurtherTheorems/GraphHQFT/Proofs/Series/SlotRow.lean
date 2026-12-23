/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Weights.CollarFactor
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.SlotCells

/-!
# The weight of a composite with a morphism at one slit

Before or after a morphism of slits another one acts on one slit.  The weight of the composite is a
sum over the cells of this slit between the two, of the products of both weights.

## Main results

* `FurtherTheorems.GraphHQFT.slotsFactor_slotHom_comp`: a morphism of one slit first.
* `FurtherTheorems.GraphHQFT.slotsFactor_comp_slotHom`: a morphism of one slit after the other.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat
  TensorCat.Grading.GCentre StateSum TensorNetwork FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CouponRows
open DefectTQFT DefectTQFT.SurgeryHQFT FieldTheoryResults.CouponWeights

universe u u₁ v₁ w

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {J : Type*} [Fintype J]
  [DecidableEq J] (S S' : J → C)
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  {G : Type w} [Group G] [DecidableEq G] {γ : Grading G C} {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] {ι : Type} (hi lo : ι → J)

section Slots

omit [Linear k C] [Fintype J] [DecidableEq J] [MonoidalPreadditive C] [MonoidalLinear k C]
  [PivotalCategoryB C] [Group G] [DecidableEq G]

/-- Morphisms of slits compose next to an end. -/
theorem slotsHom_comp {ts ts' ts'' : List (G × J × J)}
    (m : slotsObj S S' R ts (𝟙_ C) ⟶ slotsObj S S' R ts' (𝟙_ C))
    (m' : slotsObj S S' R ts' (𝟙_ C) ⟶ slotsObj S S' R ts'' (𝟙_ C)) (X : C) :
    slotsHom R S S' (m ≫ m') X = slotsHom R S S' m X ≫ slotsHom R S S' m' X := by
  simp [slotsHom]

/-- A morphism at one slit next to an end. -/
theorem slotsHom_slotHom [Group G] (r₂ : List (G × ι)) {x y : G × ι}
    (h : cutObj S S' R (dualSlit hi lo (moveLabel 1 x)) ⟶
      cutObj S S' R (dualSlit hi lo (moveLabel 1 y))) (X : C) : ∀ r₁ : List (G × ι),
    slotsHom R S S' (slotHom S S' R hi lo r₂ h (𝟙_ C) r₁) X = slotHom S S' R hi lo r₂ h X r₁
  | [] => by
    have key : ∀ {A B Q Q' : C} (i : A ≅ X ⊗ B) (f : Q ⟶ Q'),
        (whiskerRightIso i Q ≪≫ α_ X B Q).hom ≫ X ◁ B ◁ f ≫
          (whiskerRightIso i Q' ≪≫ α_ X B Q').inv = A ◁ f := fun i f => by
      simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.trans_inv, whiskerRightIso_inv,
        Category.assoc, ← associator_naturality_right_assoc, Iso.hom_inv_id_assoc,
        ← whisker_exchange_assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight,
        Category.comp_id]
    exact key _ _
  | a :: r₁ => (slotsHom_whiskerRight _ _ X).trans
    (congrArg (· ▷ _) (slotsHom_slotHom r₂ h X r₁))

end Slots

variable (D : ∀ j, TraceDual tr (S j) (S' j)) (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  {deg : J → G} (hS : ∀ j, γ.component (deg j) (S j)) {I₁ : Type*}
  {B : ∀ a b c : J, I₁ → (S b ⟶ S a ⊗ S c)} {B' : ∀ a b c : J, I₁ → (S a ⊗ S c ⟶ S b)}
  {x y : G × ι} (h : cutObj S S' R (dualSlit hi lo (moveLabel 1 x)) ⟶
    cutObj S S' R (dualSlit hi lo (moveLabel 1 y)))

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] in
/-- The weight of a morphism of one slit, at two cells with the side `b` after them. -/
theorem slotsFactor_slotHom (v b : J) (c z : Cell J I₁) :
    slotsFactor hR D B B' hS (slotHom S S' R hi lo [] h (𝟙_ C) []) v b [{ c with side := b }]
        [{ z with side := b }] =
      tr (S v) (cellVector S S' D B B' hR hS (dualSlit hi lo (moveLabel 1 x)) v
          { c with side := b } ≫ S b ◁ h ≫ cellCovector S S' D B B' hR hS
            (dualSlit hi lo (moveLabel 1 y)) v { z with side := b }) * (tr (S z.cut) (𝟙 _))⁻¹ := by
  refine congrArg₂ (· * ·) (congrArg (tr (S v)) ?_) (by simp)
  rw [slotsHom_slotHom]
  have key : ∀ {P Q Q' T : C} (a : T ⟶ P ⊗ Q) (f : Q ⟶ Q') (a' : P ⊗ Q' ⟶ T) (i i' : P ⟶ P),
      i = 𝟙 P → i' = 𝟙 P → (a ≫ i ▷ Q) ≫ P ◁ f ≫ i' ▷ Q' ≫ a' = a ≫ P ◁ f ≫ a' := by
    rintro P Q Q' T a f a' _ _ rfl rfl
    simp
  exact key _ h _ _ _ (dif_pos rfl) (dif_pos rfl)

variable (tr) in
/-- The dimensions of the sides of a cell at the ends of its slit. -/
def cellDims (y : Cell J I₁) : k :=
  slotDims tr S y * tr (S y.cut) (𝟙 _)

variable (hL : Graded.IsLabelFamily k γ deg S) (hinv : ∀ j, Graded.Covers γ deg S (deg j)⁻¹)
  {I₀ : Type*} [Fintype I₀] (s : I₀ → I₁)
  (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c))
    (fun i => B a b c (s i)) fun i => B' a b c (s i))
  (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hdim : ∀ j, tr (S j) (𝟙 (S j)) ≠ 0) {r₁ r₂ : List (G × ι)} (v t : J)
  {l l₁ l₂ : List (Cell J I₁)} (hl : l₁.length = r₁.length) (c : Cell J I₁)

include hL hinv hB hcyc hdim hl

/-- **The weight of a morphism with one of a slit before it**. -/
theorem slotsFactor_slotHom_comp {us : List (G × J × J)}
    (m : slotsObj S S' R (dualRow hi lo ((r₁ ++ y :: r₂).map (moveLabel 1))) (𝟙_ C) ⟶
      slotsObj S S' R us (𝟙_ C))
    (hc : IsCellsCovered S γ deg [dualSlit hi lo (moveLabel 1 y)] (deg c.side)) :
    slotsFactor hR D B B' hS (slotHom S S' R hi lo r₂ h (𝟙_ C) r₁ ≫ m) v t (l₁ ++ c :: l₂) l =
      ∑ z : SlotCell J I₀, cellDims tr S (z.cell c.side) *
        slotsFactor hR D B B' hS (slotHom S S' R hi lo [] h (𝟙_ C) []) (endSide v l₁) c.side [c]
          [(z.cell c.side).mapState s] *
        slotsFactor hR D B B' hS m v t (l₁ ++ (z.cell c.side).mapState s :: l₂) l := by
  have hmul : ∀ a b d e q : k, q ≠ 0 → a * b * d * e = a * q * (b * q⁻¹) * (d * e) :=
    fun a b d e q hq => by field_simp
  have key := cellsVector_slotHom S S' D hR hS hi lo r₂ hL hinv s hB hcyc h c l₂ hc (endTo S t) r₁
    l₁ v hl
  rw [slotsFactor, slotsHom_comp, slotsHom_slotHom, Category.assoc, reassoc_of% key,
    Preadditive.sum_comp, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Linear.smul_comp, map_smul, smul_eq_mul]
  refine Eq.trans ?_ (congrArg (cellDims tr S (z.cell c.side) * · * _)
    (slotsFactor_slotHom S S' hi lo D hR hS (B := B) (B' := B') h (endSide v l₁) c.side c
      ((z.cell c.side).mapState s)).symm)
  exact hmul _ _ _ _ _ (hdim z.1)

/-- **The weight of a morphism with one of a slit after it**. -/
theorem slotsFactor_comp_slotHom {ts : List (G × J × J)}
    (m : slotsObj S S' R ts (𝟙_ C) ⟶
      slotsObj S S' R (dualRow hi lo ((r₁ ++ x :: r₂).map (moveLabel 1))) (𝟙_ C))
    (hc : IsCellsCovered S γ deg [dualSlit hi lo (moveLabel 1 x)] (deg c.side)) :
    slotsFactor hR D B B' hS (m ≫ slotHom S S' R hi lo r₂ h (𝟙_ C) r₁) v t l (l₁ ++ c :: l₂) =
      ∑ z : SlotCell J I₀, cellDims tr S (z.cell c.side) *
        slotsFactor hR D B B' hS (slotHom S S' R hi lo [] h (𝟙_ C) []) (endSide v l₁) c.side
          [(z.cell c.side).mapState s] [c] *
        slotsFactor hR D B B' hS m v t l (l₁ ++ (z.cell c.side).mapState s :: l₂) := by
  have hmul : ∀ a b d p p' q q' : k, q ≠ 0 → a * b * d * (p * (q' * p'))⁻¹ =
      a * q * (b * q'⁻¹) * (d * (p * (q * p'))⁻¹) := fun a b d p p' q q' hq => by
    field_simp
  have hcuts : ∀ y : Cell J I₁, ((l₁ ++ y :: l₂).map fun c => tr (S c.cut) (𝟙 (S c.cut))).prod =
      (l₁.map fun c => tr (S c.cut) (𝟙 (S c.cut))).prod * (tr (S y.cut) (𝟙 (S y.cut)) *
        (l₂.map fun c => tr (S c.cut) (𝟙 (S c.cut))).prod) := fun y => by simp
  have key := slotHom_cellsCovector S S' D hR hS hi lo r₂ hL hinv s hB hcyc h c l₂ hc (fromSide S t)
    r₁ l₁ v hl
  rw [slotsFactor, slotsHom_comp, slotsHom_slotHom, Category.assoc, key, Preadditive.comp_sum,
    Preadditive.comp_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Linear.comp_smul, Linear.comp_smul, map_smul, smul_eq_mul]
  refine Eq.trans ?_ (congrArg (cellDims tr S (z.cell c.side) * · * _)
    (slotsFactor_slotHom S S' hi lo D hR hS (B := B) (B' := B') h (endSide v l₁) c.side
      ((z.cell c.side).mapState s) c).symm)
  rw [slotsFactor, hcuts, hcuts]
  exact hmul _ _ _ _ _ _ _ (hdim z.1)

end FurtherTheorems.GraphHQFT

end
