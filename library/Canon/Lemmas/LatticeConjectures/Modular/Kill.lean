/-
Killing the caps that encircle the legs of a vertex.
-/
import Canon.Lemmas.LatticeConjectures.Modular.QTrace
import Canon.Lemmas.LatticeConjectures.Modular.Sheeted
import Canon.Lemmas.LatticeConjectures.Modular.VacuumChannel

/-!
# Loops round the legs of a vertex kill the caps between them

A pair of strands, the lower one `P` and the upper one `Q`, passes a leg `a`, the lower under it
and the upper over it, and is capped behind it. When the leg is closed, it becomes a loop round
`Q`, so the loops of all labels, weighted by their dimensions, project the pair onto its vacuum
summands times `D²`.

## Main results

* `LatticeConjectures.Modular.passCap_eq`: pulling the cap back over the leg.
* `LatticeConjectures.Modular.sum_qdim_smul_closeLabel_passCap`: killing at one leg.
* `LatticeConjectures.Modular.sum_qdim_smul_closeLabel_comp_passCap`: killing at a leg behind
  another morphism.
* `LatticeConjectures.Modular.sum_qdim_mul_closeLabel_twoLegs`: killing at both legs of a vertex.
* `LatticeConjectures.Modular.sum_qdim_mul_closeLabel_vertex`: killing at a vertex with three
  bundles of caps, which are all projected onto the vacuum.
-/

open CategoryTheory MonoidalCategory BraidedCategory FusionTheory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u

namespace LatticeConjectures.Modular

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A pair of strands passes an object on its right and is capped behind it. -/
noncomputable def passCap {P Q : C} (κ : P ⊗ Q ⟶ 𝟙_ C) (A : C) : (P ⊗ Q) ⊗ A ⟶ A :=
  (half (P, Q) A).hom ≫ (A ◁ κ) ≫ (ρ_ A).hom

/-- Pulling the cap back over the object leaves the double exchange with the upper strand. -/
theorem passCap_eq {P Q : C} (κ : P ⊗ Q ⟶ 𝟙_ C) (A : C) :
    passCap κ A = ((α_ P Q A).hom ≫ (P ◁ ((β_ Q A).hom ≫ (β_ A Q).hom)) ≫ (α_ P Q A).inv) ≫
      (κ ▷ A) ≫ (λ_ A).hom := by
  have h : (A ◁ κ) ≫ (ρ_ A).hom = (β_ A (P ⊗ Q)).hom ≫ (κ ▷ A) ≫ (λ_ A).hom := by
    rw [← braiding_naturality_right_assoc, braiding_tensorUnit_right]
    simp
  simp [passCap, half, h, braiding_tensor_right_hom]

end Braided

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- An object standing to the left does not see the closing of a leg. -/
theorem closeLabel_whiskerLeft (a : M) (W : T.Obj) {X Y : T.Obj}
    (f : X ⊗ simpleObj T a ⟶ Y ⊗ simpleObj T a) :
    closeLabel a ((α_ W X (simpleObj T a)).hom ≫ (W ◁ f) ≫ (α_ W Y (simpleObj T a)).inv) =
      W ◁ closeLabel a f := by
  simp only [closeLabel]
  monoidal

variable (B : T.Braiding)

/-- A closed leg round the pair is a loop round the upper strand. -/
theorem closeLabel_passCap {P Q : T.Obj} (κ : P ⊗ Q ⟶ 𝟙_ T.Obj) (a : M) :
    letI := B.braidedCategory
    closeLabel a (passCap κ (simpleObj T a) ≫ (λ_ (simpleObj T a)).inv) =
      (P ◁ ring B a Q) ≫ κ := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  rw [passCap_eq]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← Category.assoc, ← Category.assoc, ← closeLabel_comp, Category.assoc,
    closeLabel_whiskerLeft]
  rfl

/-- Killing at one leg: the closed legs round a pair, weighted by their dimensions, project the
upper strand onto its vacuum summands times `D²`. -/
theorem sum_qdim_smul_closeLabel_passCap (hB : B.IsNondegenerate) {P Q : T.Obj}
    (κ : P ⊗ Q ⟶ 𝟙_ T.Obj) :
    letI := B.braidedCategory
    ∑ a, (T.qdim a : ℂ) • closeLabel a (passCap κ (simpleObj T a) ≫ (λ_ (simpleObj T a)).inv) =
      ((∑ a, T.qdim a * T.qdim a : ℝ) : ℂ) • ((P ◁ vacuumProjection Q) ≫ κ) := by
  simp only [closeLabel_passCap B κ, ← Linear.smul_comp, ← MonoidalLinear.whiskerLeft_smul,
    ← Preadditive.sum_comp, ← whiskerLeft_sum, sum_qdim_smul_ring B hB]

/-- Killing at a leg behind another morphism. -/
theorem sum_qdim_smul_closeLabel_comp_passCap (hB : B.IsNondegenerate) {X Y P Q : T.Obj}
    (G : X ⟶ Y ⊗ (P ⊗ Q)) (κ : P ⊗ Q ⟶ 𝟙_ T.Obj) :
    letI := B.braidedCategory
    ∑ b, (T.qdim b : ℂ) • closeLabel b ((G ▷ simpleObj T b) ≫
        (α_ Y (P ⊗ Q) (simpleObj T b)).hom ≫ (Y ◁ passCap κ (simpleObj T b))) =
      ((∑ a, T.qdim a * T.qdim a : ℝ) : ℂ) •
        (G ≫ (Y ◁ ((P ◁ vacuumProjection Q) ≫ κ)) ≫ (ρ_ Y).hom) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have h : ∀ b, closeLabel b ((G ▷ simpleObj T b) ≫
      (α_ Y (P ⊗ Q) (simpleObj T b)).hom ≫ (Y ◁ passCap κ (simpleObj T b))) =
        G ≫ (Y ◁ closeLabel b (passCap κ (simpleObj T b) ≫ (λ_ (simpleObj T b)).inv)) ≫
          (ρ_ Y).hom := by
    intro b
    rw [← closeLabel_whiskerLeft, closeLabel_comp, comp_closeLabel]
    congr 1
    monoidal
  rw [← Linear.comp_smul, ← Linear.smul_comp, ← MonoidalLinear.whiskerLeft_smul,
    ← sum_qdim_smul_closeLabel_passCap B hB]
  simp only [h, whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul, Preadditive.sum_comp,
    Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]

/-- Killing at both legs of a vertex: a pair `N` created on the left passes the first leg, part
`c` of it goes on past the second leg, and the legs are closed with the weights of their
dimensions. Both upper parts are projected onto their vacuum summands. -/
theorem sum_qdim_mul_closeLabel_twoLegs (hB : B.IsNondegenerate) {P Q P₂ Q₂ : T.Obj}
    (N : 𝟙_ T.Obj ⟶ P ⊗ Q) (c : P ⊗ Q ⟶ P₂ ⊗ Q₂) (κ : P₂ ⊗ Q₂ ⟶ 𝟙_ T.Obj) :
    letI := B.braidedCategory
    ∑ a, ∑ b, ((T.qdim a : ℂ) * T.qdim b) • closeLabel a ((λ_ (simpleObj T a)).hom ≫
        closeLabel b ((((λ_ (simpleObj T a)).inv ≫ (N ▷ simpleObj T a) ≫
            (half (P, Q) (simpleObj T a)).hom ≫ (simpleObj T a ◁ c)) ▷ simpleObj T b) ≫
          (α_ (simpleObj T a) (P₂ ⊗ Q₂) (simpleObj T b)).hom ≫
            (simpleObj T a ◁ passCap κ (simpleObj T b))) ≫ (λ_ (simpleObj T a)).inv) =
      (((∑ a, T.qdim a * T.qdim a : ℝ) : ℂ) * ((∑ a, T.qdim a * T.qdim a : ℝ) : ℂ)) •
        (N ≫ (P ◁ vacuumProjection Q) ≫ c ≫ (P₂ ◁ vacuumProjection Q₂) ≫ κ) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  set κ' := (P₂ ◁ vacuumProjection Q₂) ≫ κ
  have h2 : ∀ a, ∑ b, (T.qdim b : ℂ) • closeLabel b
      ((((λ_ (simpleObj T a)).inv ≫ (N ▷ simpleObj T a) ≫
            (half (P, Q) (simpleObj T a)).hom ≫ (simpleObj T a ◁ c)) ▷ simpleObj T b) ≫
          (α_ (simpleObj T a) (P₂ ⊗ Q₂) (simpleObj T b)).hom ≫
            (simpleObj T a ◁ passCap κ (simpleObj T b))) =
      ((∑ a, T.qdim a * T.qdim a : ℝ) : ℂ) • ((λ_ (simpleObj T a)).inv ≫
        (N ▷ simpleObj T a) ≫ passCap (c ≫ κ') (simpleObj T a)) := by
    intro a
    rw [sum_qdim_smul_closeLabel_comp_passCap B hB]
    simp only [passCap, whiskerLeft_comp, Category.assoc, κ']
  have h1 : ∀ a, closeLabel a ((λ_ (simpleObj T a)).hom ≫
      ((λ_ (simpleObj T a)).inv ≫ (N ▷ simpleObj T a) ≫ passCap (c ≫ κ') (simpleObj T a)) ≫
        (λ_ (simpleObj T a)).inv) =
      N ≫ closeLabel a (passCap (c ≫ κ') (simpleObj T a) ≫ (λ_ (simpleObj T a)).inv) := by
    intro a
    rw [comp_closeLabel]
    simp
  calc _ = ∑ a, (T.qdim a : ℂ) • closeLabel a ((λ_ (simpleObj T a)).hom ≫
        (∑ b, (T.qdim b : ℂ) • closeLabel b ((((λ_ (simpleObj T a)).inv ≫ (N ▷ simpleObj T a) ≫
            (half (P, Q) (simpleObj T a)).hom ≫ (simpleObj T a ◁ c)) ▷ simpleObj T b) ≫
          (α_ (simpleObj T a) (P₂ ⊗ Q₂) (simpleObj T b)).hom ≫
            (simpleObj T a ◁ passCap κ (simpleObj T b)))) ≫ (λ_ (simpleObj T a)).inv) := by
        simp only [Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp,
          closeLabel_sum_smul, Finset.smul_sum, smul_smul]
    _ = ((∑ a, T.qdim a * T.qdim a : ℝ) : ℂ) • ∑ a, (T.qdim a : ℂ) •
        (N ≫ closeLabel a (passCap (c ≫ κ') (simpleObj T a) ≫ (λ_ (simpleObj T a)).inv)) := by
        simp only [h2, Linear.comp_smul, Linear.smul_comp, closeLabel_smul, h1,
          smul_comm (T.qdim _ : ℂ), ← Finset.smul_sum]
    _ = _ := by
        simp only [← Linear.comp_smul, ← Preadditive.comp_sum]
        rw [sum_qdim_smul_closeLabel_passCap B hB]
        simp only [Linear.comp_smul, smul_smul, κ']

/-- The vacuum summands of a product whose right factor is projected onto its vacuum summands are
products of vacuum summands. -/
theorem vacuumProjection_tensor_comp_whiskerLeft (X Y : T.Obj) :
    vacuumProjection (X ⊗ Y) ≫ (X ◁ vacuumProjection Y) =
      vacuumProjection X ⊗ₘ vacuumProjection Y := by
  have hX : vacuumProjection (X ⊗ 𝟙_ T.Obj) = vacuumProjection X ▷ 𝟙_ T.Obj := by
    rw [whiskerRight_id, ← reassoc_of% (vacuumProjection_natural (ρ_ X).hom)]
    simp
  rw [tensorHom_def]
  rw [show vacuumProjection Y = ∑ y : Y.carrier T.one, coordinate y ≫ component y from rfl]
  simp only [whiskerLeft_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [whiskerLeft_comp, ← Category.assoc, vacuumProjection_natural (X ◁ coordinate y),
    Category.assoc]
  erw [hX]
  rw [← whisker_exchange_assoc]
  rfl

/-- The vacuum summands of both parts of a sheeted object. -/
noncomputable def vacuumPair (p : T.Obj × T.Obj) : p ⟶ p :=
  (vacuumProjection p.1, vacuumProjection p.2)

/-- A morphism out of the sheeted unit lands in the vacuum summands. -/
theorem comp_vacuumPair {p : T.Obj × T.Obj} (n : 𝟙_ (T.Obj × T.Obj) ⟶ p) :
    n ≫ vacuumPair p = n :=
  Prod.ext (comp_vacuumProjection n.1) (comp_vacuumProjection n.2)

/-- Projecting a product and its right factor projects both factors. -/
theorem vacuumPair_tensor_comp_whiskerLeft (p q : T.Obj × T.Obj) :
    vacuumPair (p ⊗ q) ≫ p ◁ vacuumPair q = vacuumPair p ⊗ₘ vacuumPair q :=
  Prod.ext (vacuumProjection_tensor_comp_whiskerLeft p.1 q.1)
    (vacuumProjection_tensor_comp_whiskerLeft p.2 q.2)

/-- A cap behind the projection of the upper part is a cap behind both projections. -/
theorem whiskerLeft_vacuumProjection_comp_cap (p : T.Obj × T.Obj)
    (κ : p.1 ⊗ p.2 ⟶ 𝟙_ T.Obj) :
    (p.1 ◁ vacuumProjection p.2) ≫ κ = (tensor T.Obj).map (vacuumPair p) ≫ κ := by
  conv_lhs => rw [← vacuumProjection_comp κ]
  rw [← Category.assoc, ← vacuumProjection_natural (p.1 ◁ vacuumProjection p.2),
    vacuumProjection_tensor_comp_whiskerLeft]
  rfl

/-- Killing at a vertex: three bundles are created on the left, the first is capped before the
first leg, the second between the legs and the third behind the second leg. Closing the legs with
the weights of their dimensions projects all three bundles onto their vacuum summands times
`D⁴`. -/
theorem sum_qdim_mul_closeLabel_vertex (hB : B.IsNondegenerate) {K₀ K₁ K₂ : T.Obj × T.Obj}
    (n : 𝟙_ (T.Obj × T.Obj) ⟶ K₀ ⊗ K₁ ⊗ K₂)
    (κ₀ : K₀.1 ⊗ K₀.2 ⟶ 𝟙_ T.Obj) (κ₁ : K₁.1 ⊗ K₁.2 ⟶ 𝟙_ T.Obj)
    (κ₂ : K₂.1 ⊗ K₂.2 ⟶ 𝟙_ T.Obj) :
    letI := B.braidedCategory
    ∑ a, ∑ b, ((T.qdim a : ℂ) * T.qdim b) • closeLabel a ((λ_ (simpleObj T a)).hom ≫
        closeLabel b ((((λ_ (simpleObj T a)).inv ≫
            ((ε (tensor T.Obj) ≫ (tensor T.Obj).map n ≫ δ (tensor T.Obj) K₀ (K₁ ⊗ K₂) ≫
              κ₀ ▷ _ ≫ (λ_ _).hom) ▷ simpleObj T a) ≫
            (half (K₁ ⊗ K₂) (simpleObj T a)).hom ≫
              (simpleObj T a ◁ (δ (tensor T.Obj) K₁ K₂ ≫ κ₁ ▷ _ ≫ (λ_ _).hom))) ▷
            simpleObj T b) ≫
          (α_ (simpleObj T a) (K₂.1 ⊗ K₂.2) (simpleObj T b)).hom ≫
            (simpleObj T a ◁ passCap κ₂ (simpleObj T b))) ≫ (λ_ (simpleObj T a)).inv) =
      (((∑ a, T.qdim a * T.qdim a : ℝ) : ℂ) * ((∑ a, T.qdim a * T.qdim a : ℝ) : ℂ)) •
        (ε (tensor T.Obj) ≫
          (tensor T.Obj).map (n ≫ (vacuumPair K₀ ⊗ₘ vacuumPair K₁ ⊗ₘ vacuumPair K₂)) ≫
            δ (tensor T.Obj) K₀ (K₁ ⊗ K₂) ≫ κ₀ ▷ _ ≫ (λ_ _).hom ≫
              δ (tensor T.Obj) K₁ K₂ ≫ κ₁ ▷ _ ≫ (λ_ _).hom ≫ κ₂) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  refine (sum_qdim_mul_closeLabel_twoLegs B hB (P := (K₁ ⊗ K₂).1) (Q := (K₁ ⊗ K₂).2)
    (P₂ := K₂.1) (Q₂ := K₂.2) _ _ κ₂).trans (congrArg _ ?_)
  have h₂ : δ (tensor T.Obj) K₁ K₂ ≫ κ₁ ▷ _ ≫ (λ_ _).hom ≫
      (tensor T.Obj).map (vacuumPair K₂) ≫ κ₂ =
      (tensor T.Obj).map (K₁ ◁ vacuumPair K₂) ≫ δ (tensor T.Obj) K₁ K₂ ≫ κ₁ ▷ _ ≫
        (λ_ _).hom ≫ κ₂ := by
    rw [← δ_natural_right_assoc]
    erw [← leftUnitor_naturality_assoc, ← whisker_exchange_assoc]
    rfl
  have h₀ : ∀ (g : K₁ ⊗ K₂ ⟶ K₁ ⊗ K₂),
      δ (tensor T.Obj) K₀ (K₁ ⊗ K₂) ≫ κ₀ ▷ _ ≫ (λ_ _).hom ≫ (tensor T.Obj).map g =
      (tensor T.Obj).map (K₀ ◁ g) ≫ δ (tensor T.Obj) K₀ (K₁ ⊗ K₂) ≫ κ₀ ▷ _ ≫ (λ_ _).hom := by
    intro g
    rw [← δ_natural_right_assoc]
    erw [← leftUnitor_naturality, ← whisker_exchange_assoc]
    rfl
  erw [whiskerLeft_vacuumProjection_comp_cap K₂ κ₂]
  simp only [Category.assoc]
  erw [whiskerLeft_vacuumProjection_comp_cap (K₁ ⊗ K₂)
    (δ (tensor T.Obj) K₁ K₂ ≫ κ₁ ▷ _ ≫ (λ_ _).hom ≫ (tensor T.Obj).map (vacuumPair K₂) ≫ κ₂)]
  rw [h₂, ← Functor.map_comp_assoc, vacuumPair_tensor_comp_whiskerLeft, reassoc_of% (h₀ _),
    ← Functor.map_comp_assoc]
  congr 3
  conv_lhs => rw [← comp_vacuumPair n]
  rw [Category.assoc, ← vacuumPair_tensor_comp_whiskerLeft K₁ K₂, whiskerLeft_comp,
    ← Category.assoc (vacuumPair (K₀ ⊗ K₁ ⊗ K₂)), vacuumPair_tensor_comp_whiskerLeft,
    tensorHom_def, Category.assoc, ← whiskerLeft_comp, vacuumPair_tensor_comp_whiskerLeft]
  simp [tensorHom_def]

end LatticeConjectures.Modular
