/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.RowVector
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.ThroughCell
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Strip.Strand

/-!
# The vector of a strand at a coupon

A strand at a coupon runs through a cell of four triangles. Its vector is put together from the
states of these triangles and from a vector in its middle.

## Main definitions

* `FurtherTheorems.GraphHQFT.strandVector`, `FurtherTheorems.GraphHQFT.strandCovector`: the vector of a
  strand below a coupon and the covector of one above it.

## Main results

* `FurtherTheorems.GraphHQFT.strand_eq_strandVector`,
  `FurtherTheorems.GraphHQFT.asOutput_strand_eq_strandCovector`: a strand between its two sides has
  these vectors.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT FurtherTheory.GraphHQFT
open TensorCat.Grading
open FieldTheoryResults.CouponRows (Cell)

universe w w' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

section Cell

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  {G : Type w'} [Group G] {γ : Grading G C} {ι : Type}
  (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A) {V : ι → γ.GCentre} {J I₀ : Type*} {T : J → C}
  (B : ∀ a b c : J, I₀ → (T b ⟶ T a ⊗ T c)) (B' : ∀ a b c : J, I₀ → (T a ⊗ T c ⟶ T b))
  {hi lo : ι → J}

open scoped Classical in
/-- The vector of a strand with the vector `y` in its middle, through a cell. -/
def strandVector (y : ∀ a, T (hi a) ⟶ T (lo a) ⊗ (V a).1) (s : G × ι) (v : J) (z : Cell J I₀) :
    T v ⟶ (cr s.1 (V s.2)).pt.1 ⊗ T z.side :=
  if h : γ.component s.1 (T z.cut) then
    throughCell (B z.downLeft v z.upLeft (z.state 0)) (B (hi s.2) z.upLeft z.upRight (z.state 1))
      (y s.2) (B' z.downLeft z.cut (lo s.2) (z.state 2)) ((cr s.1 (V s.2)).e (T z.cut) h).hom
      (B' z.cut z.side z.upRight (z.state 3))
  else 0

open scoped Classical in
/-- The covector of a strand with the covector `y` in its middle, through a cell. -/
def strandCovector (y : ∀ a, T (lo a) ⊗ (V a).1 ⟶ T (hi a)) (s : G × ι) (v : J) (z : Cell J I₀) :
    (cr s.1 (V s.2)).pt.1 ⊗ T z.side ⟶ T v :=
  if h : γ.component s.1 (T z.cut) then
    backThroughCell (B z.cut z.side z.upRight (z.state 3))
      ((cr s.1 (V s.2)).e (T z.cut) h).inv (B z.downLeft z.cut (lo s.2) (z.state 2)) (y s.2)
      (B' (hi s.2) z.upLeft z.upRight (z.state 1)) (B' z.downLeft v z.upLeft (z.state 0))
  else 0

end Cell

section Turn

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {v A d h B l c s V V' U U' W : C}

/-- A strand between the vectors of its sides. -/
theorem strand_comp_eq_betweenSides (x₀ : v ⟶ A ⊗ d) (x₁ : d ⟶ h ⊗ B) (y : h ⟶ V ⊗ l)
    (κ : A ⊗ V ⟶ U ⊗ A) (x₂ : A ⊗ l ⟶ c) (x₃ : c ⊗ B ⟶ s) (θ : U ⟶ W) :
    strand (x₀ ≫ A ◁ x₁) y κ ((α_ A l B).inv ≫ x₂ ▷ B ≫ x₃) ≫ θ ▷ s =
      betweenSides x₀ x₁ y (κ ≫ θ ▷ A) x₂ x₃ := by
  simp only [strand, betweenSides, Category.assoc, comp_whiskerRight, whisker_exchange]
  simp

/-- A strand between the vectors of its sides, turned. -/
theorem turn_strand_eq_backBetweenSides (x₃ : s ⟶ c ⊗ B) (x₂ : c ⟶ A ⊗ l) (y : l ⟶ V' ⊗ h)
    (κ : A ⊗ V' ⟶ U' ⊗ A) (x₁ : h ⊗ B ⟶ d) (x₀ : A ⊗ d ⟶ v) (a : U ⊗ U' ⟶ 𝟙_ C)
    (b : V ⊗ V' ⟶ 𝟙_ C) (K : U ⊗ A ⟶ A ⊗ V)
    (hK : U ◁ κ ≫ (α_ U U' A).inv ≫ a ▷ A ≫ (λ_ A).hom =
      (α_ U A V').inv ≫ K ▷ V' ≫ (α_ A V V').hom ≫ A ◁ b ≫ (ρ_ A).hom) :
    U ◁ strand (x₃ ≫ x₂ ▷ B ≫ (α_ A l B).hom) y κ (A ◁ x₁ ≫ x₀) ≫ (α_ U U' v).inv ≫ a ▷ v ≫
        (λ_ v).hom =
      backBetweenSides x₃ x₂ K (V ◁ y ≫ (α_ V V' h).inv ≫ b ▷ h ≫ (λ_ h).hom) x₁ x₀ := by
  calc
    _ = U ◁ (x₃ ≫ x₂ ▷ B ≫ (α_ A l B).hom) ⊗≫ U ◁ A ◁ y ▷ B ⊗≫ U ◁ κ ▷ (h ⊗ B) ⊗≫
          ((U ⊗ U') ◁ (A ◁ x₁ ≫ x₀) ≫ a ▷ v) ⊗≫ 𝟙 v := by
      dsimp only [strand]
      monoidal
    _ = U ◁ (x₃ ≫ x₂ ▷ B ≫ (α_ A l B).hom) ⊗≫ U ◁ A ◁ y ▷ B ⊗≫
          (U ◁ κ ≫ (α_ U U' A).inv ≫ a ▷ A ≫ (λ_ A).hom) ▷ (h ⊗ B) ⊗≫ A ◁ x₁ ≫ x₀ := by
      rw [whisker_exchange]
      monoidal
    _ = U ◁ (x₃ ≫ x₂ ▷ B ≫ (α_ A l B).hom) ⊗≫ ((U ⊗ A) ◁ y ≫ K ▷ (V' ⊗ h)) ▷ B ⊗≫
          A ◁ b ▷ (h ⊗ B) ⊗≫ A ◁ x₁ ≫ x₀ := by
      rw [hK]
      monoidal
    _ = _ := by
      rw [whisker_exchange]
      dsimp only [backBetweenSides]
      monoidal

/-- A morphism bent by a pairing and back. -/
theorem turn_bent {i j : C} [ExactPairing V' V] (f : V ⊗ i ⟶ j) :
    V ◁ ((λ_ i).inv ≫ η_ V' V ▷ i ≫ (α_ V' V i).hom ≫ V' ◁ f) ≫ (α_ V V' j).inv ≫ ε_ V' V ▷ j ≫
      (λ_ j).hom = f := by
  calc
    _ = 𝟙 (V ⊗ i) ⊗≫ V ◁ η_ V' V ▷ i ⊗≫ ((V ⊗ V') ◁ f ≫ ε_ V' V ▷ j) ⊗≫ 𝟙 j := by monoidal
    _ = 𝟙 (V ⊗ i) ⊗≫ (V ◁ η_ V' V ⊗≫ ε_ V' V ▷ V) ▷ i ⊗≫ f := by
      rw [whisker_exchange]
      monoidal
    _ = f := by
      rw [ExactPairing.coevaluation_evaluation'']
      monoidal

theorem whiskerRight_comp_backBetweenSides (x₃ : s ⟶ c ⊗ B) (x₂ : c ⟶ A ⊗ l) (κ : U ⊗ A ⟶ A ⊗ V)
    (y : V ⊗ l ⟶ h) (x₁ : h ⊗ B ⟶ d) (x₀ : A ⊗ d ⟶ v) (θ : W ⟶ U) :
    θ ▷ s ≫ backBetweenSides x₃ x₂ κ y x₁ x₀ = backBetweenSides x₃ x₂ (θ ▷ A ≫ κ) y x₁ x₀ := by
  simp only [backBetweenSides, comp_whiskerRight, Category.assoc]
  rw [← whisker_exchange_assoc]
  simp

end Turn

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  {γ : Grading G C}

/-- A strand turned to an output. -/
theorem asOutput_forget [RightRigidCategory γ.GCentre] [PivotalCategoryB γ.GCentre] (U : γ.GCentre)
    (e : Bool) {i j : C} (x : i ⟶ (signed (e != false) U).1 ⊗ j) :
    asOutput (GCentre.forget γ) U e x = (signed (e != true) U).1 ◁ x ≫ (α_ _ _ _).inv ≫
      (cap U e).f ▷ j ≫ (λ_ j).hom := by
  have key : ∀ {X Y : C} (f : X ⟶ Y), 𝟙 _ ≫ f ≫ 𝟙 _ = f := by simp
  exact congrArg (fun f : (signed (e != true) U).1 ⊗ (signed (e != false) U).1 ⟶ 𝟙_ C =>
    _ ≫ _ ≫ f ▷ j ≫ _) (key _)

variable {k : Type w} [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]

/-- The dual vector in the middle of an arc, turned back. -/
theorem turn_fromMiddle [RightRigidCategory γ.GCentre] [PivotalCategoryB γ.GCentre] (V : γ.GCentre)
    (n : ℕ) (i j : C) :
    V.1 ◁ fromMiddle k (GCentre.forget γ) V n i j false ≫ (α_ V.1 (Vᘁ : γ.GCentre).1 j).inv ≫
      (cap V false).f ▷ j ≫ (λ_ j).hom = covec k j (V.1 ⊗ i) n := by
  let _ := PivotalCategoryB.leftDualPairing V
  let _ : ExactPairing (Vᘁ : γ.GCentre).1 V.1 :=
    { coevaluation' := RelativeCenter.Hom.f (η_ (Vᘁ : γ.GCentre) V)
      evaluation' := RelativeCenter.Hom.f (ε_ (Vᘁ : γ.GCentre) V)
      coevaluation_evaluation' := congrArg (fun m => m.f)
        (ExactPairing.coevaluation_evaluation (Vᘁ : γ.GCentre) V)
      evaluation_coevaluation' := congrArg (fun m => m.f)
        (ExactPairing.evaluation_coevaluation (Vᘁ : γ.GCentre) V) }
  refine Eq.trans (congrArg (V.1 ◁ · ≫ _) ?_)
    (turn_bent (V' := (Vᘁ : γ.GCentre).1) (covec k j (V.1 ⊗ i) n))
  have key : ∀ {X Y : C} (f : X ⟶ Y), 𝟙 _ ≫ f ≫ 𝟙 _ = f := by simp
  exact congrArg (fun f : 𝟙_ C ⟶ (Vᘁ : γ.GCentre).1 ⊗ V.1 => (λ_ i).inv ≫ f ▷ i ≫ _) (key _)

variable (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A) {ι : Type} {V : ι → γ.GCentre} {J : Type*}
  {T : J → C} {deg : J → G} (hT : ∀ {j g}, γ.component g (T j) ↔ deg j = g) {hi lo : ι → J}

include hT

/-- **The vector of a strand below a coupon.** -/
theorem strand_eq_strandVector {U : γ.GCentre} (s : G × ι) (θ : U ⟶ (cr s.1 (V s.2)).pt)
    (κ : ∀ A : C, A ⊗ (V s.2).1 ⟶ U.1 ⊗ A)
    (hκ : ∀ A (hA : γ.component s.1 A), κ A ≫ θ.f ▷ A = ((cr s.1 (V s.2)).e A hA).hom)
    (hκ' : ∀ A, ¬ γ.component s.1 A → κ A = 0) (y : ∀ a, T (hi a) ⟶ T (lo a) ⊗ (V a).1)
    (y' : T (hi s.2) ⟶ (V s.2).1 ⊗ T (lo s.2)) (hl : γ.component 1 (T (lo s.2)))
    (hy : y s.2 = y' ≫ ((V s.2).2.β _ hl).hom) (v : J) (z : Cell J ℕ) :
    strand (vec k (T v) (T z.downLeft ⊗ T z.upLeft) (z.state 0) ≫
        T z.downLeft ◁ vec k (T z.upLeft) (T (hi s.2) ⊗ T z.upRight) (z.state 1)) y'
      (κ (T z.downLeft)) ((α_ _ _ _).inv ≫
        covec k (T z.cut) (T z.downLeft ⊗ T (lo s.2)) (z.state 2) ▷ T z.upRight ≫
          covec k (T z.side) (T z.cut ⊗ T z.upRight) (z.state 3)) ≫ θ.f ▷ T z.side =
      strandVector cr (fun a b c n => vec k (T b) (T a ⊗ T c) n) (fun _ _ _ n => covec k _ _ n) y s
        v z := by
  have hx : deg z.cut ≠ deg z.downLeft → covec k (T z.cut) (T z.downLeft ⊗ T (lo s.2))
      (z.state 2) = 0 := fun h => γ.eq_zero_of_ne h.symm
    (by simpa using γ.tensor_mem (hT.2 rfl) hl) (hT.2 rfl) _
  have hzero : ∀ {v A d h B l c s V U : C} (x₀ : v ⟶ A ⊗ d) (x₁ : d ⟶ h ⊗ B) (y : h ⟶ V ⊗ l)
      (κ : A ⊗ V ⟶ U ⊗ A) (x₂ : A ⊗ l ⟶ c) (x₃ : c ⊗ B ⟶ s), κ = 0 ∨ x₂ = 0 →
        betweenSides x₀ x₁ y κ x₂ x₃ = 0 := by
    rintro v A d h B l c s V U x₀ x₁ y κ x₂ x₃ (rfl | rfl) <;> simp [betweenSides]
  rw [strand_comp_eq_betweenSides, strandVector]
  split_ifs with h'
  · by_cases h : γ.component s.1 (T z.downLeft)
    · rw [throughCell_eq (cr s.1 (V s.2)) h hl h' (by simpa using γ.tensor_mem h hl), hκ _ h, hy,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · have hx := hx fun e => h (hT.2 (e ▸ hT.1 h'))
      rw [hzero _ _ _ _ _ _ (.inr hx), throughCell, hx]
      simp
  · by_cases h : γ.component s.1 (T z.downLeft)
    · exact hzero _ _ _ _ _ _ (.inr (hx fun e => h' (hT.2 (e ▸ hT.1 h))))
    · rw [hκ' _ h, hzero _ _ _ _ _ _ (.inl Limits.zero_comp)]

/-- **The covector of a strand above a coupon.** -/
theorem asOutput_strand_eq_strandCovector [RightRigidCategory γ.GCentre]
    [PivotalCategoryB γ.GCentre] {U : γ.GCentre} (s : G × ι) (θ : U ≅ (cr s.1 (V s.2)).pt)
    (κ : ∀ A : C, A ⊗ ((V s.2)ᘁ : γ.GCentre).1 ⟶ (Uᘁ : γ.GCentre).1 ⊗ A)
    (hκ : ∀ A (hA : γ.component s.1 A), U.1 ◁ κ A ≫ (α_ _ _ _).inv ≫ (cap U false).f ▷ A ≫
        (λ_ A).hom = (α_ _ _ _).inv ≫ (θ.hom.f ▷ A ≫ ((cr s.1 (V s.2)).e A hA).inv) ▷ _ ≫
      (α_ _ _ _).hom ≫ A ◁ (cap (V s.2) false).f ≫ (ρ_ A).hom)
    (hκ' : ∀ A, ¬ γ.component s.1 A → κ A = 0) (y : ∀ a, T (lo a) ⊗ (V a).1 ⟶ T (hi a)) (n : ℕ)
    (hl : γ.component 1 (T (lo s.2)))
    (hy : y s.2 = ((V s.2).2.β _ hl).inv ≫ covec k (T (hi s.2)) ((V s.2).1 ⊗ T (lo s.2)) n) (v : J)
    (z : Cell J ℕ) :
    θ.inv.f ▷ T z.side ≫ asOutput (GCentre.forget γ) U false
        (strand (vec k (T z.side) (T z.cut ⊗ T z.upRight) (z.state 3) ≫
          vec k (T z.cut) (T z.downLeft ⊗ T (lo s.2)) (z.state 2) ▷ T z.upRight ≫ (α_ _ _ _).hom)
        (fromMiddle k (GCentre.forget γ) (V s.2) n (T (lo s.2)) (T (hi s.2)) false)
        (κ (T z.downLeft))
        (T z.downLeft ◁ covec k (T z.upLeft) (T (hi s.2) ⊗ T z.upRight) (z.state 1) ≫
          covec k (T v) (T z.downLeft ⊗ T z.upLeft) (z.state 0))) =
      strandCovector cr (fun a b c n => vec k (T b) (T a ⊗ T c) n) (fun _ _ _ n => covec k _ _ n) y
        s v z := by
  have hx : deg z.cut ≠ deg z.downLeft → vec k (T z.cut) (T z.downLeft ⊗ T (lo s.2))
      (z.state 2) = 0 := fun h => γ.eq_zero_of_ne h (hT.2 rfl)
    (by simpa using γ.tensor_mem (hT.2 rfl) hl) _
  have hzero : ∀ {v A d h B l c s V U : C} (x₃ : s ⟶ c ⊗ B) (x₂ : c ⟶ A ⊗ l) (κ : U ⊗ A ⟶ A ⊗ V)
      (y : V ⊗ l ⟶ h) (x₁ : h ⊗ B ⟶ d) (x₀ : A ⊗ d ⟶ v), x₂ = 0 →
        backBetweenSides x₃ x₂ κ y x₁ x₀ = 0 := by
    rintro v A d h B l c s V U x₃ x₂ κ y x₁ x₀ rfl
    simp [backBetweenSides]
  refine (congrArg (θ.inv.f ▷ T z.side ≫ ·) (asOutput_forget U false _)).trans ?_
  by_cases h : γ.component s.1 (T z.downLeft)
  · have h₁ := turn_strand_eq_backBetweenSides
      (vec k (T z.side) (T z.cut ⊗ T z.upRight) (z.state 3))
      (vec k (T z.cut) (T z.downLeft ⊗ T (lo s.2)) (z.state 2))
      (fromMiddle k (GCentre.forget γ) (V s.2) n (T (lo s.2)) (T (hi s.2)) false) (κ (T z.downLeft))
      (covec k (T z.upLeft) (T (hi s.2) ⊗ T z.upRight) (z.state 1))
      (covec k (T v) (T z.downLeft ⊗ T z.upLeft) (z.state 0)) (cap U false).f (cap (V s.2) false).f
      (θ.hom.f ▷ _ ≫ ((cr s.1 (V s.2)).e _ h).inv) (hκ _ h)
    have h₂ : θ.inv.f ▷ T z.downLeft ≫ θ.hom.f ▷ T z.downLeft ≫ ((cr s.1 (V s.2)).e _ h).inv =
        ((cr s.1 (V s.2)).e _ h).inv := by
      have : θ.inv.f ≫ θ.hom.f = 𝟙 _ := congrArg (fun m => m.f) θ.inv_hom_id
      rw [← comp_whiskerRight_assoc, this, id_whiskerRight, Category.id_comp]
    refine (congrArg (_ ≫ ·) (h₁.trans (congrArg (fun f => backBetweenSides _ _ _ f _ _)
      (turn_fromMiddle (V s.2) n _ _)))).trans ((whiskerRight_comp_backBetweenSides _ _ _ _ _ _
        θ.inv.f).trans ((congrArg (fun f => backBetweenSides _ _ f _ _ _) h₂).trans ?_))
    rw [strandCovector]
    split_ifs with h'
    · rw [backThroughCell_eq (cr s.1 (V s.2)) h hl h' (by simpa using γ.tensor_mem h hl), hy,
        Iso.hom_inv_id_assoc]
    · exact hzero _ _ _ _ _ _ (hx fun e => h' (hT.2 (e ▸ hT.1 h)))
  · have hs : ∀ {A B L R L' R' U V : C} (l : L' ⟶ A ⊗ L ⊗ B) (y : L ⟶ V ⊗ R) (r : A ⊗ R ⊗ B ⟶ R'),
        strand l y (0 : A ⊗ V ⟶ U ⊗ A) r = 0 := fun _ _ _ => by simp [strand]
    have h₀ : ∀ {s t U U' v w : C} (a : t ⟶ U ⊗ s) (b : U ⊗ U' ⊗ v ⟶ w),
        a ≫ U ◁ (0 : s ⟶ U' ⊗ v) ≫ b = 0 := fun _ _ => by simp
    rw [hκ' _ h]
    refine ((congrArg (fun f => _ ≫ _ ◁ f ≫ _) (hs _ _ _)).trans (h₀ _ _)).trans ?_
    rw [strandCovector]
    split_ifs with h'
    · rw [backThroughCell, hx fun e => h (hT.2 (e ▸ hT.1 h'))]
      simp
    · rfl

end FurtherTheorems.GraphHQFT

end
