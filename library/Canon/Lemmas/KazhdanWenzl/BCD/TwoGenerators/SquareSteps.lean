/-
Two steps from one generator to an object in a product with a common summand of the squares.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.TwoGenerators.ThreeBoxes

/-!
# Double braidings along two steps that end in a product with two boxes

Let the simple objects of a semisimple braided tensor category be labelled under the one-box rule in
two ways, with the same objects of two boxes.

* `TubaWenzl.HasThreeSummandSquare.eq_of_two_steps`: the double braidings along two steps from `V`
  to an object that occurs in only one of the products of `V` with the summands of `X ⊗ X`.
* `TubaWenzl.eq_of_two_steps`: the two steps from the generator of the second labelling to an object
  of three boxes, in the first labelling.
-/

namespace TubaWenzl

open CategoryTheory MonoidalCategory BraidedCategory TensorCat KazhdanWenzl

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsTensor k C] [IsSemisimple C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {a b c : k}

/-- The double braidings along two steps from `V` to `U`, if `U` occurs neither in `V ⊗ B` nor in
`V` and the double braiding of `V` and `A` is a scalar on it. -/
theorem HasThreeSummandSquare.eq_of_two_steps {X A B : C} (h : HasThreeSummandSquare X A B)
    (he : HasEigenvalues X A B a b c) (ha : a ≠ 0) {V W U : C} (hB : ∀ g : U ⟶ V ⊗ B, g = 0)
    (hV : ∀ g : U ⟶ V, g = 0) {m n z : k} (hA : ∀ g : U ⟶ V ⊗ A, g ≫ monodromy V A = z • g)
    {i : W ⟶ V ⊗ X} {j : U ⟶ W ⊗ X} (hi : i ≫ monodromy V X = m • i)
    (hj : j ≫ monodromy W X = n • j) (hne : j ≫ i ▷ X ≠ 0) : n = a ^ 2 * m ∧ m ^ 2 = z := by
  obtain ⟨s, g, hs, e⟩ := h.exists_eq_comp he hB hV (j ≫ i ▷ X)
  have hL : (j ≫ i ▷ X) ≫ lastTwo (β_ X X).hom V = a • (j ≫ i ▷ X) := by
    rw [e]
    simp only [lastTwo, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← whiskerLeft_comp_assoc, hs]
    simp
  have hM : (j ≫ i ▷ X) ≫ monodromy V X ▷ X = m • (j ≫ i ▷ X) := by
    rw [Category.assoc, ← comp_whiskerRight, hi, MonoidalLinear.smul_whiskerRight, Linear.comp_smul]
  refine ⟨monodromy_eq_of_comp_braiding hi hj hne hL, mul_right_cancel₀ ha ?_⟩
  have e1 : (j ≫ i ▷ X) ≫ (α_ V X X).hom ≫ monodromy V (X ⊗ X) ≫ (α_ V X X).inv =
      z • (j ≫ i ▷ X) := by
    rw [e]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [monodromy_naturality_right_assoc, ← Category.assoc g, hA, Linear.smul_comp]
  have e2 := congrArg ((j ≫ i ▷ X) ≫ ·) (monodromy_square V X)
  simp only [← Category.assoc] at e1 e2 hL hM
  rw [e1, hM, Linear.smul_comp, Linear.smul_comp, Linear.smul_comp, hL, Linear.smul_comp, hM,
    smul_smul, smul_smul, smul_smul] at e2
  linear_combination -smul_left_injective k hne e2

variable {S S' : Set YoungDiagram} {X Y : YoungDiagram → C} {a' b' c' : k}

/-- **Two steps to three boxes.** Let `A` and `B` be the objects of the two diagrams `α` and `β` of
two boxes for the second labelling and the summands of the square of the generator of the first, and
let `ν` and `ρ` be the labels of two steps from the generator of the second labelling to the object
of a diagram `σ` that is not one box away from `β`. Then the double braidings along the steps
satisfy these equations. -/
theorem eq_of_two_steps (h : IsBoxRuleLabelling S X) (h' : IsBoxRuleLabelling S' Y)
    {α β σ : YoungDiagram} (hα : α ∈ S') (hβ : β ∈ S') (hσ : σ ∈ S') (hσβ : ¬Adjacent β σ)
    (hσ1 : σ ≠ oneBox) (hs' : HasThreeSummandSquare (Y oneBox) (Y α) (Y β))
    (he' : HasEigenvalues (Y oneBox) (Y α) (Y β) a' b' c') {A B : C} (i : A ≅ Y α) (j : B ≅ Y β)
    (hs : HasThreeSummandSquare (X oneBox) A B) (he : HasEigenvalues (X oneBox) A B a b c)
    (ha : a ≠ 0) {lam ν ρ : YoungDiagram} (hl : lam ∈ S) (hν : ν ∈ S) (hρ : ρ ∈ S)
    (e : Y oneBox ≅ X lam) (eσ : Y σ ≅ X ρ) (h1 : Adjacent lam ν) (h2 : Adjacent ν ρ) {m n : k}
    (hm : ∀ f : X ν ⟶ Y oneBox ⊗ X oneBox, f ≫ monodromy (Y oneBox) (X oneBox) = m • f)
    (hn : ∀ f : X ρ ⟶ X ν ⊗ X oneBox, f ≫ monodromy (X ν) (X oneBox) = n • f) :
    n = a ^ 2 * m ∧ m ^ 2 = a' ^ 4 := by
  have := h.2.2.2.1 ρ hρ
  let s := IsBoxRuleLabelling.boxRetract h hl ⟨ν, hν, h1⟩
  let t := IsBoxRuleLabelling.boxRetract h hν ⟨ρ, hρ, h2⟩
  -- a morphism to a product with an object of two boxes, moved to the second labelling
  let mv : ∀ {D : C} {δ : YoungDiagram}, (D ≅ Y δ) → (X ρ ⟶ Y oneBox ⊗ D) →
      (Y σ ⟶ Y δ ⊗ Y oneBox) := fun {D δ} d g =>
    eσ.hom ≫ g ≫ (β_ _ _).hom ≫ d.hom ▷ Y oneBox
  refine hs.eq_of_two_steps he ha (V := Y oneBox) (fun g => ?_) (fun g => ?_) (fun g => ?_)
    (i := s.i ≫ e.inv ▷ X oneBox) (hm _) (hn t.i) fun h0 => id_nonzero (X ρ) ?_
  · have e1 := (IsBoxRuleLabelling.hom_box_eq_zero k h' hβ hσ hσβ).1 (mv j g)
    have e2 := congrArg (fun f => eσ.inv ≫ f ≫ j.inv ▷ Y oneBox ≫ (β_ _ _).inv) e1
    simpa [mv] using e2
  · have e1 := IsBoxRuleLabelling.hom_eq_zero k h' hσ h'.2.1 hσ1 (eσ.hom ≫ g)
    rw [← Category.id_comp g, ← eσ.inv_hom_id, Category.assoc, e1, Limits.comp_zero]
  · have e1 := comp_monodromy_eq_of_not_adjacent h' hα hβ hσ hs' he' hσβ hσ1 (mv i g)
    have e2 : monodromy (Y oneBox) A ≫ (β_ _ _).hom ≫ i.hom ▷ Y oneBox =
        (β_ _ _).hom ≫ i.hom ▷ Y oneBox ≫ monodromy (Y α) (Y oneBox) := by
      rw [monodromy_naturality_left]
      simp [monodromy]
    rw [← cancel_epi eσ.hom, ← cancel_mono ((β_ _ _).hom ≫ i.hom ▷ Y oneBox)]
    simp only [mv, Category.assoc, Linear.smul_comp, Linear.comp_smul] at e1 ⊢
    rw [e2, e1]
  · have e1 : (s.i ≫ e.inv ▷ X oneBox) ≫ e.hom ▷ X oneBox ≫ s.r = 𝟙 (X ν) := by
      simp [s.retract]
    rw [← t.retract, ← Category.id_comp t.r, ← id_whiskerRight, ← e1, comp_whiskerRight,
      Category.assoc, reassoc_of% h0, Limits.zero_comp]

end TubaWenzl
