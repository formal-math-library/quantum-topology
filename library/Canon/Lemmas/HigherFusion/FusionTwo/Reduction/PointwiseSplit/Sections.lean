/-
Sections of the counit of a split separable monad.
-/
import Canon.CategoryTheory.Bicategory.Monad.Bimodule
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.RightSquare

/-!
# Sections of the counit of a split separable monad

A splitting of a monad with a split counit is a descent datum, the counit of a descent datum
satisfies both triangle identities, and a separability section of the monad gives a section of
the counit which is pinned down by the free 1-morphism.

* `HigherFusion.Reduction.Codescent.ofMonadSplitting`: the descent datum of a splitting.
* `HigherFusion.Reduction.Codescent.exists_section`: the section from separability.
-/

universe w v u

open CategoryTheory Bicategory

noncomputable section

namespace HigherFusion.Reduction.Codescent

variable {D : Type u} [Bicategory.{w, v} D] {a c : D} {l : a ⟶ c}

/-- A splitting with a split counit as a descent datum. -/
def ofMonadSplitting {p : a ⟶ a} [MonObj p] {r : c ⟶ a} (T : MonadSplitting p l r)
    [IsSplitEpi T.adj.counit] : Codescent (monadMul p) (monadUnit p) l where
  r := r
  ε := T.adj.counit
  s := section_ T.adj.counit
  ψ := T.ψ
  s_ε := IsSplitEpi.id T.adj.counit
  one_ψ := by
    have h : monadUnit p ≫ T.ψ.inv = T.adj.unit := by
      rw [← T.unit_ψ, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    calc _ = (monadUnit p ≫ T.ψ.inv) ▷ l ≫ (α_ l r l).hom ≫ l ◁ T.adj.counit ≫ (ρ_ l).hom := by
          simp
      _ = leftZigzag T.adj.unit T.adj.counit ≫ (ρ_ l).hom := by
          rw [h]; simp [leftZigzag, bicategoricalComp]
      _ = _ := by rw [T.adj.left_triangle]; simp
  mul_ψ := T.mul_ψ

variable {p : a ⟶ a} {μ : p ≫ p ⟶ p} {η : 𝟙 a ⟶ p} (S : Codescent μ η l)

/-- The first triangle identity of the counit. -/
theorem left_triangle : leftZigzag (η ≫ S.ψ.inv) S.ε = (λ_ l).hom ≫ (ρ_ l).inv := by
  rw [← cancel_mono (ρ_ l).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact Eq.trans (by simp [leftZigzag, act, bicategoricalComp]) S.act_one

/-- The second triangle identity of the counit. -/
theorem right_triangle (h : p ◁ η ≫ μ = (ρ_ p).hom) :
    rightZigzag (η ≫ S.ψ.inv) S.ε = (ρ_ S.r).hom ≫ (λ_ S.r).inv := by
  rw [← cancel_mono (λ_ S.r).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine S.whiskerLeft_injective ((cancel_mono S.ψ.hom).1 ?_)
  calc _ = (α_ l S.r (𝟙 a)).inv ≫ (l ≫ S.r) ◁ (η ≫ S.ψ.inv) ≫
        ((α_ l S.r (l ≫ S.r)).hom ≫ l ◁ (α_ S.r l S.r).inv ≫ l ◁ S.ε ▷ S.r ≫
          l ◁ (λ_ S.r).hom ≫ S.ψ.hom) := by
        simp [rightZigzag, bicategoricalComp]
    _ = (α_ l S.r (𝟙 a)).inv ≫ ((l ≫ S.r) ◁ (η ≫ S.ψ.inv) ≫ S.ψ.hom ▷ (l ≫ S.r)) ≫
        p ◁ S.ψ.hom ≫ μ := by rw [S.mul_ψ]; simp only [Category.assoc]
    _ = (α_ l S.r (𝟙 a)).inv ≫ S.ψ.hom ▷ 𝟙 a ≫ (p ◁ η ≫ μ) := by
        rw [whisker_exchange]
        simp only [Category.assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, Category.comp_id]
    _ = _ := by rw [h]; simp

/-- **A separability section of the monad gives a section of the counit.** -/
theorem exists_section (hl : η ▷ p ≫ μ = (λ_ p).hom) (hr : p ◁ η ≫ μ = (ρ_ p).hom)
    (sec : p ⟶ p ≫ p) (hsec : sec ≫ μ = 𝟙 p)
    (hdom : μ ≫ sec = p ◁ sec ≫ (α_ p p p).inv ≫ μ ▷ p)
    (hcod : μ ≫ sec = sec ▷ p ≫ (α_ p p p).hom ≫ p ◁ μ) :
    ∃ t : 𝟙 c ⟶ S.r ≫ l, l ◁ t = (ρ_ l).hom ≫ (λ_ l).inv ≫ η ▷ l ≫ sec ▷ l ≫
        (α_ p p l).hom ≫ p ◁ S.act ≫ S.ψ.inv ▷ l ≫ (α_ l S.r l).hom ∧ t ≫ S.ε = 𝟙 (𝟙 c) := by
  let φ₁ : l ⟶ p ≫ l := (λ_ l).inv ≫ η ▷ l ≫ sec ▷ l ≫ (α_ p p l).hom ≫ p ◁ S.act
  have h₁ : S.act ≫ φ₁ = sec ▷ l ≫ (α_ p p l).hom ≫ p ◁ S.act := by
    calc _ = 𝟙 _ ⊗≫ (𝟙 a ◁ S.act ≫ (η ≫ sec) ▷ l) ⊗≫ p ◁ S.act := by
          simp only [φ₁]; bicategory
      _ = 𝟙 _ ⊗≫ (η ≫ sec) ▷ (p ≫ l) ⊗≫ p ◁ (p ◁ S.act ≫ S.act) := by
          rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (η ≫ sec) ▷ p ▷ l ⊗≫ p ◁ ((α_ p p l).inv ≫ μ ▷ l ≫ S.act) := by
          rw [S.act_mul, Iso.inv_hom_id_assoc]; bicategory
      _ = 𝟙 _ ⊗≫ (η ▷ p ≫ (sec ▷ p ≫ (α_ p p p).hom ≫ p ◁ μ)) ▷ l ⊗≫ p ◁ S.act := by
          bicategory
      _ = _ := by rw [← hcod, reassoc_of% hl]; bicategory
  have h₂ : p ◁ φ₁ ≫ (α_ p p l).inv ≫ μ ▷ l =
      sec ▷ l ≫ (α_ p p l).hom ≫ p ◁ S.act := by
    calc _ = 𝟙 _ ⊗≫ p ◁ ((η ≫ sec) ▷ l) ⊗≫ ((p ≫ p) ◁ S.act ≫ μ ▷ l) := by
          simp only [φ₁]; bicategory
      _ = 𝟙 _ ⊗≫ (p ◁ η ≫ (p ◁ sec ≫ (α_ p p p).inv ≫ μ ▷ p)) ▷ l ⊗≫ p ◁ S.act := by
          rw [whisker_exchange]; bicategory
      _ = _ := by rw [← hdom, reassoc_of% hr]; bicategory
  obtain ⟨t, ht⟩ := S.exists_whiskerLeft_eq
    ((ρ_ l).hom ≫ φ₁ ≫ S.ψ.inv ▷ l ≫ (α_ l S.r l).hom) (by
      have h₃ : (α_ p l S.r).inv ≫ S.act ▷ S.r = p ◁ S.ψ.hom ≫ μ ≫ S.ψ.inv := by
        rw [← cancel_mono S.ψ.hom]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rw [S.act_ψ, Iso.inv_hom_id_assoc]
      calc _ = 𝟙 _ ⊗≫ (S.act ≫ φ₁) ⊗≫ S.ψ.inv ▷ l ⊗≫ 𝟙 _ := by bicategory
        _ = 𝟙 _ ⊗≫ p ◁ φ₁ ⊗≫ (μ ≫ S.ψ.inv) ▷ l ⊗≫ 𝟙 _ := by rw [h₁, ← h₂]; bicategory
        _ = 𝟙 _ ⊗≫ p ◁ φ₁ ⊗≫
              (p ◁ (S.ψ.inv ≫ S.ψ.hom) ≫ μ ≫ S.ψ.inv) ▷ l ⊗≫ 𝟙 _ := by simp
        _ = 𝟙 _ ⊗≫ p ◁ φ₁ ⊗≫ p ◁ S.ψ.inv ▷ l ⊗≫
              (p ◁ S.ψ.hom ≫ μ ≫ S.ψ.inv) ▷ l ⊗≫ 𝟙 _ := by bicategory
        _ = _ := by rw [← h₃]; bicategory)
  refine ⟨t, ht.trans (by simp [φ₁]), S.whiskerLeft_injective ?_⟩
  have h₄ : φ₁ ≫ S.act = 𝟙 l := by
    calc _ = (λ_ l).inv ≫ η ▷ l ≫ sec ▷ l ≫ ((α_ p p l).hom ≫ p ◁ S.act ≫ S.act) := by
          simp only [φ₁, Category.assoc]
      _ = (λ_ l).inv ≫ η ▷ l ≫ (sec ≫ μ) ▷ l ≫ S.act := by
          rw [← S.act_mul]; simp only [comp_whiskerRight, Category.assoc]
      _ = _ := by rw [hsec, id_whiskerRight, Category.id_comp, S.act_one]; simp
  calc _ = l ◁ t ≫ l ◁ S.ε := whiskerLeft_comp _ _ _
    _ = (ρ_ l).hom ≫ (φ₁ ≫ S.act) ≫ (ρ_ l).inv := by rw [ht]; simp [act]
    _ = _ := by rw [h₄]; simp

end HigherFusion.Reduction.Codescent
