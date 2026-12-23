/-
Relations between the copies of an endomorphism on neighbouring factors.
-/
import Canon.Published3.KazhdanWenzl.Adjacent
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Endomorphisms on neighbouring factors: relations

An endomorphism of `X ⊗ X` with a quadratic relation that satisfies the braid relation on the
third power gives operators on the tensor powers of `X` with the relations of the Hecke algebra.

* `adjacent_comm`, `adjacent_braid`, `adjacent_quadratic`: the relations on a tensor power.
* `generator_quadratic`, `generator_braid`: the two relations for `q - (1 + q) a`, with an
  idempotent `a` that satisfies the relation of Kazhdan and Wenzl.
* `adjacent_generator`: this endomorphism on two neighbouring factors.
-/

namespace Published3.KazhdanWenzl

open CategoryTheory MonoidalCategory BraidRep

universe w v u

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

theorem onFirst_naturality (a : X ⊗ X ⟶ X ⊗ X) {Y Z : C} (g : Y ⟶ Z) :
    onFirst a Y ≫ X ◁ X ◁ g = X ◁ X ◁ g ≫ onFirst a Z := by
  simp only [onFirst, Category.assoc]
  rw [← associator_naturality_right, ← whisker_exchange_assoc,
    associator_inv_naturality_right_assoc]

theorem onFirst_tensor (a : X ⊗ X ⟶ X ⊗ X) (Y : C) : onFirst a (X ⊗ Y) =
    (reassoc X Y).inv ≫ onFirst a X ▷ Y ≫ (reassoc X Y).hom := by
  simp only [onFirst, reassoc, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv]
  monoidal

theorem whiskerLeft_onFirst (a : X ⊗ X ⟶ X ⊗ X) (Y : C) : X ◁ onFirst a Y =
    (reassoc X Y).inv ≫ (X ◁ a) ▷ Y ≫ (reassoc X Y).hom := by
  simp only [onFirst, reassoc, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv]
  monoidal

/-- On disjoint pairs of neighbouring factors an endomorphism of `X ⊗ X` commutes with itself. -/
theorem adjacent_comm (a : X ⊗ X ⟶ X ⊗ X) : ∀ (n : ℕ) (i j : Fin (n - 1)),
    (i : ℕ) + 2 ≤ (j : ℕ) → adjacent a n i * adjacent a n j = adjacent a n j * adjacent a n i
  | 0, i, _, _ => i.elim0
  | 1, i, _, _ => i.elim0
  | 2, i, j, h => by omega
  | n + 3, i, j, h => by
    induction j using Fin.cases with
    | zero => simp at h
    | succ j =>
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => simp at h
        | succ j => exact (onFirst_naturality a _).symm
      | succ i =>
        have ih := adjacent_comm a (n + 2) i j (by simpa using h)
        simp only [End.mul_def] at ih ⊢
        change X ◁ adjacent a (n + 2) j ≫ X ◁ adjacent a (n + 2) i =
          X ◁ adjacent a (n + 2) i ≫ X ◁ adjacent a (n + 2) j
        rw [← whiskerLeft_comp, ih, whiskerLeft_comp]

/-- An endomorphism of `X ⊗ X` that satisfies the braid relation on the third power satisfies it
on all neighbouring factors of a tensor power. -/
theorem adjacent_braid (a : X ⊗ X ⟶ X ⊗ X)
    (ha : onFirst a X ≫ X ◁ a ≫ onFirst a X = X ◁ a ≫ onFirst a X ≫ X ◁ a) :
    ∀ (n : ℕ) (i j : Fin (n - 1)), (j : ℕ) = (i : ℕ) + 1 →
      adjacent a n i * adjacent a n j * adjacent a n i =
        adjacent a n j * adjacent a n i * adjacent a n j
  | 0, i, _, _ => i.elim0
  | 1, i, _, _ => i.elim0
  | 2, i, j, h => by omega
  | n + 3, i, j, h => by
    induction j using Fin.cases with
    | zero => simp at h
    | succ j =>
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero =>
          simp only [End.mul_def]
          change onFirst a (X ⊗ tensorPow X n) ≫ X ◁ onFirst a (tensorPow X n) ≫
            onFirst a (X ⊗ tensorPow X n) = X ◁ onFirst a (tensorPow X n) ≫
              onFirst a (X ⊗ tensorPow X n) ≫ X ◁ onFirst a (tensorPow X n)
          rw [onFirst_tensor, whiskerLeft_onFirst]
          apply conj_braid_rel
          simpa only [comp_whiskerRight, Category.assoc] using
            congrArg (fun f => f ▷ tensorPow X n) ha
        | succ j => simp at h
      | succ i =>
        have ih := adjacent_braid a ha (n + 2) i j (by simpa using h)
        simp only [End.mul_def] at ih ⊢
        change X ◁ adjacent a (n + 2) i ≫ X ◁ adjacent a (n + 2) j ≫ X ◁ adjacent a (n + 2) i =
          X ◁ adjacent a (n + 2) j ≫ X ◁ adjacent a (n + 2) i ≫ X ◁ adjacent a (n + 2) j
        simp only [← whiskerLeft_comp, ih]

end Monoidal

section Linear

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {X : C}

/-- A quadratic relation for an endomorphism holds for it with a further factor on the left. -/
theorem whiskerLeft_quadratic {a b : k} (X : C) {Y : C} {f : Y ⟶ Y}
    (hf : f ≫ f = a • f + b • 𝟙 Y) : X ◁ f ≫ X ◁ f = a • X ◁ f + b • 𝟙 (X ⊗ Y) := by
  rw [← whiskerLeft_comp, hf, MonoidalPreadditive.whiskerLeft_add,
    MonoidalLinear.whiskerLeft_smul, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id]

/-- An endomorphism of `X ⊗ X` that satisfies a quadratic relation satisfies it on all
neighbouring factors of a tensor power. -/
theorem adjacent_quadratic {a b : k} {T : X ⊗ X ⟶ X ⊗ X} (hT : T ≫ T = a • T + b • 𝟙 (X ⊗ X)) :
    ∀ (n : ℕ) (i : Fin (n - 1)), adjacent T n i * adjacent T n i =
      a • adjacent T n i + algebraMap k (End (tensorPow X n)) b
  | 0, i => i.elim0
  | 1, i => i.elim0
  | n + 2, i => by
    rw [Algebra.algebraMap_eq_smul_one]
    induction i using Fin.cases with
    | zero =>
      change onFirst T (tensorPow X n) ≫ onFirst T (tensorPow X n) =
        a • onFirst T (tensorPow X n) + b • 𝟙 (X ⊗ X ⊗ tensorPow X n)
      simp only [onFirst, Category.assoc, Iso.hom_inv_id_assoc]
      rw [← comp_whiskerRight_assoc, hT, MonoidalPreadditive.add_whiskerRight,
        MonoidalLinear.smul_whiskerRight, MonoidalLinear.smul_whiskerRight, id_whiskerRight]
      simp
    | succ i =>
      have ih := adjacent_quadratic hT (n + 1) i
      rw [Algebra.algebraMap_eq_smul_one] at ih
      exact whiskerLeft_quadratic X ih

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- For an idempotent `a` the endomorphism `q - (1 + q) a` satisfies the quadratic relation of the
Hecke algebra. -/
theorem generator_quadratic (q : k) {a : X ⊗ X ⟶ X ⊗ X} (ha : a ≫ a = a) :
    (q • 𝟙 (X ⊗ X) - (1 + q) • a) ≫ (q • 𝟙 (X ⊗ X) - (1 + q) • a) =
      (q - 1) • (q • 𝟙 (X ⊗ X) - (1 + q) • a) + q • 𝟙 (X ⊗ X) := by
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id, ha]
  module

theorem onFirst_generator (q : k) (a : X ⊗ X ⟶ X ⊗ X) (Y : C) :
    onFirst (q • 𝟙 (X ⊗ X) - (1 + q) • a) Y = q • 𝟙 (X ⊗ X ⊗ Y) - (1 + q) • onFirst a Y := by
  rw [onFirst, sub_eq_add_neg, ← neg_smul, MonoidalPreadditive.add_whiskerRight,
    MonoidalLinear.smul_whiskerRight, MonoidalLinear.smul_whiskerRight, id_whiskerRight]
  simp only [onFirst, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Iso.inv_hom_id]
  module

theorem whiskerLeft_generator (q : k) (X : C) {Y : C} (f : Y ⟶ Y) :
    X ◁ (q • 𝟙 Y - (1 + q) • f) = q • 𝟙 (X ⊗ Y) - (1 + q) • X ◁ f := by
  rw [sub_eq_add_neg, ← neg_smul, MonoidalPreadditive.whiskerLeft_add,
    MonoidalLinear.whiskerLeft_smul, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, neg_smul,
    sub_eq_add_neg]

/-- The endomorphism `q - (1 + q) a` on two neighbouring factors. -/
theorem adjacent_generator (q : k) (a : X ⊗ X ⟶ X ⊗ X) : ∀ (n : ℕ) (i : Fin (n - 1)),
    adjacent (q • 𝟙 (X ⊗ X) - (1 + q) • a) n i =
      q • (1 : End (tensorPow X n)) - (1 + q) • adjacent a n i
  | 0, i => i.elim0
  | 1, i => i.elim0
  | n + 2, i => by
    induction i using Fin.cases with
    | zero => exact onFirst_generator q a _
    | succ i =>
      exact (congrArg (X ◁ ·) (adjacent_generator q a (n + 1) i)).trans
        (whiskerLeft_generator q X _)

/-- For an idempotent `a` that satisfies the relation of Kazhdan and Wenzl with
`γ (1 + q)² = q` the endomorphism `q - (1 + q) a` satisfies the braid relation. -/
theorem generator_braid {q γ : k} (hγ : γ * (1 + q) ^ 2 = q) {a : X ⊗ X ⟶ X ⊗ X}
    (ha : a ≫ a = a) (hrel : BraidRelation γ a) :
    onFirst (q • 𝟙 (X ⊗ X) - (1 + q) • a) X ≫ X ◁ (q • 𝟙 (X ⊗ X) - (1 + q) • a) ≫
        onFirst (q • 𝟙 (X ⊗ X) - (1 + q) • a) X =
      X ◁ (q • 𝟙 (X ⊗ X) - (1 + q) • a) ≫ onFirst (q • 𝟙 (X ⊗ X) - (1 + q) • a) X ≫
        X ◁ (q • 𝟙 (X ⊗ X) - (1 + q) • a) := by
  have h₁ : onFirst a X ≫ onFirst a X = onFirst a X := by
    simp only [onFirst, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, ha]
  have h₂ : X ◁ a ≫ X ◁ a = X ◁ a := by rw [← whiskerLeft_comp, ha]
  rw [onFirst_generator, whiskerLeft_generator]
  unfold BraidRelation at hrel
  generalize onFirst a X = A at *
  generalize X ◁ a = B at *
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id, h₁, h₂]
  linear_combination (norm := module) (-(1 + q) ^ 3) • hrel - ((1 + q) * hγ) • (A - B)

/-- Conversely, if `q - (1 + q) a` satisfies the braid relation for an idempotent `a` and
`q ≠ -1`, then `a` satisfies the relation of Kazhdan and Wenzl. -/
theorem relation_of_braid {k : Type w} [Field k] [Linear k C] [MonoidalLinear k C] {q γ : k}
    (hγ : γ * (1 + q) ^ 2 = q) (hq : 1 + q ≠ 0) {a : X ⊗ X ⟶ X ⊗ X} (ha : a ≫ a = a)
    (h : onFirst (q • 𝟙 (X ⊗ X) - (1 + q) • a) X ≫ X ◁ (q • 𝟙 (X ⊗ X) - (1 + q) • a) ≫
        onFirst (q • 𝟙 (X ⊗ X) - (1 + q) • a) X =
      X ◁ (q • 𝟙 (X ⊗ X) - (1 + q) • a) ≫ onFirst (q • 𝟙 (X ⊗ X) - (1 + q) • a) X ≫
        X ◁ (q • 𝟙 (X ⊗ X) - (1 + q) • a)) : BraidRelation γ a := by
  have h₁ : onFirst a X ≫ onFirst a X = onFirst a X := by
    simp only [onFirst, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, ha]
  have h₂ : X ◁ a ≫ X ◁ a = X ◁ a := by rw [← whiskerLeft_comp, ha]
  rw [onFirst_generator, whiskerLeft_generator] at h
  unfold BraidRelation
  generalize onFirst a X = A at *
  generalize X ◁ a = B at *
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id, h₁, h₂] at h
  refine sub_eq_zero.1 ((smul_eq_zero_iff_right (pow_ne_zero 3 hq)).1 ?_)
  linear_combination (norm := module) (-1 : k) • h - ((1 + q) * hγ) • (A - B)

end Linear

end Published3.KazhdanWenzl
