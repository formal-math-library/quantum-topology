/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Center.Mate
import Canon.Lemmas.StateSum.SphericalHypotheses
import Canon.Lemmas.StateSum.SphericalTraceDual
import Canon.Lemmas.TensorCat.NegligibleQuotient

/-!
# Mates of the vectors of a row

The vectors and covectors of a row of triangles are composed of those of the single triangles. So
are their mates, in the opposite order.

## Main results

* `FurtherTheorems.GraphHQFT.consCovector_eq`, `FurtherTheorems.GraphHQFT.vectorCons_eq`: one more
  triangle.
* `FurtherTheorems.GraphHQFT.scalarTraceForm_rightMate`: a morphism and its mate have the same trace.
-/

open CategoryTheory MonoidalCategory CenterInduction Pivotal

universe w v u

namespace FurtherTheorems.GraphHQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Nil

variable {t t' v v' : C} [ExactPairing t t'] [ExactPairing v v']

theorem rightMate_nilVector (f : v ⟶ t) : rightMate v v' (𝟙_ C ⊗ t) (t' ⊗ 𝟙_ C) (f ≫ (λ_ t).inv) =
    (ρ_ t').hom ≫ rightMate v v' t t' f := by
  rw [rightMate_comp (Y' := t'), rightMate_leftUnitor_inv]

theorem rightMate_nilCovector (f : t ⟶ v) :
    rightMate (𝟙_ C ⊗ t) (t' ⊗ 𝟙_ C) v v' ((λ_ t).hom ≫ f) =
      rightMate t t' v v' f ≫ (ρ_ t').inv := by
  rw [rightMate_comp (Y' := t'), rightMate_leftUnitor_hom]

end Nil

section Cons

variable {t t' s s' v v' A₀ A₀' A A' W₀ W₀' W W' S : C} [ExactPairing t t'] [ExactPairing s s']
  [ExactPairing v v'] [ExactPairing A₀ A₀'] [ExactPairing A A'] [ExactPairing W₀ W₀']
  [ExactPairing W W']

theorem consCovector_eq {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] {a : A₀ ⟶ A} {m : W₀ ⟶ W} {i : t' ⊗ W₀' ⟶ S} {c : S ⟶ s'}
    {z : s' ⊗ A₀' ⟶ v'} {x : v ⟶ A ⊗ s} {r : s ⟶ W ⊗ t} {d e : k}
    (h : t' ◁ rightMate W₀ W₀' W W' m ≫ i ≫ c = e • rightMate s s' (W ⊗ t) (t' ⊗ W') r)
    (h' : s' ◁ rightMate A₀ A₀' A A' a ≫ z = d • rightMate v v' (A ⊗ s) (s' ⊗ A') x) :
    t' ◁ rightMate (A₀ ⊗ W₀) (W₀' ⊗ A₀') (A ⊗ W) (W' ⊗ A') (a ⊗ₘ m) ≫
        ((α_ t' W₀' A₀').inv ≫ i ▷ A₀') ≫ c ▷ A₀' ≫ z =
      (d * e) • rightMate v v' ((A ⊗ W) ⊗ t) (t' ⊗ W' ⊗ A') (x ≫ A ◁ r ≫ (α_ A W t).inv) := by
  have h₁ : rightMate (A₀ ⊗ W₀) (W₀' ⊗ A₀') (A ⊗ W) (W' ⊗ A') (a ⊗ₘ m) =
      rightMate W₀ W₀' W W' m ▷ A' ≫ W₀' ◁ rightMate A₀ A₀' A A' a := by
    rw [MonoidalCategory.tensorHom_def, rightMate_comp (Y' := W₀' ⊗ A'), rightMate_whiskerRight,
      rightMate_whiskerLeft]
  have h₂ : rightMate v v' ((A ⊗ W) ⊗ t) (t' ⊗ W' ⊗ A') (x ≫ A ◁ r ≫ (α_ A W t).inv) =
      (α_ t' W' A').inv ≫ rightMate s s' (W ⊗ t) (t' ⊗ W') r ▷ A' ≫
        rightMate v v' (A ⊗ s) (s' ⊗ A') x := by
    rw [rightMate_comp (Y' := s' ⊗ A'), rightMate_comp (Y' := (t' ⊗ W') ⊗ A'),
      rightMate_whiskerLeft, rightMate_associator_inv, Category.assoc]
  have h₃ : t' ◁ (rightMate W₀ W₀' W W' m ▷ A' ≫ W₀' ◁ rightMate A₀ A₀' A A' a) ≫
      ((α_ t' W₀' A₀').inv ≫ i ▷ A₀') ≫ c ▷ A₀' ≫ z =
      (α_ t' W' A').inv ≫ (t' ◁ rightMate W₀ W₀' W W' m ≫ i ≫ c) ▷ A' ≫
        s' ◁ rightMate A₀ A₀' A A' a ≫ z := by
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, comp_whiskerRight,
      whisker_assoc, Iso.inv_hom_id_assoc, associator_inv_naturality_right_assoc,
      ← whisker_exchange_assoc]
  rw [h₁, h₂, h₃, h, h', MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    Linear.comp_smul, Linear.comp_smul, smul_smul, mul_comm]

theorem vectorCons_eq {a : A ⟶ A₀} {m : W ⟶ W₀} {i : S ⟶ t' ⊗ W₀'} {c : s' ⟶ S}
    {z : v' ⟶ s' ⊗ A₀'} {x : A ⊗ s ⟶ v} {r : W ⊗ t ⟶ s}
    (h : c ≫ i ≫ t' ◁ rightMate W W' W₀ W₀' m = rightMate (W ⊗ t) (t' ⊗ W') s s' r)
    (h' : z ≫ s' ◁ rightMate A A' A₀ A₀' a = rightMate (A ⊗ s) (s' ⊗ A') v v' x) :
    (z ≫ c ▷ A₀') ≫ (i ▷ A₀' ≫ (α_ t' W₀' A₀').hom) ≫
        t' ◁ rightMate (A ⊗ W) (W' ⊗ A') (A₀ ⊗ W₀) (W₀' ⊗ A₀') (a ⊗ₘ m) =
      rightMate ((A ⊗ W) ⊗ t) (t' ⊗ W' ⊗ A') v v' ((α_ A W t).hom ≫ A ◁ r ≫ x) := by
  have h₁ : rightMate (A ⊗ W) (W' ⊗ A') (A₀ ⊗ W₀) (W₀' ⊗ A₀') (a ⊗ₘ m) =
      W₀' ◁ rightMate A A' A₀ A₀' a ≫ rightMate W W' W₀ W₀' m ▷ A' := by
    rw [MonoidalCategory.tensorHom_def', rightMate_comp (Y' := W₀' ⊗ A'), rightMate_whiskerRight,
      rightMate_whiskerLeft]
  have h₂ : rightMate ((A ⊗ W) ⊗ t) (t' ⊗ W' ⊗ A') v v' ((α_ A W t).hom ≫ A ◁ r ≫ x) =
      rightMate (A ⊗ s) (s' ⊗ A') v v' x ≫ rightMate (W ⊗ t) (t' ⊗ W') s s' r ▷ A' ≫
        (α_ t' W' A').hom := by
    rw [rightMate_comp (Y' := (t' ⊗ W') ⊗ A'), rightMate_comp (Y' := s' ⊗ A'),
      rightMate_whiskerLeft, rightMate_associator_hom, Category.assoc]
  rw [h₁, h₂, ← h, ← h']
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, comp_whiskerRight,
    whisker_assoc, whisker_exchange_assoc]
  simp

end Cons

/-- A morphism and its mate have the same trace. -/
theorem scalarTraceForm_rightMate (k : Type w) [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
    [IsAdditiveSpherical k C] {X X' : C} [ExactPairing X X'] (f : X ⟶ X) :
    StateSum.scalarTraceForm k X' (rightMate X X' X X' f) = StateSum.scalarTraceForm k X f := by
  have h : rightMate X X' X X' f =
      rightMate X (Xᘁ : C) X X' (𝟙 X) ≫ (fᘁ) ≫ rightMate X X' X (Xᘁ : C) (𝟙 X) := by
    have h₁ : rightMate X X' X X' f = rightMate X X' X X' (𝟙 X ≫ f ≫ 𝟙 X) := by simp
    rw [h₁, rightMate_comp (Y' := (Xᘁ : C)), rightMate_comp (Y' := (Xᘁ : C)), Category.assoc]
    rfl
  have h₂ : rightMate X X' X (Xᘁ : C) (𝟙 X) ≫ rightMate X (Xᘁ : C) X X' (𝟙 X) = 𝟙 _ := by
    rw [← rightMate_comp, Category.comp_id, rightMate_id]
  rw [h, StateSum.scalarTraceForm_comp_comm, Category.assoc, h₂, Category.comp_id]
  refine StateSum.scalarTraceForm_congr k ?_
  rw [IsSpherical.leftTrace_eq_rightTrace (fᘁ),
    ← PivotalCategoryB.leftTrace_eq_rightTrace_rightAdjointMate]

end FurtherTheorems.GraphHQFT
