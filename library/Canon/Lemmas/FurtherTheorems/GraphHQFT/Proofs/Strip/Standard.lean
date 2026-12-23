/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Entry

/-!
# The standard assumptions on a state sum of coloured cobordisms

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.IsTied`: every coupon has an arc.
* `FurtherTheory.GraphHQFT.IsStandard`: the category is fusion, and the bases are the chosen ones.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT.StateSum

universe w w' v u

namespace FurtherTheory.GraphHQFT

/-- Every coupon of a ribbon graph has an arc. -/
def RibbonGraph.IsTied {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) : Prop :=
  ∀ c, ∃ top, Γ.legs c top ≠ []

/-- The standard assumptions. -/
structure IsStandard {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
    [RightRigidCategory γ.GCentre] [PivotalCategoryB γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}
    (hS : IsGCentreConstruction γ S) (R : Reps k γ) : Prop where
  isGFusion : γ.IsGFusion k
  categoryDim_ne_zero : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0
  isPivotalFunctor : IsPivotalFunctor (Grading.GCentre.forget γ)
  isPivotal_action : ∀ g, IsPivotalFunctor (S.action.F g)
  B_eq : ∀ a b c n, R.B a b c n = vec k _ _ n
  B'_eq : ∀ a b c n, R.B' a b c n = covec k _ _ n

end FurtherTheory.GraphHQFT
