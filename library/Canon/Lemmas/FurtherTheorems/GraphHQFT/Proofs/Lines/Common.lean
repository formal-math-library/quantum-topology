/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.OrientationPreserving
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Lines.Symm
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Cancel

/-!
# Two refinements without new coupons

## Main results

* `FurtherTheorems.GraphHQFT.UprightBordism.Refinement.exists_of_surjective`: of two refinements of a
  coloured graph without new coupons, one refines the other.
-/

open Set Function CategoryTheory TensorCat
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

namespace UprightBordism.Refinement

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {M N : LabelledSurface S φ}
  {P P' P₁ : UprightBordism M N}

/-- **Of two refinements without new coupons, one refines the other.** -/
theorem exists_of_surjective (F : P'.Refinement P) (hF : Surjective F.refines.coupon)
    (hP : P'.graph.IsTied) (F₁ : P₁.Refinement P) (hF₁ : Surjective F₁.refines.coupon) :
    ∃ R : P₁.Refinement P', Surjective R.refines.coupon := by
  obtain ⟨R, hR, -⟩ := exists_cancel F₁ F (F.toDiffeomorph.symm.trans F₁.toDiffeomorph)
    (F₁.isPreserving.comp (F.isPreserving.symm (by simp) _)
      (F₁.toDiffeomorph.mdifferentiable (by simp)) (F.toDiffeomorph.symm.mdifferentiable (by simp)))
    (fun v => congrArg F₁.toDiffeomorph (F.toDiffeomorph.symm_apply_apply v))
    (F₁.refines.comp (F.refines.symm hF hP))
  have key : ∀ {j} (F₂ : P₁.graph.Refinement P.graph j), j = F₁.toDiffeomorph →
      Surjective F₂.coupon := by
    rintro _ F₂ rfl
    rwa [Subsingleton.elim F₂ F₁.refines]
  refine ⟨R, Surjective.of_comp (key (R.refines.comp F.refines) (funext fun v => ?_))⟩
  rw [hR]
  exact congrArg F₁.toDiffeomorph (F.toDiffeomorph.symm_apply_apply v)

end UprightBordism.Refinement

end FurtherTheorems.GraphHQFT

end
