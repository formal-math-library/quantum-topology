/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.DualReps

/-!
# Duality of representatives is symmetric

## Main definitions

* `HQFT.StateSum.Reps.Dual.symm`: the duality in the other order.
-/

open CategoryTheory MonoidalCategory TensorCat
open _root_.StateSum (TraceDual sphericalTrace)

universe w w' v u

noncomputable section

namespace HQFT.StateSum.Reps.Dual

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R R' : Reps k γ} (D : R.Dual R')

/-- Corresponding labels are dual, in the other order. -/
def dualOf {a' : R'.Label} {a : R.Label} (h : D.label a' = a) :
    TraceDual (sphericalTrace k) (R'.obj a') (R.obj a) :=
  h ▸ (D.dual a').symm

/-- **Duality of representatives is symmetric.** -/
def symm : R'.Dual R where
  label := D.label.symm
  label_fst j := by
    obtain ⟨j, rfl⟩ := D.label.surjective j
    rw [Equiv.symm_apply_apply, D.label_fst, inv_inv]
  dual j := D.dualOf (D.label.apply_symm_apply j)
  B_eq a b c i := by
    have key : ∀ {a' b' c' : R'.Label} {a b c : R.Label} (ha : D.label a' = a) (hb : D.label b' = b)
        (hc : D.label c' = c), R'.B a' b' c' i =
          (D.dualOf hc).unbendR ((D.dualOf hb).bendL ((D.dualOf ha).unbendR (R.B' c b a i))) := by
      rintro a' b' c' _ _ _ rfl rfl rfl
      refine (TraceDual.unbendR_symm_bendR (D.dual c').symm _).symm.trans
        (congrArg (D.dual c').symm.unbendR ?_)
      refine (TraceDual.bendL_symm_unbendL (D.dual b').symm _).symm.trans
        (congrArg (D.dual b').symm.bendL ?_)
      exact (TraceDual.unbendR_symm_bendR (D.dual a').symm _).symm.trans
        (congrArg (D.dual a').symm.unbendR (D.B'_eq c' b' a' i).symm)
    exact key _ _ _
  B'_eq a b c i := by
    have key : ∀ {a' b' c' : R'.Label} {a b c : R.Label} (ha : D.label a' = a) (hb : D.label b' = b)
        (hc : D.label c' = c), R'.B' a' b' c' i =
          (D.dualOf hc).bendR ((D.dualOf hb).unbendL ((D.dualOf ha).bendR (R.B c b a i))) := by
      rintro a' b' c' _ _ _ rfl rfl rfl
      refine (TraceDual.bendR_symm_unbendR (D.dual c').symm _).symm.trans
        (congrArg (D.dual c').symm.bendR ?_)
      refine (TraceDual.unbendL_symm_bendL (D.dual b').symm _).symm.trans
        (congrArg (D.dual b').symm.unbendL ?_)
      exact (TraceDual.bendR_symm_unbendR (D.dual a').symm _).symm.trans
        (congrArg (D.dual a').symm.bendR (D.B_eq c' b' a' i).symm)
    exact key _ _ _

end HQFT.StateSum.Reps.Dual

end
