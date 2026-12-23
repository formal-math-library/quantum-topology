/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.DualReps
import Canon.Lemmas.StateSum.TriangleMate

/-!
# The pairings of dual representatives

## Main definitions

* `HQFT.StateSum.Reps.Dual.pairingOf`: the pairing of the objects of dual labels.

## Main results

* `HQFT.StateSum.Reps.Dual.mate_B`, `HQFT.StateSum.Reps.Dual.mate_B'`: the mates of the vectors and
  covectors of a triangle are those of the triangle read backwards.
-/

open CategoryTheory MonoidalCategory TensorCat Pivotal

universe w w' v u

noncomputable section

namespace HQFT.StateSum.Reps.Dual

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R R' : Reps k γ} (D : R.Dual R')

/-- The pairing of dual representatives. -/
@[instance_reducible]
def pairingOf {j' : R'.Label} {j : R.Label} (h : D.label j' = j) :
    ExactPairing (R'.obj j') (R.obj j) :=
  h ▸ (D.dual j').symm.exactPairing

variable {a' b' c' : R'.Label} {a b c : R.Label} (ha : D.label a' = a) (hb : D.label b' = b)
  (hc : D.label c' = c) (i : ℕ)

theorem mate_B' : letI := D.pairingOf ha; letI := D.pairingOf hb; letI := D.pairingOf hc
    rightMate (R'.obj c' ⊗ R'.obj a') (R.obj a ⊗ R.obj c) (R'.obj b') (R.obj b) (R'.B' c' b' a' i) =
      R.B a b c i := by
  subst ha hb hc
  exact ((D.dual b').rightMate_eq_unbendR (D.dual a') (D.dual c') _).trans (D.B_eq a' b' c' i).symm

theorem mate_B : letI := D.pairingOf ha; letI := D.pairingOf hb; letI := D.pairingOf hc
    rightMate (R'.obj b') (R.obj b) (R'.obj c' ⊗ R'.obj a') (R.obj a ⊗ R.obj c) (R'.B c' b' a' i) =
      R.B' a b c i := by
  subst ha hb hc
  refine ((D.dual b').rightMate_eq_bendL (D.dual a') (D.dual c') _).trans
    (Eq.trans ?_ (D.B'_eq a' b' c' i).symm)
  have h := (R.isDualPair (D.label a') (D.label b') (D.label c')).2
  refine (h _).symm.trans ((Finset.sum_congr rfl fun j _ => congrArg (· • _) ?_).trans (h _))
  exact (_root_.StateSum.EdgeObjects.tr_comp_transpose
    (fun _ _ f g => _root_.StateSum.sphericalTrace_comp_comm k f g) _ _ _ _ _).symm

end HQFT.StateSum.Reps.Dual

end
