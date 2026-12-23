/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Reps
import Canon.Lemmas.StateSum.Graded.MovesOn

/-!
# The identities of the moves for the representatives of a graded category

For flat degrees on five vertices with values in a finite set, the label model of the
representatives over this set satisfies the identities of the two elementary moves with the
weights of the representatives on the inner edges
(`HQFT.StateSum.Reps.isTwoThreeOn`, `HQFT.StateSum.Reps.isOneFourOn`).
-/

open CategoryTheory MonoidalCategory TensorCat

universe w w' v₁ u₁

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] [DecidableEq G] {C : Type u₁}
  [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C} (R : Reps k γ) {F : Finset G} {N : ℕ}
  (hN : ∀ a b c : R.FinLabel F, R.rank (R.incl F a) (R.incl F b) (R.incl F c) ≤ N)
  {de : Fin 5 → Fin 5 → R.FinLabel F → k} {H : Fin 5 → Fin 5 → G}

open _root_.StateSum.Graded in
/-- The identity of the two-to-three move for representatives and flat degrees. -/
theorem Reps.isTwoThreeOn (hflat : ∀ i j l, i < j → j < l → H i l = H j l * H i j)
    (h13 : H 1 3 ∈ F) (hold : ∀ i j a, i < j → de i j a ≠ 0 → (R.incl F a).1 = H i j)
    (hnew : ∀ a, de 1 3 a = if (R.incl F a).1 = H 1 3 then R.weight (R.incl F a) else 0) :
    _root_.StateSum.IsTwoThreeOn de (R.model hN).gp :=
  _root_.StateSum.Graded.isTwoThreeOn (isLabelFamily_label R.isRepresentative F) _ _ _ hflat
    (covers_label R.isRepresentative F h13) hold fun a => by
      rw [hnew, ← R.model_d hN]
      rfl

open _root_.StateSum.Graded in
/-- The identity of the one-to-four move for representatives and flat degrees; the factor is the
dimension of the neutral component. -/
theorem Reps.isOneFourOn (hγ : γ.IsGFusion k)
    (hflat : ∀ i j l, i < j → j < l → H i l = H j l * H i j)
    (hF : ∀ i j, i < j → H i j ∈ F) (h1 : (1 : G) ∈ F)
    (hold : ∀ i j a, i < j → de i j a ≠ 0 → (R.incl F a).1 = H i j)
    (hnew : ∀ i j a, i < j → i = 1 ∨ j = 1 →
      de i j a = if (R.incl F a).1 = H i j then R.weight (R.incl F a) else 0) :
    _root_.StateSum.IsOneFourOn de (R.model hN).gp (R.model hN).gn
      (PivotalCategoryB.categoryDim k (R.S 1)) := by
  rw [← sum_fibre_label_sq hγ R.S h1]
  exact _root_.StateSum.Graded.isOneFourOn (isLabelFamily_label R.isRepresentative F) _ _ _ hγ
    hflat (covers_label R.isRepresentative F (hF 0 1 (by decide)))
    (covers_label R.isRepresentative F h1)
    (fun j hj => covers_label R.isRepresentative F (hF 1 j hj)) hold fun i j a hij h => by
      rw [hnew i j a hij h, ← R.model_d hN]
      rfl

end HQFT.StateSum
