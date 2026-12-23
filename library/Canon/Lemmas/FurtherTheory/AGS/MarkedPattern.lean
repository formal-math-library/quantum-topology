import Canon.AGS.Monodromy
import Canon.Lemmas.AGS.CiliumOrder

/-!
# The loops of a graph with marked points

In the gluing pattern of `g` handles and `m` marked points the two loops of a handle are linked and
all other pairs of loops are unlinked, the earlier first.

## Main results

* `FurtherTheory.AGS.foot_graphPattern`: the feet.
* `FurtherTheory.AGS.crossing_graphPattern`: the crossings.
-/

open CategoryTheory MonoidalCategory GluingPattern
open _root_.AGS

namespace FurtherTheory.AGS

/-- The feet of the loops of `g` handles and `m` marked points: the handles have those of the
punctured tori, and the two feet of the loop around a marked point are neighbours. -/
theorem foot_graphPattern (g : ℕ) : ∀ (m : ℕ) (i : Fin (2 * g + m)),
    ((graphPattern g m).foot (.inl i) : ℕ) =
        (if i.val < 2 * g then 4 * (i.val / 2) + i.val % 2 else 2 * i.val) ∧
      ((graphPattern g m).foot (.inr i) : ℕ) =
        if i.val < 2 * g then 4 * (i.val / 2) + i.val % 2 + 2 else 2 * i.val + 1
  | 0, i => by
    have h : i.val < 2 * g := i.isLt
    rw [if_pos h, if_pos h]
    exact foot_rep_puncturedTorus g i
  | m + 1, i => by
    have ih := foot_graphPattern g m
    revert i
    change ∀ i : Fin (2 * g + m + 1), _
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa [graphPattern, GluingPattern.sum, GluingPattern.foot, Equiv.sumSumSumComm] using ih i
    · fin_cases i
      simp [graphPattern, GluingPattern.sum, GluingPattern.foot, Equiv.sumSumSumComm,
        GluingPattern.annulus, finSumFinEquiv]

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- An earlier loop and a later one cross by the linked crossing in one handle and by the braiding
otherwise. -/
theorem crossing_graphPattern {F : C} (L N : F ⊗ F ≅ F ⊗ F) {g m i j : ℕ} (hij : i < j)
    (hj : j < 2 * g + m) :
    (graphPattern g m).crossing L N i j =
      if i / 2 = j / 2 ∧ j < 2 * g then L.hom else (β_ F F).hom := by
  have hi := foot_graphPattern g m ⟨i, by omega⟩
  have hj' := foot_graphPattern g m ⟨j, hj⟩
  simp only at hi hj'
  simp only [GluingPattern.crossing, Fin.lt_def]
  rw [dif_pos ⟨by omega, hj⟩]
  simp only [hi.1, hi.2, hj'.1, hj'.2]
  split_ifs <;> first | rfl | omega

end FurtherTheory.AGS
