/-
Two lines turning about each other.
-/
import Canon.Lemmas.Jacobi.Strands.Collision.Merge
import Canon.Lemmas.Jacobi.Strands.Symmetry.Plane
import Canon.Lemmas.Jacobi.Strands.Symmetry.QuarterTurn

/-!
# Two lines

Exchanging the two lines is a translation after a half rotation, so every holonomy of two lines is
symmetric.  The quarter turns that follow each other have one holonomy.

## Main results

* `Jacobi.Strands.holonomy_rotate`
* `Jacobi.Strands.strandPull_swap_holonomyTerm`
* `Jacobi.Strands.holonomy_quarterTurn_next`
-/

open Real

noncomputable section

namespace Jacobi.Strands

/-- Rotations keep the holonomy. -/
theorem holonomy_rotate {n : ℕ} (θ : ℝ) (p v : Feet n) (a b : ℝ) :
    holonomy (fun i => planeMap θ 1 (p i)) (fun i => planeMap θ 1 (v i)) a b =
      holonomy p v a b := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_holonomy, component_holonomy, holonomyTerm_planeMap (Or.inl rfl), one_pow, one_smul]

/-- **The holonomy of two lines does not tell which is which.** -/
theorem strandPull_swap_holonomyTerm (p v : Feet 2) (d : ℕ) (a b : ℝ) :
    strandPull ℝ (fun x => some (Equiv.swap (0 : Fin 2) 1 x)) (holonomyTerm p v d a b) =
      holonomyTerm p v d a b := by
  rw [strandPull_holonomyTerm_comp]
  have hm : IsAffineMove (fun i => planeMap π 1 ((p ∘ Equiv.swap (0 : Fin 2) 1) i))
      (fun i => planeMap π 1 ((v ∘ Equiv.swap (0 : Fin 2) 1) i)) p v 1 1 0
      (fun j => p 0 j + p 1 j) (fun j => v 0 j + v 1 j) := by
    constructor <;> try exact one_pos
    all_goals intro i j; fin_cases i <;> fin_cases j <;> simp [planeMap]
  have e := congrArg (GradedCompletion.component _ d)
    ((holonomy_rotate π (p ∘ Equiv.swap (0 : Fin 2) 1) (v ∘ Equiv.swap (0 : Fin 2) 1) a b).symm.trans
      (by simpa using hm.holonomy_eq a b))
  rwa [component_holonomy, component_holonomy] at e

/-- The quarter turn that follows has the same holonomy. -/
theorem holonomy_quarterTurn_next :
    holonomy ![0, ![0, 1]] ![0, ![-1, -1]] 0 1 = holonomy quarterFeet quarterMotion 0 1 := by
  rw [← holonomy_rotate (π / 2) quarterFeet quarterMotion 0 1]
  congr 1 <;> funext i j <;> fin_cases i <;> fin_cases j <;>
    simp [planeMap, quarterFeet, quarterMotion]

end Jacobi.Strands

end
