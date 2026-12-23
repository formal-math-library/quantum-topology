/-
The lowest line of the Khovanov homology of the cables of the kinked circle.
-/
import Canon.Lemmas.Khovanov.CableBound.KinkedCircleDrawing
import Canon.Lemmas.Khovanov.CableBound.KinkedMirrorLine
import Canon.Lemmas.Khovanov.CableBound.TopDegrees

/-!
# The cables of the kinked circle in degree zero

The word calculus bounds the rational Khovanov homology of the cable of the kinked circle with
`2r + 1` copies in homological degree `0` by `2 * C(2r+1, r)` quantum degrees, and Lee's generators
need all of them.  So the lowest of them, `-2r - 1`, occurs exactly once.

## Main results

* `Kirby.ExoticTrace.finrank_homology_cable_kinkCode_le`: the bound in one degree.
* `Kirby.ExoticTrace.finrank_homology_cable_kinkCode`: nothing below `-2r - 1` and a line there.
* `Kirby.ExoticTrace.finrank_homology_cable_kinkCode_second_le`: one step above.
-/

open Metric Diagram Module KhovanovB
open scoped Manifold

noncomputable section

namespace Kirby.ExoticTrace

variable {o : (Example.kinkCode true).Orientation} (r : ℕ)
  {od : ((Example.kinkCode true).cable fun _ => 2 * r + 1).Orientation}

/-- One quantum degree of the cable has at most as many dimensions as the bounding degrees
have there. -/
theorem finrank_homology_cable_kinkCode_le (hw : (Example.kinkCode true).writhe o = 1)
    (hneg : ((Finset.univ.filter fun c =>
        ((Example.kinkCode true).cable fun _ => 2 * r + 1).sign od c = -1).card : ℤ) =
      (2 * r + 1) ^ 2 * (Finset.univ.filter fun c => (Example.kinkCode true).sign o c = -1).card +
        2 * (Example.kinkCode true).writhe o * r * (r + 1))
    (j : ℤ) :
    finrank ℚ (KhovanovB.homology ℚ ((Example.kinkCode true).cable fun _ => 2 * r + 1) od 0 j) ≤
      (PlatWord.degrees r (2 * r)).count (2 * j + (36 * r + 11)) := by
  have h0 : ((Finset.univ.filter fun c => (Example.kinkCode true).sign o c = -1).card : ℤ) = 0 := by
    have h := writhe_eq_numCrossings_sub _ o
    have h1 : (Example.kinkCode true).numCrossings = 1 := rfl
    rw [hw] at h
    omega
  have hw₁ : ((Example.kinkCode true).cable fun _ => 2 * r + 1).writhe od = 1 := by
    rw [writhe_eq_numCrossings_sub, hneg, hw, h0, (Example.kinkCode true).numCrossings_cable_const,
      show (Example.kinkCode true).numCrossings = 1 from rfl]
    push_cast
    ring
  refine le_trans (PermCube.finrank_homology_le_rank_ofPoints
    (CableDrawing.circleSides.points _) (CableDrawing.circleSides.loops_cable _) od 0 j) ?_
  refine le_trans (le_of_eq ?_)
    (PlatWord.rank_circleWord_le r (CableDrawing.draws_circleWord (by omega)) j)
  rw [hw₁]
  norm_num

/-- **One step above the line.**  At most as many dimensions as copies. -/
theorem finrank_homology_cable_kinkCode_second_le (hw : (Example.kinkCode true).writhe o = 1)
    (hneg : ((Finset.univ.filter fun c =>
        ((Example.kinkCode true).cable fun _ => 2 * r + 1).sign od c = -1).card : ℤ) =
      (2 * r + 1) ^ 2 * (Finset.univ.filter fun c => (Example.kinkCode true).sign o c = -1).card +
        2 * (Example.kinkCode true).writhe o * r * (r + 1)) :
    finrank ℚ (KhovanovB.homology ℚ ((Example.kinkCode true).cable fun _ => 2 * r + 1) od 0
      (1 - 2 * (r : ℤ))) ≤ 2 * r + 1 := by
  refine (finrank_homology_cable_kinkCode_le r hw hneg _).trans
    (le_trans (le_of_eq ?_) (PlatWord.count_degrees_second r (2 * r) le_rfl))
  congr 1
  push_cast
  ring

/-- **The lowest line of the cables of the kinked circle.**  Let the code with one positive curl
be a diagram of the mirror image of a knot with a tube of linking number minus one.  Its cable
with `2r + 1` copies, oriented with the negative crossings of `r` reversed copies, has in
homological degree `0` nothing below the quantum degree `-2r - 1` and one dimension there. -/
theorem finrank_homology_cable_kinkCode
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)
    {o : (Example.kinkCode true).Orientation}
    (hP : (Example.kinkCode true).IsDiagramOfSphere o K.sphereMirror)
    (hw : (Example.kinkCode true).writhe o = 1)
    (hT : (T.corePair 0).sphereLinkingNumber 0 1 = -1) (r : ℕ)
    (od : ((Example.kinkCode true).cable fun _ => 2 * r + 1).Orientation)
    (hneg : ((Finset.univ.filter fun c =>
        ((Example.kinkCode true).cable fun _ => 2 * r + 1).sign od c = -1).card : ℤ) =
      (2 * r + 1) ^ 2 * (Finset.univ.filter fun c => (Example.kinkCode true).sign o c = -1).card +
        2 * (Example.kinkCode true).writhe o * r * (r + 1)) :
    (∀ j : ℤ, j < -2 * (r : ℤ) - 1 → finrank ℚ (KhovanovB.homology ℚ
        ((Example.kinkCode true).cable fun _ => 2 * r + 1) od 0 j) = 0) ∧
      finrank ℚ (KhovanovB.homology ℚ ((Example.kinkCode true).cable fun _ => 2 * r + 1) od 0
        (-2 * (r : ℤ) - 1)) = 1 := by
  classical
  have hle := finrank_homology_cable_kinkCode_le r hw hneg
  refine ⟨fun j hj => ?_, le_antisymm ((hle _).trans ?_) ?_⟩
  · refine Nat.le_zero.1 ((hle j).trans ?_)
    rw [PlatWord.count_degrees_eq_zero le_rfl (by push_cast; omega)]
  · refine le_trans (le_of_eq (congrArg (fun k => (PlatWord.degrees r (2 * r)).count k) ?_))
      (PlatWord.count_degrees_least r (2 * r) le_rfl)
    push_cast
    ring
  by_contra h1
  obtain ⟨a, M, hsum⟩ := two_mul_choose_le_sum_finrank_homology_cable T hP
    (by rw [hw, hT, neg_neg]) r od hneg
  rw [← Finset.sum_erase _ (a := -2 * (r : ℤ) - 1) (by omega)] at hsum
  refine absurd ((hsum.trans (Finset.sum_le_sum fun j _ => hle j)).trans_lt
    (PlatWord.sum_count_degrees_lt r _ _ (fun a b h => by simpa using h) fun j hj => ?_))
    (lt_irrefl _)
  have := Finset.ne_of_mem_erase hj
  omega

end Kirby.ExoticTrace

end
