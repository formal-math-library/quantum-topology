/-
The Khovanov homology of the cables of the kinked mirror diagram.
-/
import Canon.Lemmas.Khovanov.CableBound.Bound
import Canon.Lemmas.Khovanov.CableBound.CableDrawing

/-!
# The homology of the cables of the kinked mirror diagram

The cable with `2r + 1` copies, oriented with the negative crossings of `r` reversed copies, has
writhe one, so its rational Khovanov homology in homological degree zero is bounded by the rank
of the cube drawn by the cable word in the degree `-1`.

## Main results

* `Kirby.ExoticTrace.finrank_homology_cable_kinkedMirror_le`: the bound in one degree.
* `Kirby.ExoticTrace.sum_finrank_homology_cable_kinkedMirror_lt`: the bound.
-/

open Diagram Module KhovanovB KhovanovB.CableDrawing

namespace Kirby.ExoticTrace

theorem writhe_eq_numCrossings_sub (D : PD) (o : D.Orientation) :
    D.writhe o =
      D.numCrossings - 2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) := by
  have hsign : ∀ c, D.sign o c = 1 - 2 * (if D.sign o c = -1 then (1 : ℤ) else 0) := fun c => by
    unfold PD.sign
    split <;> simp
  rw [← Finset.sum_boole, PD.writhe, Finset.sum_congr rfl fun c _ => hsign c,
    Finset.sum_sub_distrib, Finset.mul_sum]
  simp

/-- One quantum degree of the cable has at most as many dimensions as the bounding degrees
have there. -/
theorem finrank_homology_cable_kinkedMirror_le {o : (kinkedMirror 6).1.Orientation}
    (hw : (kinkedMirror 6).1.writhe o = 1) (r : ℕ)
    (oδ : ((kinkedMirror 6).1.cable fun _ => 2 * r + 1).Orientation)
    (hneg : ((Finset.univ.filter fun c =>
        ((kinkedMirror 6).1.cable fun _ => 2 * r + 1).sign oδ c = -1).card : ℤ) =
      (2 * r + 1) ^ 2 * (Finset.univ.filter fun c => (kinkedMirror 6).1.sign o c = -1).card +
        2 * (kinkedMirror 6).1.writhe o * r * (r + 1))
    (j : ℤ) :
    finrank ℚ (KhovanovB.homology ℚ ((kinkedMirror 6).1.cable fun _ => 2 * r + 1) oδ 0 j) ≤
      (PlatWord.degrees r (2 * r)).count (2 * j + (36 * r + 15)) := by
  have h5 : ((Finset.univ.filter fun c => (kinkedMirror 6).1.sign o c = -1).card : ℤ) = 5 := by
    have h := writhe_eq_numCrossings_sub _ o
    have h11 : (kinkedMirror 6).1.numCrossings = 11 := numCrossings_code₀
    rw [hw] at h
    omega
  have hw₁ : (code₀.cable fun _ => 2 * r + 1).writhe oδ = 1 := by
    rw [writhe_eq_numCrossings_sub, hneg, hw, h5, code₀.numCrossings_cable_const,
      numCrossings_code₀]
    push_cast
    ring
  refine le_trans ?_ (PlatWord.rank_cableWord_le r (draws_cableWord (n := 2 * r + 1) (by omega)) j)
  refine (PermCube.finrank_homology_le_rank_ofPoints (mirrorSides.points _)
    (mirrorSides.loops_cable _) oδ 0 j).trans
    (le_of_eq ?_)
  rw [hw₁]
  norm_num

/-- **The bound for the cables.**  The cable with `2r + 1` copies of the kinked mirror code with
six curls, oriented with the negative crossings of `r` reversed copies, has less than
`2 * C(2r+1, r)` dimensions of rational Khovanov homology in homological degree `0` and quantum
degrees at least `-1 - 2r`. -/
theorem sum_finrank_homology_cable_kinkedMirror_lt {o : (kinkedMirror 6).1.Orientation}
    (hw : (kinkedMirror 6).1.writhe o = 1) (r : ℕ)
    (oδ : ((kinkedMirror 6).1.cable fun _ => 2 * r + 1).Orientation)
    (hneg : ((Finset.univ.filter fun c =>
        ((kinkedMirror 6).1.cable fun _ => 2 * r + 1).sign oδ c = -1).card : ℤ) =
      (2 * r + 1) ^ 2 * (Finset.univ.filter fun c => (kinkedMirror 6).1.sign o c = -1).card +
        2 * (kinkedMirror 6).1.writhe o * r * (r + 1))
    (M : ℤ) :
    ∑ j ∈ Finset.Icc (-1 - 2 * (r : ℤ)) M,
        finrank ℚ (KhovanovB.homology ℚ ((kinkedMirror 6).1.cable fun _ => 2 * r + 1) oδ 0 j) <
      2 * Nat.choose (2 * r + 1) r := by
  refine lt_of_le_of_lt (Finset.sum_le_sum fun j _ =>
      finrank_homology_cable_kinkedMirror_le hw r oδ hneg j)
    (PlatWord.sum_count_degrees_lt r _ _ (fun a b h => by simpa using h) fun j hj => ?_)
  have := (Finset.mem_Icc.1 hj).1
  omega

end Kirby.ExoticTrace
