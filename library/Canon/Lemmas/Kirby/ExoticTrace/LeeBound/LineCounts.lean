/-
The dimensions near the lowest lines of the cables of the kinked codes.
-/
import Canon.Lemmas.Kirby.ExoticTrace.LeeBound.KinkedCircle

/-!
# Counts near the lowest lines

The cables with `2r + 1` copies of the kinked mirror code of `J(2, -3)` and of the kinked circle
have, above their lowest lines `a = -2r - 3` and `a = -2r - 1`, nothing in the degree `a + 1` and
less than `2 * C(2r+1, r)` dimensions in all.  These are the dimensions that the injectivity of
the dots two above the lines needs.  A single copy has a class two above its line, as Lee's
generators need two dimensions.

## Main results

* `Kirby.ExoticTrace.finrank_homology_cable_kinkedMirror_above`: the kinked mirror code.
* `Kirby.ExoticTrace.finrank_homology_cable_kinkCode_above`: the kinked circle.
* `Kirby.ExoticTrace.finrank_homology_cable_kinkedMirror_single_ne_zero`,
  `Kirby.ExoticTrace.finrank_homology_cable_kinkCode_single_ne_zero`: single copies.
-/

open Diagram Diagram.PD Metric Module KhovanovB
open scoped Manifold

noncomputable section

namespace Kirby.ExoticTrace

/-- **Above the line of the kinked mirror code.** -/
theorem finrank_homology_cable_kinkedMirror_above {o : (kinkedMirror 6).1.Orientation}
    (hw : (kinkedMirror 6).1.writhe o = 1) (r : ℕ)
    (oδ : ((kinkedMirror 6).1.cable fun _ => 2 * r + 1).Orientation)
    (hneg : ((Finset.univ.filter fun c =>
        ((kinkedMirror 6).1.cable fun _ => 2 * r + 1).sign oδ c = -1).card : ℤ) =
      (2 * r + 1) ^ 2 * (Finset.univ.filter fun c => (kinkedMirror 6).1.sign o c = -1).card +
        2 * (kinkedMirror 6).1.writhe o * r * (r + 1)) :
    finrank ℚ (homology ℚ ((kinkedMirror 6).1.cable fun _ => 2 * r + 1) oδ 0
      (-2 * (r : ℤ) - 3 + 1)) = 0 ∧
    ∀ M : ℤ, ∑ j ∈ Finset.Icc (-2 * (r : ℤ) - 3 + 1) M,
        finrank ℚ (homology ℚ ((kinkedMirror 6).1.cable fun _ => 2 * r + 1) oδ 0 j) <
      2 * Nat.choose (2 * r + 1) r := by
  have hle := finrank_homology_cable_kinkedMirror_le hw r oδ hneg
  refine ⟨Nat.le_zero.1 ((hle _).trans (le_of_eq ?_)), fun M => lt_of_le_of_lt
    (Finset.sum_le_sum fun j _ => hle j)
    (PlatWord.sum_count_degrees_lt r _ _ (fun a b h => by simpa using h) fun j hj => ?_)⟩
  · convert PlatWord.count_degrees_gap r using 2
    ring
  · have := (Finset.mem_Icc.1 hj).1
    omega

/-- **Above the line of the kinked circle.** -/
theorem finrank_homology_cable_kinkCode_above {o : (Example.kinkCode true).Orientation}
    (hw : (Example.kinkCode true).writhe o = 1) (r : ℕ)
    (od : ((Example.kinkCode true).cable fun _ => 2 * r + 1).Orientation)
    (hneg : ((Finset.univ.filter fun c =>
        ((Example.kinkCode true).cable fun _ => 2 * r + 1).sign od c = -1).card : ℤ) =
      (2 * r + 1) ^ 2 * (Finset.univ.filter fun c => (Example.kinkCode true).sign o c = -1).card +
        2 * (Example.kinkCode true).writhe o * r * (r + 1)) :
    finrank ℚ (homology ℚ ((Example.kinkCode true).cable fun _ => 2 * r + 1) od 0
      (-2 * (r : ℤ) - 1 + 1)) = 0 ∧
    ∀ M : ℤ, ∑ j ∈ Finset.Icc (-2 * (r : ℤ) - 1 + 1) M,
        finrank ℚ (homology ℚ ((Example.kinkCode true).cable fun _ => 2 * r + 1) od 0 j) <
      2 * Nat.choose (2 * r + 1) r := by
  have hle := finrank_homology_cable_kinkCode_le r hw hneg
  refine ⟨Nat.le_zero.1 ((hle _).trans (le_of_eq ?_)), fun M => lt_of_le_of_lt
    (Finset.sum_le_sum fun j _ => hle j)
    (PlatWord.sum_count_degrees_lt r _ _ (fun a b h => by simpa using h) fun j hj => ?_)⟩
  · convert PlatWord.count_degrees_gap r using 2
    ring
  · have := (Finset.mem_Icc.1 hj).1
    omega

/-- **A single copy of the kinked mirror code** has a class two above its line. -/
theorem finrank_homology_cable_kinkedMirror_single_ne_zero
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)
    {o : (kinkedMirror 6).1.Orientation}
    (hP : (kinkedMirror 6).1.IsDiagramOfSphere o K.sphereMirror)
    (hT : (T.corePair 0).sphereLinkingNumber 0 1 = -1) (hw : (kinkedMirror 6).1.writhe o = 1)
    (od : ((kinkedMirror 6).1.cable fun _ => 2 * 0 + 1).Orientation)
    (hneg : ((Finset.univ.filter fun c =>
        ((kinkedMirror 6).1.cable fun _ => 2 * 0 + 1).sign od c = -1).card : ℤ) =
      (2 * ((0 : ℕ) : ℤ) + 1) ^ 2 *
          (Finset.univ.filter fun c => (kinkedMirror 6).1.sign o c = -1).card +
        2 * (kinkedMirror 6).1.writhe o * ((0 : ℕ) : ℤ) * (((0 : ℕ) : ℤ) + 1)) :
    finrank ℚ (homology ℚ ((kinkedMirror 6).1.cable fun _ => 2 * 0 + 1) od 0 (-1)) ≠ 0 := by
  intro h
  obtain ⟨a, M, hsum⟩ := two_mul_choose_le_sum_finrank_homology_cable T hP
    (by rw [hw, hT, neg_neg]) 0 od hneg
  rw [← Finset.sum_erase _ (a := (-1 : ℤ)) h] at hsum
  have h2 := hsum.trans ((Finset.sum_le_sum fun j _ =>
    finrank_homology_cable_kinkedMirror_le hw 0 od hneg j).trans
    (PlatWord.sum_count_le _ _ (fun a b h => by simpa using h) _ (fun k => k ≠ 13) fun j hj => by
      have := Finset.ne_of_mem_erase hj
      omega))
  simp [PlatWord.degrees, Multiset.filter_singleton] at h2

/-- **A single copy of the kinked circle** has a class two above its line. -/
theorem finrank_homology_cable_kinkCode_single_ne_zero
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)
    {o : (Example.kinkCode true).Orientation}
    (hP : (Example.kinkCode true).IsDiagramOfSphere o K.sphereMirror)
    (hT : (T.corePair 0).sphereLinkingNumber 0 1 = -1) (hw : (Example.kinkCode true).writhe o = 1)
    (od : ((Example.kinkCode true).cable fun _ => 2 * 0 + 1).Orientation)
    (hneg : ((Finset.univ.filter fun c =>
        ((Example.kinkCode true).cable fun _ => 2 * 0 + 1).sign od c = -1).card : ℤ) =
      (2 * ((0 : ℕ) : ℤ) + 1) ^ 2 *
          (Finset.univ.filter fun c => (Example.kinkCode true).sign o c = -1).card +
        2 * (Example.kinkCode true).writhe o * ((0 : ℕ) : ℤ) * (((0 : ℕ) : ℤ) + 1)) :
    finrank ℚ (homology ℚ ((Example.kinkCode true).cable fun _ => 2 * 0 + 1) od 0 1) ≠ 0 := by
  intro h
  obtain ⟨a, M, hsum⟩ := two_mul_choose_le_sum_finrank_homology_cable T hP
    (by rw [hw, hT, neg_neg]) 0 od hneg
  rw [← Finset.sum_erase _ (a := (1 : ℤ)) h] at hsum
  have h2 := hsum.trans ((Finset.sum_le_sum fun j _ =>
    finrank_homology_cable_kinkCode_le 0 hw hneg j).trans
    (PlatWord.sum_count_le _ _ (fun a b h => by simpa using h) _ (fun k => k ≠ 13) fun j hj => by
      have := Finset.ne_of_mem_erase hj
      omega))
  simp [PlatWord.degrees, Multiset.filter_singleton] at h2

end Kirby.ExoticTrace

end
