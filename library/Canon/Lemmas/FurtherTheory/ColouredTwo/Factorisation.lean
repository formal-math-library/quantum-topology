/-
The unreduced coloured homology of the trefoil as a multiple of that of the unknot.
-/
import Canon.Lemmas.FoamCategories.KRSS.BlockInvariance
import Canon.Lemmas.FoamCategories.KRSS.TrefoilTwo

/-!
# Unreduced homology is reduced homology times the unknot

In the colour two and in Hochschild degree zero, the triply graded homology of the cable of
`σ ^ 3` with the symmetrizer is the sum of four copies of that of the symmetrizer alone, the
unknot, moved to the four tridegrees of the classes of the reduced homology: dividing by the
unknot gives the reduced value.

## Main results

* `FurtherTheory.finrank_HHH_unknotTwo`: the unknot in the colour two.
* `FurtherTheory.finrank_HHH_trefoilTwo_eq_sum_unknot`: the trefoil as a multiple of the unknot.
-/

noncomputable section

namespace FurtherTheory

open Soergel Soergel.BimoduleComplex Soergel.Symmetrizer KnotsQuivers

/-- Two families of symmetrizers give triply graded homologies of the same ranks. -/
theorem finrank_HHH_colouredComplex_congr {S S' : (l : ℕ) → BimoduleComplex ℚ l}
    (hS : IsSymmetrizerFamily S) (hS' : IsSymmetrizerFamily S') {r n : ℕ} (hr : 1 ≤ r)
    (hn : 1 ≤ n) (w : List (Fin (n - 1) × Bool)) (a j b : ℤ) :
    Module.finrank ℚ (HHH (colouredComplex S r w) a j b) =
      Module.finrank ℚ (HHH (colouredComplex S' r w) a j b) := by
  obtain ⟨e⟩ := (HtpyEquiv.refl (rouquierEH ℚ (n * r) (cableWord r w))).tensor
    ((FoamCat.htpyEquiv_of_isSymmetrizerFamily hS hS' r hr).extendTo
      (Nat.le_mul_of_pos_left r hn))
  exact (HtpyEquiv.sim ⟨e⟩ a j b).some.finrank_eq

/-- The unknot in the colour two has in Hochschild degree zero one class in each of the internal
degrees `-2, 0, 2, …` of the homological degree `2`. -/
theorem finrank_HHH_unknotTwo {S : (l : ℕ) → BimoduleComplex ℚ l} (hS : IsSymmetrizerFamily S)
    (a b : ℤ) :
    Module.finrank ℚ (HHH (colouredComplex S 2 ([] : List (Fin (1 - 1) × Bool))) a 0 b) =
      KFamily.symmetrizerRank 2 a b := by
  obtain ⟨fam, hfam, -⟩ := FoamCat.exists_kFamily_isSymmetrizerFamily ℚ
  rw [finrank_HHH_colouredComplex_congr hS hfam one_le_two le_rfl]
  obtain ⟨e⟩ := FoamCat.nonempty_linearEquiv_HHH_colouredComplex fam
    ([] : List (Fin (1 - 1) × Bool)) [] (r := 2) (by decide) (N := 2) (by norm_num)
    (e₀ := 0) (by simp [wordExp, word]) a 0 b
  rw [← e.finrank_eq, add_zero, sub_zero]
  exact (fam.isEvenFree_hmComplex_self 1).2.2 a b

/-- In the colour two the trefoil has in Hochschild degree zero four times the homology of the
unknot, moved from its class `(-2, 2)` to the classes `(-14, 14)`, `(-6, 8)`, `(-8, 10)` and
`(-2, 6)` of the reduced homology. -/
theorem finrank_HHH_trefoilTwo_eq_sum_unknot {S : (l : ℕ) → BimoduleComplex ℚ l}
    (hS : IsSymmetrizerFamily S) (a b : ℤ) :
    Module.finrank ℚ (HHH (colouredComplex S 2
        (List.replicate 3 ((0 : Fin (2 - 1)), true))) a 0 b) =
      ∑ x ∈ ({(-14, 14), (-6, 8), (-8, 10), (-2, 6)} : Finset (ℤ × ℤ)),
        Module.finrank ℚ (HHH (colouredComplex S 2 ([] : List (Fin (1 - 1) × Bool)))
          (a - (x.1 + 2)) 0 (b - (x.2 - 2))) := by
  obtain ⟨fam, hfam, -⟩ := FoamCat.exists_kFamily_isSymmetrizerFamily ℚ
  rw [finrank_HHH_colouredComplex_congr hS hfam one_le_two one_le_two,
    (FoamCat.finrank_HHH_trefoilTwo fam a b).2]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [finrank_HHH_unknotTwo hS, KFamily.symmetrizerRank, Int.even_iff]
  split_ifs <;> omega

end FurtherTheory

end
