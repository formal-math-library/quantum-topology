/-
The lower central series of a free group, read off the Magnus expansion over the complex numbers.
-/
import Canon.Lemmas.GroupTheory.CommutatorValues
import Canon.Lemmas.GroupTheory.MagnusCast

/-!
# The lower central series and the complex Magnus expansion

The Magnus expansion over the complex numbers has integral coefficients, so an element of a free
group for which it begins in a high degree lies deep in the lower central series.

## Main result

* `Checks.StringLinkMeridians.mem_lowerCentralSeries_of_magnus`.
-/

open GradedCompletion FreeAlgebra

namespace Checks.StringLinkMeridians

/-- An element of a free group whose Magnus expansion over the complex numbers is `1` up to the
degree `k` lies in the term of index `k` of the lower central series. -/
theorem mem_lowerCentralSeries_of_magnus {X : Type*} {k : ℕ} {w : FreeGroup X}
    (h : (FreeGroup.magnus ℂ X w : GradedCompletion (gradedPart ℂ X)) - 1 ∈
      degreeGE (gradedPart ℂ X) (k + 1)) :
    w ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k := by
  classical
  induction k with
  | zero => exact Subgroup.mem_top w
  | succ k ih =>
    have hw := ih (degreeGE_antitone _ (Nat.le_succ _) h)
    obtain ⟨l, hl⟩ := FreeGroup.exists_leadsIn_of_mem_lowerCentralSeries (R := ℤ) k hw
    have hZ : (FreeGroup.magnus ℤ X w : GradedCompletion (gradedPart ℤ X)) - 1 ∈
        degreeGE (gradedPart ℤ X) (k + 2) := by
      refine mem_degreeGE_iff.2 fun v hv => ?_
      have h' := mem_degreeGE_iff.1 h v hv
      rw [map_sub, wordCoeffL_one, FreeGroup.wordCoeffL_magnus_intCast] at h'
      rw [map_sub, wordCoeffL_one]
      exact_mod_cast h'
    refine (FreeGroup.mem_succ_iff_of_leadsIn hw hl).2
      (FreeLieAlgebra.eq_of_toFreeAlgebra_eq_of_charZero hl.2.1 (Submodule.zero_mem _) ?_)
    rw [map_zero, hl.2.2]
    exact mem_degreeGE.1 hZ (k + 1) (Nat.lt_succ_self _)

end Checks.StringLinkMeridians
