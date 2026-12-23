import Canon.LanglandsStatement.RankOne.Poincare
import Canon.Lemmas.LanglandsTheory.RankOne.CyclicPicard.Example

/-!
# Generating line bundles on the point of the glued planes

## Main results

* `LanglandsTheory.RankOne.CyclicPicard.exists_generator_gluedPlanes`: one line bundle generates, and
  neither the structure sheaf nor its square does.
-/

open CategoryTheory Simplicial Opposite SSet MonoidalCategory InfinityCat InfinityCat.Operators
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsTheory.RankOne.CyclicPicard

/-- **A point with a generating line bundle that is not trivial.**  Its inverse is none of its
powers, its square exists, and neither the structure sheaf nor the square generates. -/
theorem exists_generator_gluedPlanes :
    ∃ L M : (QCoh (point GluedPlanes) : SSet.{1}) _⦋0⦌,
      IsGeneratingLineBundle (point GluedPlanes) L ∧ IsLineBundle (point GluedPlanes) M ∧
      (∀ n t, IsPowerOf (qcohProj (point GluedPlanes)) n L.1 t.1 →
        IsEmpty (hoObj M ≅ hoObj t)) ∧
      ¬ IsGeneratingLineBundle (point GluedPlanes) (structureSheaf (point GluedPlanes)) ∧
      ∃ t, IsPowerOf (qcohProj (point GluedPlanes)) 2 L.1 t.1 ∧
        ¬ IsGeneratingLineBundle (point GluedPlanes) t := by
  obtain ⟨g₀, hg₀⟩ := exists_generator_pic
  obtain ⟨g, hgen, hfree⟩ := exists_generator_zeroHomology GluedPlanes hg₀
  have hR := deg_groundSemifree_eq_bot GluedPlanes
  obtain ⟨L, hL, hLc⟩ := exists_lineBundle_hasClass GluedPlanes g
  obtain ⟨M, hM, hMc⟩ := exists_lineBundle_hasClass GluedPlanes g⁻¹
  -- a line bundle generates only if `g` is a power of its class or the inverse of one
  have key : ∀ {x : (QCoh (point GluedPlanes) : SSet.{1}) _⦋0⦌} (m : ℤ),
      HasClass (value x) (g ^ m) → IsGeneratingLineBundle (point GluedPlanes) x →
        m = 1 ∨ m = -1 := by
    intro x m hx hgenx
    obtain ⟨n, t, ht, h⟩ := hgenx.2 L hL
    have htc := hasClass_of_isPowerOf GluedPlanes ht hx
    rcases h with h | h
    · have e := ((hLc.nonempty_iso_iff hR htc).1 (nonempty_hoObj_iso_iff.1 h))
      have := hfree (1 - m * n) (by rw [zpow_sub, zpow_one, zpow_mul, zpow_natCast, ← e,
        mul_inv_cancel])
      exact Int.eq_one_or_neg_one_of_mul_eq_one (by omega : m * (n : ℤ) = 1)
    · have e := (hasUnitTensor_iff_mul_eq_one GluedPlanes hLc htc).1 h
      have := hfree (1 + m * n) (by rw [zpow_add, zpow_one, zpow_mul, zpow_natCast, e])
      exact Int.eq_one_or_neg_one_of_mul_eq_one (by rw [mul_neg]; omega : m * -(n : ℤ) = 1)
  refine ⟨L, M, isGeneratingLineBundle_of_hasClass GluedPlanes hgen hL hLc, hM,
    fun n t ht => ?_, fun h => ?_, ?_⟩
  · refine ⟨fun i => ?_⟩
    have e := (hMc.nonempty_iso_iff hR (hasClass_of_isPowerOf GluedPlanes ht hLc)).1
      (nonempty_hoObj_iso_iff.1 ⟨i⟩)
    have := hfree (n + 1) (by rw [zpow_add_one, zpow_natCast, ← e, inv_mul_cancel])
    omega
  · have := key 0 (by rw [zpow_zero]; exact hasClass_structureSheaf GluedPlanes) h
    omega
  · obtain ⟨t, ht⟩ := exists_isPowerOf L 2
    refine ⟨t, ht, fun h => ?_⟩
    have := key 2 (by exact_mod_cast hasClass_of_isPowerOf GluedPlanes ht hLc) h
    omega

end LanglandsTheory.RankOne.CyclicPicard

end
