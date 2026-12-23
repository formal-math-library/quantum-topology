import Canon.Lemmas.GopakumarVafa.BarnesAsymptotic
import Canon.Lemmas.GopakumarVafa.ThreeSphere

/-!
# The Barnes part of the genus expansion
-/

namespace GopakumarVafa

open Finset Asymptotics

/-- The rest of `log G (N + 1)` has an expansion in `N ^ (2 - 2 g)`, with coefficient `-3/4` at
genus `0`, an unspecified constant at genus `1`, and `B_{2g} / (2g (2g - 2))` above. -/
theorem exists_hasEvenExpansion_barnesRest :
    ∃ c : ℕ → ℝ, c 0 = -(3 / 4) ∧ (∀ g, 2 ≤ g → c g = barnesCoeff g) ∧
      HasEvenExpansion barnesRest c := by
  obtain ⟨C, hC⟩ := exists_isBigO_sum_sub_mul_log
  refine ⟨fun g => if g = 0 then -(3 / 4) else if g = 1 then C else barnesCoeff g, by simp,
    fun g hg => by simp [show g ≠ 0 by omega, show g ≠ 1 by omega],
    .of_eventually 1 fun G hG => (hC G).congr_left fun N => ?_⟩
  have hs : ∑ g ∈ range (G + 1), (if g = 0 then -(3 / 4) else if g = 1 then C else barnesCoeff g) *
      (N : ℝ) ^ (2 - 2 * (g : ℤ)) =
      -(3 / 4) * (N : ℝ) ^ 2 + C + ∑ g ∈ Icc 2 G, barnesCoeff g / (N : ℝ) ^ (2 * g - 2) := by
    induction G, hG using Nat.le_induction with
    | base => simp [sum_range_succ]
    | succ G hG ih =>
      have e : barnesCoeff (G + 1) / (N : ℝ) ^ (2 * (G + 1) - 2) =
          barnesCoeff (G + 1) * (N : ℝ) ^ (2 - 2 * ((G + 1 : ℕ) : ℤ)) := by
        rw [show 2 - 2 * ((G + 1 : ℕ) : ℤ) = -((2 * (G + 1) - 2 : ℕ) : ℤ) by omega, zpow_neg,
          zpow_natCast, div_eq_mul_inv]
      rw [sum_range_succ _ (G + 1), ih, sum_Icc_succ_top (by omega : 2 ≤ G + 1), e]
      simp [show G ≠ 0 by omega]
      ring
  rw [hs, barnesSeries, barnesRest]
  ring

end GopakumarVafa
