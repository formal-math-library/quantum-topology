/-
The number of coordinates of the chart of an ideal triangulation.
-/
import Canon.FockGoncharov.HigherTeichmuller.Chart
import Canon.Lemmas.FockGoncharov.PositiveTriples
import Canon.Lemmas.Surface.IdealTriangulationCount
import Canon.Lemmas.Surface.PuncturedType

/-!
# Counting coordinates

A triangle has `(m - 1) (m - 2) / 2` coordinates and an edge `m - 1`; on a surface of genus `g`
with `n` punctures they are `(m² - 1) (2 g - 2 + n)` in all.

## Main results

* `FockGoncharov.card_chartIndex`: the three counts.
-/

open Surface

namespace FockGoncharov

/-- **The numbers of coordinates.** -/
theorem card_chartIndex {M : Type*} [TopologicalSpace M] {g : ℕ} (m : ℕ)
    (hM : Surface.IsOfType M g 0 0) (P : Finset M) {F E : Type*}
    (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E) :
    Nat.card (ChartIndex Unit Empty m) = (m - 1) * (m - 2) / 2 ∧
      Nat.card (ChartIndex Empty Unit m) = m - 1 ∧
      Nat.card (ChartIndex F E m) = (m ^ 2 - 1) * (2 * g + P.card - 2) := by
  classical
  have := T.finite_faces
  have := T.finite_edges
  have := Fintype.ofFinite F
  have := Fintype.ofFinite E
  obtain ⟨-, h1, h2⟩ := T.card_data_of_isOfType (hM.compl_finset_of_closed P)
  have hI : (Finset.Ioo 0 m).card = m - 1 := by simp
  refine ⟨?_, ?_, ?_⟩
  · simp [Nat.card_eq_fintype_card, card_positiveTriples]
  · simp [Nat.card_eq_fintype_card]
  · simp only [Nat.card_sum, Nat.card_prod, Nat.card_eq_finsetCard, card_positiveTriples, hI]
    obtain ⟨c, hc⟩ : ∃ c, 2 * g + P.card - 2 = c := ⟨_, rfl⟩
    rw [hc, show Nat.card F = 2 * c by omega, show Nat.card E = 3 * c by omega]
    rcases Nat.lt_or_ge m 2 with hm | hm
    · interval_cases m <;> simp
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    have h4 : 2 ∣ (2 + k - 1) * (2 + k - 2) := by
      rw [show 2 + k - 1 = k + 1 by omega, show 2 + k - 2 = k by omega, mul_comm]
      exact (Nat.even_mul_succ_self k).two_dvd
    rw [mul_comm 2 c, mul_assoc, Nat.mul_div_cancel' h4, show 2 + k - 1 = k + 1 by omega,
      show 2 + k - 2 = k by omega, show (2 + k) ^ 2 - 1 = (k + 1) * (k + 3) by
        rw [Nat.sub_eq_of_eq_add]; ring]
    ring

end FockGoncharov
