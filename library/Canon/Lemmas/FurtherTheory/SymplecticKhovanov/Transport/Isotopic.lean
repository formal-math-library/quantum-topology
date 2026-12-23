import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Relation
import Canon.SymplecticKhovanov.Invariant.Data

/-!
# Maps isotopic to monodromies

## Main results

* `SymplecticKhovanov.IsMonodromy.of_isotopic`
-/

open EmbeddedKahler Set

namespace SymplecticKhovanov

/-- A map that is isotopic to a monodromy is a monodromy. -/
theorem IsMonodromy.of_isotopic {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {F : ℝ → Set E} {Φ Φ' : E → E} (hΦ : IsMonodromy F Φ) (hF : IsClosed (F 0))
    (hΦΦ' : AreHamiltonianIsotopicMaps (F 0) Φ Φ') : IsMonodromy F Φ' := by
  have := hΦΦ'.1.isSymplecticSubmanifold.finiteDimensional
  have := FiniteDimensional.proper ℂ E
  refine ⟨hΦ.1, hΦΦ'.2.1, fun R => ?_⟩
  obtain ⟨c, σ, U, H, Ψ, hc, hU, hΨ, hUΨ⟩ := hΦ.2.2 R
  obtain ⟨H', Ψ', hΨ', hΦ'⟩ := hΦΦ'.2.2 (F 0 ∩ Metric.closedBall 0 R) inter_subset_left
    ((isCompact_closedBall _ _).inter_left hF)
  obtain ⟨H'', Θ, hΘ, h1⟩ := hΨ.exists_concat hΨ'
  exact ⟨c, σ, U, H'', Θ, hc, hU, hΘ, fun y hy => by rw [h1, hUΨ y hy, hΦ' y hy]⟩

end SymplecticKhovanov
