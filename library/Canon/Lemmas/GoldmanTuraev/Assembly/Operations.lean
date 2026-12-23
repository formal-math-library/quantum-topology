/-
Homomorphic expansions and tuples with a Duflo function.
-/
import Canon.GoldmanTuraev.Homomorphic
import Canon.Lemmas.GoldmanTuraev.Assembly.ExpansionOperations

/-!
# Homomorphic expansions and Duflo functions

A special expansion is homomorphic exactly when it is fitted by a tuple with a Duflo function.

## Main results

* `GoldmanTuraev.IsHomomorphicExpansion.exists_hasDufloFunction`
* `GoldmanTuraev.IsSpecialExpansion.isHomomorphic`
-/

noncomputable section

set_option maxSynthPendingDepth 3

namespace GoldmanTuraev

open KV GradedCompletion

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {P : PlanarSurface n} {γ : Fin n → P.Pi}
  {θ : P.Pi →* Ass K (Fin n)}

/-- **A homomorphic expansion is fitted by a tuple with a Duflo function.** -/
theorem IsHomomorphicExpansion.exists_hasDufloFunction (h : IsHomomorphicExpansion γ θ) :
    ∃ u : Fin n → Ass K (Fin n), (∀ i, u i ∈ lie K (Fin n)) ∧
      (∀ i, tanExp (-u) (Ass.gen i) = log (θ (γ i))) ∧ HasDufloFunction u := by
  obtain ⟨hθ, f, hf, hC⟩ := h
  obtain ⟨c, hF, -⟩ := exists_hasFormulas K hθ.2.2.2.1
  obtain ⟨u, hu, hfit, hD⟩ := hF.exists_hasLeftDufloFunction hθ hf hC.pairCoeff_cobracket
  exact ⟨u, hu, hfit,
    (hasDufloFunction_iff hu (tanExp_sum_eq_bchList_of_fits hθ hfit)).2 hD⟩

/-- **A fitting tuple with a Duflo function makes the expansion homomorphic.** -/
theorem IsSpecialExpansion.isHomomorphic (hθ : IsSpecialExpansion γ θ)
    {u : Fin n → Ass K (Fin n)} (hu : ∀ i, u i ∈ lie K (Fin n))
    (hfit : ∀ i, tanExp (-u) (Ass.gen i) = log (θ (γ i))) (hD : HasDufloFunction u) :
    IsHomomorphicExpansion γ θ := by
  obtain ⟨f, hf⟩ := exists_isInducedMap P.classOf_surjective θ
  exact ⟨hθ, f, hf, hθ.carriesFramed_divCobracket hf hu hfit hD⟩

end GoldmanTuraev

end
