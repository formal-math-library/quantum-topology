/-
Lemmas of `CarriedIsotopy`, with lighter imports.
-/
import Canon.FloerAnalysis.Moves

/-!
# Carried isotopies

The lemmas of `FloerTheory.BorderedMoves.CarriedIsotopy` that the proofs of the Floer groups use.

## Main results

* `FloerTheory.BorderedMoves.isSmoothHandleslide_reindex'`
-/

open scoped Manifold ContDiff Topology

open Set Filter Metric Function HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.BorderedMoves

variable {k : ℕ}

/-- A handleslide depends on the circles through their points and in no numbering. -/
theorem isSmoothHandleslide_reindex' {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {avoid : Set X} {n m n' m' : ℕ} {γ : Fin n → Circle → X} {γ' : Fin m → Circle → X}
    {δ : Fin n' → Circle → X} {δ' : Fin m' → Circle → X} (h : IsSmoothHandleslide avoid γ γ')
    (π : Fin n' ≃ Fin n) (ρ : Fin m ≃ Fin m') (hγ : ∀ i, range (δ i) = range (γ (π i)))
    (hγ' : ∀ i, range (δ' (ρ i)) = range (γ' i)) : IsSmoothHandleslide avoid δ δ' := by
  obtain ⟨σ, i, j, hij, hl, U, P, hU, hsub, hinj, hP, hdiff, havoid, hdis, hbd⟩ := h
  refine ⟨π.trans (σ.trans ρ), π.symm i, π.symm j, π.symm.injective.ne hij, fun l hlj => ?_,
    U, P, hU, hsub, hinj, hP, hdiff, havoid, fun l hli hlj => ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.trans_apply, hγ', hγ, hl]
    exact fun hc => hlj (by rw [← hc, π.symm_apply_apply])
  · rw [hγ]
    exact hdis _ (fun hc => hli (by rw [← hc, π.symm_apply_apply]))
      (fun hc => hlj (by rw [← hc, π.symm_apply_apply]))
  · simp only [hγ, hγ', Equiv.trans_apply, Equiv.apply_symm_apply]
    exact hbd

end FloerTheory.BorderedMoves

end
