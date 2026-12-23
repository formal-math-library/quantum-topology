import Canon.Lemmas.Links2.Proofs.KashiwaraVergne.CyclicWords

/-!
# The series under the divergence

The divergence of a tangential derivation `u` with tuple `(a₁, …, aₙ)` is the class of the series
`∑ xₖ (∂ₖ aₖ)`.  The series of the proofs is the one in the official divergence.

## Main results

* `Published2.Links.KashiwaraVergne.seriesEquiv_divergenceSeries`: the series of the proofs is the
  official sum.
* `Published2.Links.KashiwaraVergne.mk_seriesEquiv_divergenceSeries`: its class is the official
  divergence.
-/

noncomputable section

namespace Published2.Links.KashiwaraVergne

variable {K : Type*} [Field K] {n : ℕ}

/-- The series of the proofs is the sum of the products `xₖ (∂ₖ aₖ)`, with the official partial
derivatives. -/
theorem seriesEquiv_divergenceSeries (u : Canon.TangentialDerivation K n) :
    seriesEquiv K (Fin n) u.divergenceSeries =
      ∑ k, KV.Ass.gen k * KV.Ass.partialDeriv k ((tderEquiv u : Fin n → KV.Ass K (Fin n)) k) := by
  rw [Canon.TangentialDerivation.divergenceSeries, map_sum]
  simp only [map_mul, seriesEquiv_var, seriesEquiv_rightDeriv]
  rfl

/-- The official divergence is the class of the series of the proofs. -/
theorem mk_seriesEquiv_divergenceSeries (u : Canon.TangentialDerivation K n) :
    KV.tr.mk (seriesEquiv K (Fin n) u.divergenceSeries) =
      KV.div (tderEquiv u : Fin n → KV.Ass K (Fin n)) :=
  trEquiv_divergence u

end Published2.Links.KashiwaraVergne
