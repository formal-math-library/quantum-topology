/-
The Lie algebra of tangential derivations: degrees, values of Lie series, and the simplicial maps.
-/
import Canon.Lemmas.Links2.Proofs.KashiwaraVergne.Derivation
import Canon.Published2.KashiwaraVergne.TangentialDerivations

/-!
# The Lie algebra of tangential derivations

The proofs filter the tangential derivations by degree, `Canon.TangentialDerivation.filtration`,
evaluate Lie series at them, `Canon.TangentialDerivation.lieEval`, and bundle the simplicial and
coproduct maps as homomorphisms of Lie algebras, `Canon.TangentialDerivation.pullbackHom`.  The
isomorphism of the spaces of tangential derivations takes these to the official notions.

## Main results

* `Published2.Links.KashiwaraVergne.mem_tderDegreeGE_iff`: the degree filtrations agree.
* `Published2.Links.KashiwaraVergne.tderEquiv_lieEval`: the values of Lie series agree.
* `Published2.Links.KashiwaraVergne.tderEquiv_pullbackHom`: the simplicial and coproduct maps agree.
-/

noncomputable section

namespace Published2.Links.KashiwaraVergne

open Published2.KashiwaraVergne

variable {K : Type*} [Field K] {m n : ℕ}

/-- For every partial map of strands and every tangential derivation, the homomorphism of Lie
algebras of the proofs is the official map of tuples. -/
theorem tderEquiv_pullbackHom (f : Fin m → Option (Fin n)) (u : Canon.TangentialDerivation K n) :
    (tderEquiv (Canon.TangentialDerivation.pullbackHom f u) : Fin m → KV.Ass K (Fin m)) =
      KV.ins f (tderEquiv u : Fin n → KV.Ass K (Fin n)) :=
  tderEquiv_pullback f u

/-- **The degree filtrations agree.**  A tangential derivation starts in degree `k` in the sense of
the proofs exactly when it does so officially. -/
theorem mem_tderDegreeGE_iff {k : ℕ} {u : Canon.TangentialDerivation K n} :
    tderEquiv u ∈ tderDegreeGE K n k ↔ u ∈ Canon.TangentialDerivation.filtration k :=
  KV.mem_tupleDegGE_iff.trans (forall_congr' fun _ => seriesEquiv_mem_degreeGE_iff)

/-- **The values of Lie series agree.**  For every Lie series and every family of tangential
derivations, the value of the series at the family is the same for the proofs and officially. -/
theorem tderEquiv_lieEval [CharZero K] {Y : Type*} [Fintype Y]
    (U : Y → Canon.TangentialDerivation K n) {φ : Canon.FreeSeries K Y}
    (hφ : φ ∈ Canon.FreeSeries.lieSeries K Y) :
    tderEquiv (Canon.TangentialDerivation.lieEval U φ) =
      evalLie ⟨seriesEquiv K Y φ, seriesEquiv_mem_lie_iff.2 hφ⟩ fun y => tderEquiv (U y) := by
  have hU (y : Y) : (tderEquiv (U y) : Fin n → KV.Ass K (Fin n)) ∈ KV.tupleDegGE K n 1 :=
    mem_tderDegreeGE_iff.2 (Canon.TangentialDerivation.mem_filtration_one (U y))
  refine Subtype.ext (KV.tupleDer_injOn_tder (Subtype.mem _) (Subtype.mem _) ?_)
  rw [← conj_toEnd, Canon.TangentialDerivation.toEnd_lieEval U hφ,
    conj_evalOperators fun y => (U y).raisesDegree_toEnd]
  simp only [conj_toEnd]
  exact (KV.tupleDer_lieEval (seriesEquiv_mem_lie_iff.2 hφ) hU).symm

end Published2.Links.KashiwaraVergne
