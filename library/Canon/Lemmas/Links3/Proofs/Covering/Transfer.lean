import Canon.Lemmas.CassonGordon.CyclicCoverBound.LiftSum
import Canon.Published3.Covering.Transfer

/-!
# The transfer of an infinite cyclic covering

The proofs on the covering of an open subset `U` of a space `X` sum the values of a cochain at the
lifts of a simplex that meet a subset `K` of the covering. This is the official transfer of the map
to `X`, at the cochain cut off to the simplices that meet `K`.

## Main results

* `Published3.Links.liftSum_eq`: the sums are official transfers.
* `Published3.Links.liftSum_eq_cochainTransfer`: no cut is needed for cochains that vanish off `K`.
-/

open AlgebraicTopology CassonGordon

namespace Published3.Links

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] [AddAction ℤ E] {U : Set X}
  {p : E → ↥U} (hp : IsAddQuotientCoveringMap p ℤ) {n : ℕ} (K : Set E)

open Classical in
/-- **The transfer.** The sum over the lifts that meet `K` is the official transfer of the cochain
that is cut off to the simplices that meet `K`. -/
theorem liftSum_eq (φ : singularCochain E ℚ n) :
    liftSum hp K φ = cochainTransfer (coverProj hp) (A := ℚ) fun τ =>
      if ∃ t, SingularSimplex.toMap τ t ∈ K then φ τ else 0 := by
  funext σ
  rw [liftSum, cochainTransfer, finsum_mem_def, finsum_mem_def]
  refine finsum_congr fun τ => ?_
  simp only [Set.indicator_apply, ← ite_and]
  exact if_congr Iff.rfl rfl rfl

/-- For a cochain that vanishes off `K` the sum over the lifts that meet `K` is its official
transfer. -/
theorem liftSum_eq_cochainTransfer {φ : singularCochain E ℚ n} (hφ : IsVanishingOn φ Kᶜ) :
    liftSum hp K φ = cochainTransfer (coverProj hp) φ := by
  rw [liftSum_eq]
  refine congrArg _ (funext fun τ => ?_)
  split_ifs with h
  · rfl
  · exact (hφ τ fun t ht => h ⟨t, ht⟩).symm

end Published3.Links
