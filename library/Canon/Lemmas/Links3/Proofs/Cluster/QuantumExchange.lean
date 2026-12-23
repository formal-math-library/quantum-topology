import Canon.Lemmas.Links3.Proofs.Cluster.QuantumSeed
import Canon.Lemmas.Links3.Proofs.Cluster.ToricExchange
import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumSeed.Reindex
import Canon.Published.Cluster.Relabelling

/-!
# Exchanges of quantum seeds

The exchange of a quantum seed at an exchangeable index is the same in the two presentations, and
so are the new variable, the change of the exponents, the form and the frame of the mutation.
-/

open Matrix Published3.Links.QuantumSeed

namespace Published3.Links.QuantumExchange

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} (S : Canon.QuantumSeed v F ex) (i : ex)

/-- The exchange of a quantum seed is that of its column at the exchangeable index. -/
theorem exchange_agreement : S.exchange i =
    ToricExchange.ofColumn (T := S.toricFrame) (QuantumSeed.exchange (seedEquiv S) i) := by
  have h1 : S.exchangePos i = (QuantumSeed.exchange (seedEquiv S) i).column⁺ - Pi.single i.1 1 :=
    funext fun _ => (sub_eq_neg_add _ _).symm
  have h2 : S.exchangeNeg i = (QuantumSeed.exchange (seedEquiv S) i).column⁻ - Pi.single i.1 1 :=
    funext fun _ => (sub_eq_neg_add _ _).symm
  simp only [ToricExchange.ofColumn, Canon.QuantumSeed.exchange, h1, h2]

/-- The new variable of a mutation is the exchange binomial. -/
theorem exchangeSum_agreement :
    S.exchangeSum i = (QuantumSeed.exchange (seedEquiv S) i).binomial S.M := by
  rw [Canon.QuantumSeed.exchangeSum, exchange_agreement]
  rfl

/-- The change of the exponents under a mutation is the product with the matrix of the exchange. -/
theorem exchangeMap_agreement (γ : ι → ℤ) : S.exchangeMap i γ =
    (QuantumSeed.exchange (seedEquiv S) i).exponentMatrix 1 *ᵥ γ := by
  rw [Canon.QuantumSeed.exchangeMap, exchange_agreement]
  exact ToricExchange.map_eq _ γ

/-- The compatibility matrix of a mutation is the form of the mutated toric frame. -/
theorem mutatedMatrix_agreement : S.mutatedMatrix i =
    (QuantumSeed.exchange (seedEquiv S) i).mutatedForm 1 := by
  rw [Canon.QuantumSeed.mutatedMatrix, exchange_agreement]
  exact ToricExchange.matrix_eq _

/-- The frame of a mutation is the mutated toric frame. -/
theorem mutatedFrame_agreement : S.mutatedFrame i =
    (QuantumSeed.exchange (seedEquiv S) i).mutatedFrame 1 v S.M := by
  ext γ
  rw [Canon.QuantumSeed.mutatedFrame, exchange_agreement]
  exact congrFun (ToricExchange.frame_eq _) γ

/-- The seed with its indices permuted is the same in the two presentations. -/
theorem reindex_agreement (σ : Equiv.Perm ι) (hσ : ∀ j, σ j ∈ ex ↔ j ∈ ex) :
    seedEquiv (S.reindex σ hσ) = Published.Cluster.relabelQuantumSeed σ hσ (seedEquiv S) :=
  rfl

end Published3.Links.QuantumExchange
